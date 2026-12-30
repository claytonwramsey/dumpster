/*
    dumpster, a cycle-tracking garbage collector for Rust.    Copyright (C) 2023 Clayton Ramsey.

    This Source Code Form is subject to the terms of the Mozilla Public
    License, v. 2.0. If a copy of the MPL was not distributed with this
    file, You can obtain one at http://mozilla.org/MPL/2.0/.
*/

//! Implementations of the single-threaded garbage-collection logic.

use std::{
    alloc::{dealloc, Layout},
    cell::{Cell, RefCell},
    collections::hash_map::Entry,
    mem::take,
    num::NonZeroUsize,
    ptr::{drop_in_place, NonNull},
};

use foldhash::{HashMap, HashMapExt, HashSet, HashSetExt};

use crate::{
    ptr::Erased,
    unsync::{default_collect_condition, CollectInfo, Gc},
    Trace, Visitor,
};

use super::{CollectCondition, GcBox};

thread_local! {
    /// Whether the current thread is running a cleanup process.
    static COLLECTING: Cell<bool> = const { Cell::new(false) };
    /// The global collection of allocation information for this thread.
    pub(super) static DUMPSTER: Dumpster = Dumpster {
        to_collect: RefCell::new(HashMap::new()),
        n_ref_drops: Cell::new(0),
        n_refs_living: Cell::new(0),
        collect_condition: Cell::new(default_collect_condition),
    };
}

/// A dumpster is a collection of all the garbage that may or may not need to be cleaned up.
/// It also contains information relevant to when a cleanup should be triggered.
pub(super) struct Dumpster {
    /// A map from allocation IDs for allocations which may need to be collected to pointers to
    /// their allocations.
    to_collect: RefCell<HashMap<AllocationId, Cleanup>>,
    /// The number of times a reference has been dropped since the last collection was triggered.
    pub n_ref_drops: Cell<usize>,
    /// The number of references that currently exist in the entire heap and stack.
    pub n_refs_living: Cell<usize>,
    /// The function for determining whether a collection should be run.
    pub collect_condition: Cell<CollectCondition>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
/// A unique identifier for an allocated garbage-collected block.
///
/// It contains a pointer to the reference count of the allocation.
struct AllocationId(pub NonNull<Cell<NonZeroUsize>>);

impl<T> From<NonNull<GcBox<T>>> for AllocationId
where
    T: Trace + ?Sized,
{
    /// Get an allocation ID from a pointer to an allocation.
    fn from(value: NonNull<GcBox<T>>) -> Self {
        AllocationId(value.cast())
    }
}

#[derive(Debug)]
/// The necessary information required to collect some garbage-collected data.
/// This data is stored in a map from allocation IDs to the necessary cleanup operation.
struct Cleanup {
    /// The function which is called to build the reference graph and find all allocations
    /// reachable from this allocation.
    dfs_fn: unsafe fn(Erased, &mut Dfs),
    /// The function which is called to mark descendants of this allocation as reachable.
    mark_fn: unsafe fn(Erased, &mut Mark),
    /// A function used for dropping the allocation.
    drop_fn: unsafe fn(Erased, &mut DropAlloc<'_>),
    /// An erased pointer to the allocation.
    ptr: Erased,
}

/// Creates a function that applies a visitor to some erased pointer.
///
/// # Safety
///
/// `T` must be the same type that `ptr` was created with via [`Erased::new`].
macro_rules! apply_visitor {
    () => {
        |ptr, visitor| unsafe {
            _ = ptr.specify::<GcBox<T>>().as_ref().value.accept(visitor);
        }
    };
}

impl Cleanup {
    /// Construct a new cleanup for an allocation.
    fn new<T: Trace + ?Sized>(box_ptr: NonNull<GcBox<T>>) -> Cleanup {
        Cleanup {
            dfs_fn: dfs_assist::<T>,
            mark_fn: apply_visitor!(),
            drop_fn: drop_assist::<T>,
            ptr: Erased::new(box_ptr),
        }
    }
}

impl Dumpster {
    /// Collect all unreachable allocations that this dumpster is responsible for.
    pub fn collect_all(&self) {
        if COLLECTING.get() {
            return; // Do not double-collect.
        }
        self.n_ref_drops.set(0);

        unsafe {
            let mut dfs = Dfs {
                visited: HashSet::with_capacity(self.to_collect.borrow().len()),
                ref_graph: HashMap::with_capacity(self.to_collect.borrow().len()),
                untraceable: HashSet::new(),
            };

            for (k, v) in &*self.to_collect.borrow() {
                if dfs.visited.insert(*k) {
                    (v.dfs_fn)(v.ptr, &mut dfs);
                }
            }

            let mut mark = Mark {
                visited: HashSet::with_capacity(dfs.visited.len()),
            };
            for (id, reachability) in dfs.ref_graph.iter().filter(|(id, reachability)| {
                reachability.n_unaccounted != 0 || dfs.untraceable.contains(id)
            }) {
                mark.visited.insert(*id);
                (reachability.mark_fn)(reachability.ptr, &mut mark);
            }

            // any allocations which we didn't find must also be roots
            for (id, cleanup) in self
                .to_collect
                .borrow()
                .iter()
                .filter(|(id, _)| !dfs.ref_graph.contains_key(id))
            {
                mark.visited.insert(*id);
                (cleanup.mark_fn)(cleanup.ptr, &mut mark);
            }

            dfs.visited.clear();
            let mut decrementer = DropAlloc {
                visited: dfs.visited,
                reachable: &mark.visited,
            };

            COLLECTING.set(true);
            // Do not hold mutable reference, as it is possible for a `Gc` to be marked dirty during
            // collection by dropping.
            let mut collectees = take(&mut *self.to_collect.borrow_mut());
            for cleanup in collectees
                .drain()
                .filter_map(|(id, cleanup)| (!mark.visited.contains(&id)).then_some(cleanup))
            {
                (cleanup.drop_fn)(cleanup.ptr, &mut decrementer);
            }
            COLLECTING.set(false);
            assert!(collectees.is_empty());
            let mut new_to_collect = self.to_collect.borrow_mut();
            if new_to_collect.is_empty() {
                // Reuse allocation from `collectees`
                *new_to_collect = collectees;
            }
        }
    }

    /// Mark an allocation as "dirty," implying that it may need to be swept through later to find
    /// out if it has any references pointing to it.
    pub fn mark_dirty<T: Trace + ?Sized>(&self, box_ptr: NonNull<GcBox<T>>) {
        self.to_collect
            .borrow_mut()
            .entry(AllocationId::from(box_ptr))
            .or_insert_with(|| Cleanup::new(box_ptr));
    }

    /// Mark an allocation as "cleaned," implying that the allocation is about to be destroyed and
    /// therefore should not be cleaned up later.
    pub fn mark_cleaned<T: Trace + ?Sized>(&self, box_ptr: NonNull<GcBox<T>>) {
        self.to_collect
            .borrow_mut()
            .remove(&AllocationId::from(box_ptr));
    }

    /// Notify the dumpster that a garbage-collected pointer has been dropped.
    ///
    /// This may trigger a cleanup of the heap, but is guaranteed to be amortized to _O(1)_.
    pub fn notify_dropped_gc(&self) {
        self.n_ref_drops.set(self.n_ref_drops.get() + 1);
        let old_refs_living = self.n_refs_living.get();
        assert_ne!(
            old_refs_living, 0,
            "underflow on unsync::Gc number of living Gcs"
        );
        self.n_refs_living.set(old_refs_living - 1);

        // check if it's been a long time since the last time we collected all
        // the garbage.
        // if so, go and collect it all again (amortized O(1))
        if (self.collect_condition.get())(&CollectInfo { _private: () }) {
            self.collect_all();
        }
    }

    /// Notify the dumpster that a new [`Gc`] has been created.
    pub fn notify_created_gc(&self) {
        self.n_refs_living.set(self.n_refs_living.get() + 1);
    }
}

impl Drop for Dumpster {
    fn drop(&mut self) {
        // cleanup any leftover allocations
        self.collect_all();
    }
}

/// The data required to construct the graph of reachable allocations.
pub(super) struct Dfs {
    /// The set of allocations which have already been visited.
    visited: HashSet<AllocationId>,
    /// A map from allocation identifiers to information about their reachability.
    ref_graph: HashMap<AllocationId, Reachability>,
    /// The set of allocations whose references could not all be visited, such as those containing
    /// a `RefCell` which is mutably borrowed.
    /// Since we can't trace them when destroying them either, they must be treated as roots.
    untraceable: HashSet<AllocationId>,
}

#[derive(Debug)]
/// Information about the reachability of a structure.
struct Reachability {
    /// The number of unaccounted-for references to this allocation.
    /// If this number is 0, the reference is not a root.
    n_unaccounted: usize,
    /// An erased pointer to the allocation under concern.
    ptr: Erased,
    /// A function used to mark descendants of this allocation as accessible.
    mark_fn: unsafe fn(Erased, &mut Mark),
}

impl Visitor for Dfs {
    fn visit_sync<T>(&mut self, _: &crate::sync::Gc<T>)
    where
        T: Trace + Send + Sync + ?Sized,
    {
        // because `Gc` is `!Sync`, we know we won't find a `Gc` this way and can return
        // immediately.
    }

    fn visit_unsync<T>(&mut self, gc: &Gc<T>)
    where
        T: Trace + ?Sized,
    {
        if Gc::is_dead(gc) {
            return;
        }
        let ptr = gc.ptr.get().unwrap();
        let next_id = AllocationId::from(ptr);
        match self.ref_graph.entry(next_id) {
            Entry::Occupied(ref mut o) => {
                o.get_mut().n_unaccounted -= 1;
            }
            Entry::Vacant(v) => {
                v.insert(Reachability {
                    n_unaccounted: unsafe { next_id.0.as_ref().get().get() - 1 },
                    ptr: Erased::new(ptr),
                    mark_fn: apply_visitor!(),
                });
            }
        }
        if self.visited.insert(next_id) && unsafe { ptr.as_ref() }.value.accept(self).is_err() {
            self.untraceable.insert(next_id);
        }
    }
}

/// A mark traversal, which marks allocations as reachable.
pub(super) struct Mark {
    /// The set of allocations which have been marked as reachable.
    visited: HashSet<AllocationId>,
}

impl Visitor for Mark {
    fn visit_sync<T>(&mut self, _: &crate::sync::Gc<T>)
    where
        T: Trace + Send + Sync + ?Sized,
    {
        // because `Gc` is `!Sync`, we know we won't find a `Gc` this way and can return
        // immediately.
    }

    fn visit_unsync<T>(&mut self, gc: &Gc<T>)
    where
        T: Trace + ?Sized,
    {
        if Gc::is_dead(gc) {
            return;
        }
        let ptr = gc.ptr.get().unwrap();
        if self.visited.insert(AllocationId::from(ptr)) {
            let _ = unsafe { ptr.as_ref().value.accept(self) };
        }
    }
}

/// A visitor for dropping allocations.
pub(super) struct DropAlloc<'a> {
    /// The set of unreachable allocations we've already visited.
    visited: HashSet<AllocationId>,
    /// The set of unreachable allocations.
    reachable: &'a HashSet<AllocationId>,
}

impl Visitor for DropAlloc<'_> {
    fn visit_sync<T>(&mut self, _: &crate::sync::Gc<T>)
    where
        T: Trace + Send + Sync + ?Sized,
    {
        // do nothing
    }

    fn visit_unsync<T>(&mut self, gc: &Gc<T>)
    where
        T: Trace + ?Sized,
    {
        if Gc::is_dead(gc) {
            return;
        }
        let ptr = gc.ptr.get().unwrap();
        let id = AllocationId::from(ptr);
        gc.kill();

        _ = DUMPSTER.try_with(|d| d.n_refs_living.set(d.n_refs_living.get() - 1));
        if self.reachable.contains(&id) {
            unsafe {
                let cell_ref = &ptr.as_ref().ref_count;
                if let Some(n) = NonZeroUsize::new(cell_ref.get().get() - 1) {
                    cell_ref.set(n);
                } else {
                    // This was reachable when the collection started, but a destructor that we ran
                    // has since dropped every other reference to it.
                    _ = DUMPSTER.try_with(|d| d.mark_cleaned(ptr));

                    let layout = Layout::for_value(ptr.as_ref());
                    drop_in_place(ptr.as_ptr());
                    dealloc(ptr.as_ptr().cast(), layout);
                }
            }
            return;
        }

        if self.visited.insert(id) {
            unsafe {
                ptr.as_ref().value.accept(self).unwrap();

                let layout = Layout::for_value(ptr.as_ref());
                drop_in_place(ptr.as_ptr());
                dealloc(ptr.as_ptr().cast(), layout);
            }
        }
    }
}

/// Build the reference graph of all allocations reachable from an allocation, and note whether the
/// allocation could be traced.
///
/// # Safety
///
/// `T` must be the same type that `ptr` was created with via [`Erased::new`].
unsafe fn dfs_assist<T: Trace + ?Sized>(ptr: Erased, visitor: &mut Dfs) {
    let spec = ptr.specify::<GcBox<T>>();
    if spec.as_ref().value.accept(visitor).is_err() {
        visitor.untraceable.insert(AllocationId::from(spec));
    }
}

/// Decrement the outbound reference counts for any reachable allocations which this allocation can
/// find.
/// Also, drop the allocation when done.
unsafe fn drop_assist<T: Trace + ?Sized>(ptr: Erased, visitor: &mut DropAlloc<'_>) {
    let mut spec = ptr.specify::<GcBox<T>>();
    if visitor.visited.insert(AllocationId::from(spec)) {
        spec.as_ref().value.accept(visitor).unwrap();

        let mut_spec = spec.as_mut();
        let layout = Layout::for_value(mut_spec);
        drop_in_place(mut_spec);
        dealloc(std::ptr::from_mut::<GcBox<T>>(mut_spec).cast(), layout);
    }
}
