/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Topology.Order.Basic
import TauCeti.Topology.Order.NeighborhoodBasis

/-!
# Disjoint closed intervals

In a separable densely ordered space, a family of disjoint closed intervals of positive
length can be indexed only by a countable type. Requiring positive length rules out, for
instance, the family of all singleton intervals in the real line.

In a dense linear order with the order topology, an order-connected set covered by a locally finite
family of disjoint closed intervals lies in each of them that it meets: next to an end of one
interval there are points that belong to none of the others. The order need not be complete, so this
does not follow from connectedness.

## Main results

* `Pairwise.countable_of_disjoint_Icc`: in a separable dense linear order with closed rays, a family
  of pairwise disjoint nondegenerate closed intervals is countable.
* `Set.OrdConnected.subset_Icc_of_subset_iUnion_Icc`: in a dense linear order with the order
  topology, an order-connected set covered by a locally finite family of pairwise disjoint closed
  intervals lies in each interval that it meets.
-/

public section

open Set Function TopologicalSpace Topology

/-- Pairwise disjoint nondegenerate closed intervals in a separable densely ordered space
form a countable family. -/
theorem Pairwise.countable_of_disjoint_Icc {α ι : Type*} [LinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [ClosedIicTopology α] [ClosedIciTopology α] [SeparableSpace α]
    {a b : ι → α}
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i))) (hab : ∀ i, a i < b i) :
    Countable ι := by
  have ho : Pairwise (Disjoint on fun i ↦ Ioo (a i) (b i)) :=
    pairwise_disjoint_mono hd fun _ ↦ Ioo_subset_Icc_self
  exact ho.countable_of_isOpen_disjoint (fun _ ↦ isOpen_Ioi.inter isOpen_Iio)
    fun i ↦ nonempty_Ioo.mpr (hab i)

/-- In a dense linear order with the order topology, an order-connected set covered by a locally
finite family of pairwise disjoint closed intervals lies in each of the intervals that it meets. -/
theorem Set.OrdConnected.subset_Icc_of_subset_iUnion_Icc {α ι : Type*} [LinearOrder α]
    [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α] {a b : ι → α} {s : Set α}
    (hs : s.OrdConnected) (hf : LocallyFinite fun i ↦ Icc (a i) (b i))
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i))) (hsu : s ⊆ ⋃ i, Icc (a i) (b i)) {i : ι}
    (hsi : (s ∩ Icc (a i) (b i)).Nonempty) : s ⊆ Icc (a i) (b i) := by
  -- Near a point of the interval `i`, the set `s` meets no other interval.
  have hnear : ∀ x ∈ Icc (a i) (b i), ∀ᶠ y in 𝓝 x, y ∈ s → y ∈ Icc (a i) (b i) := fun x hx ↦ by
    filter_upwards [hf.eventually_subset (fun _ ↦ isClosed_Icc) x] with y hy hys
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsu hys)
    rwa [hd.eq (not_disjoint_iff.2 ⟨x, hx, hy hj⟩)]
  obtain ⟨m, hms, hm⟩ := hsi
  have hab := hm.1.trans hm.2
  refine fun x hx ↦ ⟨le_of_not_gt fun hxa ↦ ?_, le_of_not_gt fun hbx ↦ ?_⟩
  · obtain ⟨y, ⟨hxy, hya⟩, hy⟩ :=
      ((hnear _ (left_mem_Icc.2 hab)).filter_mono nhdsWithin_le_nhds).exists_mem_Ioo_left hxa
    exact (hy (hs.out hx hms ⟨hxy.le, hya.le.trans hm.1⟩)).1.not_gt hya
  · obtain ⟨y, ⟨hby, hyx⟩, hy⟩ :=
      ((hnear _ (right_mem_Icc.2 hab)).filter_mono nhdsWithin_le_nhds).exists_mem_Ioo_right hbx
    exact (hy (hs.out hms hx ⟨hm.2.trans hby.le, hyx.le⟩)).2.not_gt hby
