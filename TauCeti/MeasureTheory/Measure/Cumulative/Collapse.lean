/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import TauCeti.MeasureTheory.Measure.Cumulative
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Order.Interval.Disjoint

/-!
# Collapsing closed intervals with the cumulative function of a conditioned measure

Let `μ` be a measure that is positive on nonempty open sets, on a dense linear order with the order
topology and measurable open sets, and let `Icc (a i) (b i)` be a locally finite family of pairwise
disjoint closed intervals. If `μ` conditioned on the complement of the intervals is a probability
measure, its cumulative function identifies two distinct points exactly when they lie in a common
interval of the family.

For Lebesgue measure on the unit interval this is made explicit in
`TauCeti.MeasureTheory.Constructions.UnitInterval.Collapse`.

## Main results

* `MeasureTheory.Measure.isProbabilityMeasure_cond_compl_iUnion_Icc`: on a nonempty space, if the
  complement has finite measure and none of the intervals is the whole space, then `μ` conditioned
  on the complement is a probability measure.
* `MeasureTheory.Measure.cumulative_cond_compl_iUnion_Icc_eq_iff`: if open sets are measurable and
  the conditioned measure is a probability measure, its cumulative function collapses exactly the
  given intervals.
-/

public section

open Set Function ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α ι : Type*} [LinearOrder α] [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α]
  [MeasurableSpace α] (μ : Measure α) [μ.IsOpenPosMeasure] {a b : ι → α}

/-- On a nonempty dense linear order with the order topology, let `μ` be positive on nonempty open
sets. If the complement of a locally finite family of pairwise disjoint closed intervals, none of
them the whole space, has finite measure, then `μ` conditioned on this complement is a probability
measure: the complement has positive measure. -/
theorem isProbabilityMeasure_cond_compl_iUnion_Icc [Nonempty α]
    (hf : LocallyFinite fun i ↦ Icc (a i) (b i))
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i))) (hne : ∀ i, Icc (a i) (b i) ≠ univ)
    (hfin : μ (⋃ i, Icc (a i) (b i))ᶜ ≠ ∞) :
    IsProbabilityMeasure μ[|(⋃ i, Icc (a i) (b i))ᶜ] := by
  refine cond_isProbabilityMeasure_of_finite
    ((hf.isClosed_iUnion fun _ ↦ isClosed_Icc).isOpen_compl.measure_ne_zero μ <|
      nonempty_compl.2 fun huniv ↦ ?_) hfin
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.1 huniv x
  exact hne i <| univ_subset_iff.1 <|
    ordConnected_univ.subset_Icc_of_subset_iUnion_Icc hf hd huniv.ge ⟨x, mem_univ x, hi⟩

/-- **Collapsing closed intervals by measure.** On a dense linear order with the order topology and
measurable open sets, let `μ` be positive on nonempty open sets. If `μ` conditioned on the
complement of a locally finite family of pairwise disjoint closed intervals is a probability
measure, its cumulative function identifies two distinct points exactly when they lie in a common
interval of the family. -/
theorem cumulative_cond_compl_iUnion_Icc_eq_iff [OpensMeasurableSpace α]
    (hf : LocallyFinite fun i ↦ Icc (a i) (b i))
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i)))
    [IsProbabilityMeasure μ[|(⋃ i, Icc (a i) (b i))ᶜ]] {s t : α} (hst : s < t) :
    (μ[|(⋃ i, Icc (a i) (b i))ᶜ]).cumulative s = (μ[|(⋃ i, Icc (a i) (b i))ᶜ]).cumulative t ↔
      ∃ i, a i ≤ s ∧ t ≤ b i := by
  -- Conditioning on a set of infinite measure gives the zero measure.
  have htop : μ (⋃ i, Icc (a i) (b i))ᶜ ≠ ∞ := fun h ↦
    IsProbabilityMeasure.ne_zero μ[|(⋃ i, Icc (a i) (b i))ᶜ] (cond_eq_zero.2 (.inl h))
  rw [cumulative_eq_cumulative_iff _ hst.le, cond_apply' measurableSet_Ioc, mul_eq_zero,
    ENNReal.inv_eq_zero, or_iff_right htop,
    μ.measure_compl_iUnion_Icc_inter_Ioc_eq_zero_iff hf hd hst]

end MeasureTheory.Measure
