/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.MeasureTheory.Measure.Cumulative
public import TauCeti.Probability.ConditionalProbability

/-!
# Collapsing finitely many subintervals of the unit interval by length

Let `Icc (a i) (b i)` be finitely many pairwise disjoint subintervals of the unit interval, none
of them the whole interval. The map that sends `t` to the length of the part of `[0, t]` outside
these intervals, divided by the length of the part of `[0, 1]` outside them, is a continuous
monotone map of the unit interval onto itself that is constant on each of the intervals and
identifies no two points otherwise. It is the cumulative function of Lebesgue measure conditioned
on the complement of the intervals, and it is piecewise linear. This file gives its explicit
formula. The other properties hold for more general measures and orders:

* `MeasureTheory.Measure.isProbabilityMeasure_cond_compl_iUnion_Icc`: Lebesgue measure can be
  conditioned on the complement.
* `MeasureTheory.Measure.cumulative_cond_compl_iUnion_Icc_eq_iff`: the cumulative function of the
  conditioned measure collapses exactly the given intervals.
* `MeasureTheory.Measure.monotone_cumulative` and `MeasureTheory.Measure.isQuotientMap_cumulative`:
  it is a monotone quotient map.

For infinite families `TauCeti.exists_collapsing` still gives a collapsing map, but collapsing by
length can fail: the complement of the intervals can be null, as it is for the closures of the
middle thirds that are removed in the construction of the Cantor set. What finiteness is used for is
that a nondegenerate interval not contained in one of the given ones contains a nonempty open set
outside all of them.

## Main results

* `TauCeti.unitInterval.cumulative_volume`: with no intervals to collapse, the map is the identity.
* `TauCeti.unitInterval.volume_real_compl_iUnion_Icc_inter_Iic`: the length of the part of `[0, t]`
  outside the intervals.
* `TauCeti.unitInterval.coe_cumulative_cond_compl_iUnion_Icc`: the explicit formula.
-/

public section

open Set Function MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti.unitInterval

variable {ι : Type*} {a b : ι → I}

/-- The cumulative function of Lebesgue measure on the unit interval is the identity. -/
@[simp]
theorem cumulative_volume : (volume : Measure I).cumulative = id :=
  funext fun t ↦ Subtype.ext <| by simp [measureReal_def, t.property.1]

/-- The part of `[0, t]` outside finitely many pairwise disjoint closed intervals has length `t`
minus the lengths of the parts of the intervals in `[0, t]`. -/
theorem volume_real_compl_iUnion_Icc_inter_Iic [Fintype ι]
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i))) (t : I) :
    volume.real ((⋃ i, Icc (a i) (b i))ᶜ ∩ Iic t) =
      t - ∑ i, max (min (t : ℝ) (b i) - a i) 0 := by
  have hu : volume.real ((⋃ i, Icc (a i) (b i)) ∩ Iic t) =
      ∑ i, max (min (t : ℝ) (b i) - a i) 0 := by
    rw [iUnion_inter, measureReal_iUnion_fintype
      (pairwise_disjoint_mono hd fun _ ↦ inter_subset_left)
      fun i ↦ measurableSet_Icc.inter measurableSet_Iic]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h : Icc (a i) (b i) ∩ Iic t = Icc (a i) (min t (b i)) := by
      ext x
      simp [and_assoc, and_comm]
    rw [h, measureReal_def, unitInterval.volume_Icc, ENNReal.toReal_ofReal', Icc.coe_inf]
  have h := measureReal_inter_add_sdiff (μ := volume) (s := Iic t)
    (MeasurableSet.iUnion fun i ↦ measurableSet_Icc (a := a i) (b := b i))
  rw [inter_comm, hu, sdiff_eq_compl_inter] at h
  have ht : volume.real (Iic t) = t := by simp [measureReal_def, t.property.1]
  linarith

/-- The explicit formula for the map that collapses finitely many pairwise disjoint closed
intervals by length, when the part of the unit interval outside them is not null. The endpoints need
not be ordered: if `b i < a i`, then the interval is empty and contributes `0` to both sums. -/
theorem coe_cumulative_cond_compl_iUnion_Icc [Fintype ι]
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i)))
    [IsProbabilityMeasure (volume : Measure I)[|(⋃ i, Icc (a i) (b i))ᶜ]] (t : I) :
    ((volume[|(⋃ i, Icc (a i) (b i))ᶜ]).cumulative t : ℝ) =
      (t - ∑ i, max (min (t : ℝ) (b i) - a i) 0) / (1 - ∑ i, max ((b i : ℝ) - a i) 0) := by
  have h1 := volume_real_compl_iUnion_Icc_inter_Iic hd 1
  have htop : IsTop (1 : I) := fun _ ↦ le_one'
  simp only [htop.Iic_eq, inter_univ, Icc.coe_one, min_eq_right (b _).property.2] at h1
  have hm : MeasurableSet (⋃ i, Icc (a i) (b i))ᶜ :=
    (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).compl
  rw [Measure.coe_cumulative, cond_real_apply hm.nullMeasurableSet,
    volume_real_compl_iUnion_Icc_inter_Iic hd, h1]

end TauCeti.unitInterval
