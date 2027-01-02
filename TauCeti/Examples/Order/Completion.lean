/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.UnitInterval
public import TauCeti.Order.Completion
import Mathlib.Data.Fintype.Order
import TauCeti.Topology.Instances.Real.Characterization
import TauCeti.Topology.UnitInterval.OrderIso

/-!
# Examples of Dedekind completions inside the unit interval

These examples exercise the results of `TauCeti.Order.Completion` on subsets `D` of the unit
interval, a densely ordered complete linear order. The map
`DedekindCut.factorEmbedding (OrderEmbedding.subtype (· ∈ D))` sends a cut of `D` to the supremum
of its left side.

* `ratIoo` is the set of rational points of the open interval `(0, 1)`. It is order-dense, so the
  unit interval is its Dedekind completion. It has no least and no greatest element, and the
  completion adds both ends: `0` corresponds to the cut with empty left side and `1` to the cut
  with empty right side.
* The two-element set `{0, 1}` is not order-dense. It has only two cuts, so the unit interval is
  not its Dedekind completion, and its identity map has more than one extension to an order
  isomorphism of the unit interval.

For a subset that contains the least element, as `{0, 1}` does, the corresponding statements hold in
general: no cut has an empty left side (`DedekindCut.left_nonempty_of_bot_mem`), the cut whose left
side consists of the least element only corresponds to the least element
(`DedekindCut.factorEmbedding_eq_bot_of_left_eq`), and an order isomorphism onto an order-dense
subset carries the least element to the least element (`OrderIso.coe_map_bot_of_forall_lt`). The
same holds for the greatest element and right sides.
-/

public section

open Set Function DedekindCut unitInterval

namespace TauCeti.Examples.Completion

/-- The greatest element of the unit interval is `1`. For the least element this is
`bot_eq_zero`. -/
private theorem top_eq_one : (⊤ : I) = 1 :=
  Subtype.ext (Set.Icc.coe_top ..)

/-! ### The rational points of the open unit interval -/

/-- The rational points of the open interval `(0, 1)`, as a subset of the unit interval: its
rational points without the two ends. -/
def ratIoo : Set I := ((↑) : I → ℝ) ⁻¹' range ((↑) : ℚ → ℝ) ∩ Ioo ⊥ ⊤

@[simp]
theorem mem_ratIoo {x : I} : x ∈ ratIoo ↔ (x : ℝ) ∈ range ((↑) : ℚ → ℝ) ∧ x ∈ Ioo 0 1 := by
  rw [ratIoo, mem_inter_iff, mem_preimage, bot_eq_zero, top_eq_one]

/-- The rational points of `(0, 1)` are order-dense in the unit interval. -/
theorem exists_mem_ratIoo {a b : I} (hab : a < b) : ∃ d ∈ ratIoo, a < d ∧ d < b :=
  forall_lt_exists_mem_inter_Ioo forall_lt_exists_mem_preimage_range_ratCast a b hab

/-- There is no least rational point of `(0, 1)`. -/
instance : NoMinOrder ratIoo :=
  noMinOrder_inter_Ioo forall_lt_exists_mem_preimage_range_ratCast

/-- There is no greatest rational point of `(0, 1)`. -/
instance : NoMaxOrder ratIoo :=
  noMaxOrder_inter_Ioo forall_lt_exists_mem_preimage_range_ratCast

/-- The unit interval is the Dedekind completion of the rational points of `(0, 1)`. -/
theorem surjective_factorEmbedding_ratIoo :
    Surjective (factorEmbedding (OrderEmbedding.subtype (· ∈ ratIoo))) :=
  surjective_factorEmbedding_of_forall_lt _ fun _ _ hab ↦
    let ⟨d, hd, had⟩ := exists_mem_ratIoo hab
    ⟨⟨d, hd⟩, had⟩

/-- The cut of the rational points of `(0, 1)` with empty left side corresponds to `0`. -/
theorem left_eq_empty_iff_factorEmbedding_eq_zero {A : DedekindCut ratIoo} :
    A.left = ∅ ↔ factorEmbedding (OrderEmbedding.subtype (· ∈ ratIoo)) A = 0 := by
  have h : NoBotOrder ratIoo := inferInstance
  rw [left_eq_empty_iff, and_iff_left h, ← bot_eq_zero (α := I),
    ← OrderIso.ofSurjective_apply _ surjective_factorEmbedding_ratIoo, map_eq_bot_iff]

/-- The cut of the rational points of `(0, 1)` with empty right side corresponds to `1`. -/
theorem right_eq_empty_iff_factorEmbedding_eq_one {A : DedekindCut ratIoo} :
    A.right = ∅ ↔ factorEmbedding (OrderEmbedding.subtype (· ∈ ratIoo)) A = 1 := by
  have h : NoTopOrder ratIoo := inferInstance
  rw [right_eq_empty_iff, and_iff_left h, ← top_eq_one,
    ← OrderIso.ofSurjective_apply _ surjective_factorEmbedding_ratIoo, map_eq_top_iff]

/-! ### The two ends of the unit interval -/

/-- The set `{0, 1}` has exactly two Dedekind cuts. -/
theorem natCard_dedekindCut_pair : Nat.card (DedekindCut ({0, 1} : Set I)) = 2 := by
  let := Fintype.toCompleteLinearOrderOfNonempty ({0, 1} : Set I)
  rw [← Nat.card_congr (principalIso (α := ({0, 1} : Set I))).toEquiv, Nat.card_coe_set_eq,
    ncard_pair zero_ne_one]

/-- The unit interval is not the Dedekind completion of `{0, 1}`. -/
theorem not_surjective_factorEmbedding_pair :
    ¬ Surjective (factorEmbedding (OrderEmbedding.subtype (· ∈ ({0, 1} : Set I)))) := by
  rw [surjective_factorEmbedding_iff_forall_lt]
  intro h
  obtain ⟨⟨d, rfl | rfl⟩, h0, h1⟩ := h 0 1 zero_lt_one
  · exact lt_irrefl _ h0
  · exact lt_irrefl _ h1

/-- The identity map of `{0, 1}` extends to more than one order isomorphism of the unit interval:
in `TauCeti.existsUnique_orderIso_extending` the subsets have to be order-dense. -/
theorem not_existsUnique_orderIso_extending_pair :
    ¬ ∃! F : I ≃o I, ∀ d : ({0, 1} : Set I), F d = OrderIso.refl ({0, 1} : Set I) d := by
  intro h
  obtain ⟨r, hr⟩ := exists_ne (OrderIso.refl I)
  refine hr (h.unique ?_ fun _ ↦ rfl)
  rintro ⟨d, rfl | rfl⟩
  · simpa [bot_eq_zero] using r.map_bot
  · simpa [top_eq_one] using r.map_top

end TauCeti.Examples.Completion
