/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Hom.Basic

/-!
# Bounds of sublevel sets of order embeddings

Let `f : β ↪o α` be an order embedding and `x : α`. If `x` is the least upper bound of the values
of `f` below it, then the upper bounds of `{y | f y ≤ x}` are exactly the `y` with `x ≤ f y`, and
dually. These are the two polar identities that make `{y | f y ≤ x}` and `{y | x ≤ f y}` the two
sides of a Dedekind cut of `β`.

In a complete linear order, the hypothesis holds at every `x` as soon as every half-open interval
`(a, b]` with `a < b` contains some `f y`, and dually with `[a, b)`. In particular it holds when the
values of `f` are order-dense, every open interval `(a, b)` with `a < b` containing some `f y`.
The values of `f` also determine the ends of the order: if every element of `α` that is not a least
element has some `f y` below it, as it does when `α` is linearly ordered and the values are
order-dense, then `f` sends a least element of `β`, if there is one, to a least element of `α`, and
dually for greatest elements. In particular, an order isomorphism from a subset `D` of an order onto
a subset `E` of `α` with this property sends the least element of the order, if it belongs to `D`,
to the least element of `α`.

## Main results

* `OrderEmbedding.upperBounds_setOfPred_apply_le`: `upperBounds {y | f y ≤ x} = {y | x ≤ f y}`.
* `OrderEmbedding.lowerBounds_setOfPred_le_apply`: `lowerBounds {y | x ≤ f y} = {y | f y ≤ x}`.
* `OrderEmbedding.sSup_image_setOfPred_apply_le`: `sSup (f '' {y | f y ≤ x}) = x` in a complete
  linear order when every interval `(a, b]` with `a < b` contains a value of `f`, and the dual
  `OrderEmbedding.sInf_image_setOfPred_le_apply` for intervals `[a, b)`;
  `OrderEmbedding.sSup_image_setOfPred_apply_le_of_forall_lt` and
  `OrderEmbedding.sInf_image_setOfPred_le_apply_of_forall_lt` are the forms for values of `f` that
  are order-dense, meeting every open interval `(a, b)` with `a < b`.
* `OrderEmbedding.isBot_apply_iff`: `f y` is a least element exactly when `y` is, if every element
  of `α` that is not a least element has a value of `f` below it, and the dual
  `OrderEmbedding.isTop_apply_iff`; `OrderEmbedding.isBot_apply_iff_of_forall_lt` and
  `OrderEmbedding.isTop_apply_iff_of_forall_lt` are the forms for order-dense values in a linear
  order. `OrderEmbedding.apply_eq_bot_iff` and `OrderEmbedding.apply_eq_top_iff` are the forms for
  an order `α` with `⊥`, respectively `⊤`.
* `OrderIso.coe_map_bot`: an order isomorphism `D ≃o E` between subsets carries the least element
  of the one order, if it is in `D`, to the least element of the other, if every other element of
  that order has an element of `E` below it, and the dual `OrderIso.coe_map_top`;
  `OrderIso.coe_map_bot_of_forall_lt` and `OrderIso.coe_map_top_of_forall_lt` are the forms for an
  order-dense `E`.

## References

* The polar identities generalise Mathlib's `EReal.upperBounds_setOfPred_ratCast_le` and
  `EReal.lowerBounds_setOfPred_le_ratCast` (`Mathlib/Data/EReal/DedekindCut.lean`, by Eric Paul
  and Violeta Hernández Palacios), the case of the rationals inside the extended reals.
-/

public section

open Set

namespace OrderEmbedding

variable {α β : Type*}

section Preorder

variable [Preorder α] [Preorder β]

/-- If `x` is the least upper bound of the values of `f` below it, the upper bounds of
`{y | f y ≤ x}` are exactly the `y` with `x ≤ f y`. -/
theorem upperBounds_setOfPred_apply_le (f : β ↪o α) {x : α}
    (hx : IsLUB (f '' {y | f y ≤ x}) x) :
    upperBounds {y | f y ≤ x} = {y | x ≤ f y} := by
  ext y
  refine ⟨fun h ↦ hx.2 ?_, fun h z hz ↦ f.le_iff_le.1 (le_trans hz h)⟩
  rintro _ ⟨z, hz, rfl⟩
  exact f.le_iff_le.2 (h hz)

/-- The dual of `OrderEmbedding.upperBounds_setOfPred_apply_le`: if `x` is the greatest lower
bound of the values of `f` above it, the lower bounds of `{y | x ≤ f y}` are exactly the `y` with
`f y ≤ x`. -/
theorem lowerBounds_setOfPred_le_apply (f : β ↪o α) {x : α}
    (hx : IsGLB (f '' {y | x ≤ f y}) x) :
    lowerBounds {y | x ≤ f y} = {y | f y ≤ x} :=
  upperBounds_setOfPred_apply_le (α := αᵒᵈ) (β := βᵒᵈ) f.dual hx

/-- If every element of `α` that is not a least element has a value of `f` below it, then `f y` is a
least element exactly when `y` is. In a linear order it is enough that every interval `[a, b)` with
`a < b` contains a value of `f`. -/
@[to_dual
/-- If every element of `α` that is not a greatest element has a value of `f` above it, then `f y`
is a greatest element exactly when `y` is. In a linear order it is enough that every interval
`(a, b]` with `a < b` contains a value of `f`. -/]
theorem isBot_apply_iff (f : β ↪o α) (hf : ∀ x, ¬ IsBot x → ∃ y, f y < x) {y : β} :
    IsBot (f y) ↔ IsBot y := by
  refine ⟨fun h z ↦ f.le_iff_le.1 (h (f z)), fun h ↦ by_contra fun hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hf (f y) hy
  exact (f.lt_iff_lt.1 hz).not_ge (h z)

/-- If every element of `α` other than `⊥` has a value of `f` below it, then `f y = ⊥` exactly when
`y` is a least element. -/
@[to_dual
/-- If every element of `α` other than `⊤` has a value of `f` above it, then `f y = ⊤` exactly when
`y` is a greatest element. -/]
theorem apply_eq_bot_iff [OrderBot α] (f : β ↪o α) (hf : ∀ x, x ≠ ⊥ → ∃ y, f y < x) {y : β} :
    f y = ⊥ ↔ IsBot y := by
  -- By `hf`, `⊥` is the only least element, also when `α` is not a partial order.
  have hbot (x : α) : IsBot x ↔ x = ⊥ :=
    ⟨fun hx ↦ by_contra fun h ↦ (hf x h).elim fun y hy ↦ hy.not_ge (hx (f y)),
      fun h ↦ h ▸ isBot_bot⟩
  rw [← hbot, f.isBot_apply_iff fun x hx ↦ hf x (mt (hbot x).2 hx)]

end Preorder

section LinearOrder

variable [LinearOrder α] [Preorder β]

/-- If the values of `f` are order-dense in a linear order, every interval `(a, b)` with `a < b`
containing some `f y`, then `f y` is a least element exactly when `y` is. -/
theorem isBot_apply_iff_of_forall_lt (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) {y : β} : IsBot (f y) ↔ IsBot y := by
  refine f.isBot_apply_iff fun x hx ↦ ?_
  obtain ⟨a, ha⟩ : ∃ a, a < x := by simpa [IsBot] using hx
  exact (hf a x ha).imp fun _ h ↦ h.2

/-- If the values of `f` are order-dense in a linear order, every interval `(a, b)` with `a < b`
containing some `f y`, then `f y` is a greatest element exactly when `y` is. -/
theorem isTop_apply_iff_of_forall_lt (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) {y : β} : IsTop (f y) ↔ IsTop y :=
  isBot_apply_iff_of_forall_lt (α := αᵒᵈ) (β := βᵒᵈ) f.dual
    (fun a b hab ↦ let ⟨z, hbz, hza⟩ := hf b a hab; ⟨z, hza, hbz⟩)

end LinearOrder

section CompleteLinearOrder

variable [CompleteLinearOrder α] [Preorder β]

/-- If every interval `(a, b]` of a complete linear order with `a < b` contains a value of `f`,
then every `x` is the supremum of the values of `f` below it. -/
theorem sSup_image_setOfPred_apply_le (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y ≤ b) (x : α) :
    sSup (f '' {y | f y ≤ x}) = x := by
  refine le_antisymm (sSup_le ?_) (le_of_forall_lt fun c hc ↦ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    exact hy
  · obtain ⟨y, hcy, hyx⟩ := hf c x hc
    exact hcy.trans_le (le_sSup ⟨y, hyx, rfl⟩)

/-- The dual of `OrderEmbedding.sSup_image_setOfPred_apply_le`: if every interval `[a, b)` of a
complete linear order with `a < b` contains a value of `f`, then every `x` is the infimum of the
values of `f` above it. -/
theorem sInf_image_setOfPred_le_apply (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a ≤ f y ∧ f y < b) (x : α) :
    sInf (f '' {y | x ≤ f y}) = x :=
  sSup_image_setOfPred_apply_le (α := αᵒᵈ) (β := βᵒᵈ) f.dual
    (fun a b hab ↦ let ⟨y, hby, hya⟩ := hf b a hab; ⟨y, hya, hby⟩) x

/-- If the values of `f` are order-dense in a complete linear order, every interval `(a, b)` with
`a < b` containing some `f y`, then every `x` is the supremum of the values of `f` below it. -/
theorem sSup_image_setOfPred_apply_le_of_forall_lt (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) (x : α) :
    sSup (f '' {y | f y ≤ x}) = x :=
  f.sSup_image_setOfPred_apply_le (fun a b hab ↦ (hf a b hab).imp fun _ h ↦ ⟨h.1, h.2.le⟩) x

/-- If the values of `f` are order-dense in a complete linear order, every interval `(a, b)` with
`a < b` containing some `f y`, then every `x` is the infimum of the values of `f` above it. -/
theorem sInf_image_setOfPred_le_apply_of_forall_lt (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) (x : α) :
    sInf (f '' {y | x ≤ f y}) = x :=
  f.sInf_image_setOfPred_le_apply (fun a b hab ↦ (hf a b hab).imp fun _ h ↦ ⟨h.1.le, h.2⟩) x

end CompleteLinearOrder

end OrderEmbedding

namespace OrderIso

variable {α β : Type*} [Preorder α] {D : Set α} {E : Set β}

/-- Let `ι : D ≃o E` be an order isomorphism between subsets of two orders with least elements, such
that every element of the second order other than the least one has an element of `E` below it. If
the least element of the first order belongs to `D`, then `ι` carries it to the least element of the
second. -/
theorem coe_map_bot [OrderBot α] [Preorder β] [OrderBot β] (ι : D ≃o E)
    (hE : ∀ b, b ≠ ⊥ → ∃ e ∈ E, e < b) (h : ⊥ ∈ D) : (ι ⟨⊥, h⟩ : β) = ⊥ := by
  let f : D ↪o β := ι.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ E))
  have hf (b : β) (hb : b ≠ ⊥) : ∃ d, f d < b :=
    let ⟨e, he, heb⟩ := hE b hb
    ⟨ι.symm ⟨e, he⟩, by simpa [f] using heb⟩
  simpa [f] using (f.apply_eq_bot_iff hf).2 fun d ↦ Subtype.mk_le_mk.2 (bot_le (a := (d : α)))

/-- The dual of `OrderIso.coe_map_bot`: let `ι : D ≃o E` be an order isomorphism between
subsets of two orders with greatest elements, such that every element of the second order other than
the greatest one has an element of `E` above it. If the greatest element of the first order belongs
to `D`, then `ι` carries it to the greatest element of the second. -/
theorem coe_map_top [OrderTop α] [Preorder β] [OrderTop β] (ι : D ≃o E)
    (hE : ∀ b, b ≠ ⊤ → ∃ e ∈ E, b < e) (h : ⊤ ∈ D) : (ι ⟨⊤, h⟩ : β) = ⊤ :=
  coe_map_bot (α := αᵒᵈ) (β := βᵒᵈ) ι.dual hE h

/-- An order isomorphism `ι : D ≃o E` onto an order-dense subset `E`, one that meets every interval
`(a, b)` with `a < b`, carries the least element of the first order, if it belongs to `D`, to the
least element of the second. -/
theorem coe_map_bot_of_forall_lt [OrderBot α] [PartialOrder β] [OrderBot β] (ι : D ≃o E)
    (hE : ∀ a b, a < b → ∃ e ∈ E, a < e ∧ e < b) (h : ⊥ ∈ D) : (ι ⟨⊥, h⟩ : β) = ⊥ :=
  ι.coe_map_bot (fun b hb ↦ (hE ⊥ b (bot_lt_iff_ne_bot.2 hb)).imp fun _ he ↦ ⟨he.1, he.2.2⟩) h

/-- An order isomorphism `ι : D ≃o E` onto an order-dense subset `E`, one that meets every interval
`(a, b)` with `a < b`, carries the greatest element of the first order, if it belongs to `D`, to the
greatest element of the second. -/
theorem coe_map_top_of_forall_lt [OrderTop α] [PartialOrder β] [OrderTop β] (ι : D ≃o E)
    (hE : ∀ a b, a < b → ∃ e ∈ E, a < e ∧ e < b) (h : ⊤ ∈ D) : (ι ⟨⊤, h⟩ : β) = ⊤ :=
  ι.coe_map_top (fun b hb ↦ (hE b ⊤ (lt_top_iff_ne_top.2 hb)).imp fun _ he ↦ ⟨he.1, he.2.1⟩) h

end OrderIso
