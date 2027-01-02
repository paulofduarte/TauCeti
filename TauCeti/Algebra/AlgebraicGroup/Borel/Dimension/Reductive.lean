/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Dimension.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.CharZero
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.Lie.Submodule.Finrank

/-!
# The dimension of a Borel subgroup of a reductive group

Let `G` be a reductive group over a field of characteristic zero, let `B` be a Borel subgroup and
`T` a maximal torus of `G`. This file proves `2 dim B = dim G + dim T`. The torus need not lie in
`B`, and neither `G` nor `T` need be split. The dimensions are those of the Lie algebras.

Dimensions do not change under extension of scalars, so the field may be taken to be algebraically
closed. As all maximal tori are conjugate there, `T` may be taken to lie in `B`. Then `B` is the
dynamic parabolic subgroup `P(ψ)` of a regular cocharacter `ψ` of `T`. The opposite Borel subgroup
`P(ψ⁻¹)` has the same dimension as `B`, the Lie algebra of `G` is the direct sum of those of
`P(ψ⁻¹)` and of the unipotent group `U(ψ)`, and the Lie algebra of `P(ψ)` is the direct sum of those
of `U(ψ)` and of `Z(ψ) = T`.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.two_mul_finrank_lieSubalgebra`: `2 dim B = dim G + dim T`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §14.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

open Module TauCeti.Cocharacter

namespace TauCeti.reductiveCommHopfAlgProperty

universe u

open FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {B I : HopfIdeal k H}

/-- The case of an algebraically closed field, where all maximal tori are split and conjugate. -/
private theorem two_mul_finrank_lieSubalgebra_of_isAlgClosed
    (hH : reductiveCommHopfAlgProperty k H) (hB : HopfIdeal.IsBorelOverAlgClosed k H B)
    (hI : HopfIdeal.IsMaximalTorus k H.obj I) :
    2 * finrank k (B.lieSubalgebra (B := k)) =
      finrank k (Derivation k H (Bialgebra.CounitAlgebra k H k)) +
        finrank k (I.lieSubalgebra (B := k)) := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).1
  -- All maximal tori have the same dimension, so we may replace the torus by one contained in `B`.
  obtain ⟨J, hBJ, hJ⟩ := hB.exists_isMaximalTorus_ge
  rw [(hI.baseChange k).finrank_lieSubalgebra_eq (hJ.baseChange k)]
  obtain ⟨T, hT⟩ := hJ.exists_splitMaximalTorus
  rw [← hT] at hBJ ⊢
  obtain ⟨ψ, hψ, rfl⟩ := hB.exists_eq_parabolicDefiningHopfIdeal_cocharacter hH T hBJ
  -- The opposite Borel subgroup `P(ψ⁻¹)` has the same dimension as `P(ψ)`.
  have hdim := (T.isBorel_parabolicDefiningHopfIdeal_cocharacter hH (ψ := ψ⁻¹)
    fun α hα h ↦ hψ α hα (by simpa using h)).finrank_lieSubalgebra_eq (H := H)
      (T.isBorel_parabolicDefiningHopfIdeal_cocharacter hH hψ)
  set l := T.coordinateMap.hom.cocharacter ψ
  have h₁ := Submodule.finrank_add_eq_of_isCompl
    l.isCompl_lieSubalgebra_unipotent_parabolic_oppositeCocharacter
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq
    (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := k)).toSubmodule
    ((leviDefiningHopfIdeal l).lieSubalgebra (B := k)).toSubmodule
  rw [l.sup_lieSubalgebra_unipotent_levi, (l.disjoint_lieSubalgebra_unipotent_levi).eq_bot,
    finrank_bot, T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH hψ] at h₂
  rw [← BialgHom.cocharacter_inv] at h₁
  simp only [LieSubalgebra.finrank_toSubmodule] at h₁ h₂
  linarith

/-- **Twice the dimension of a Borel subgroup.** In a reductive group `G` over a field of
characteristic zero, a Borel subgroup `B` and a maximal torus `T` satisfy
`2 dim B = dim G + dim T`. The torus need not lie in `B`. The dimensions are those of the Lie
algebras. -/
theorem two_mul_finrank_lieSubalgebra (hH : reductiveCommHopfAlgProperty k H)
    (hB : HopfIdeal.IsBorel k H.obj B) (hI : HopfIdeal.IsMaximalTorus k H.obj I) :
    2 * finrank k (B.lieSubalgebra (B := k)) =
      finrank k (Derivation k H (Bialgebra.CounitAlgebra k H k)) +
        finrank k (I.lieSubalgebra (B := k)) := by
  let K := AlgebraicClosure k
  rw [← CommHopfAlgCat.finrank_lieSubalgebra_baseChangeHopfIdeal (K := K) B,
    ← CommHopfAlgCat.finrank_lieSubalgebra_baseChangeHopfIdeal (K := K) I,
    ← finrank_lie_baseChange (K := K)]
  exact (hH.baseChange (K := K)).two_mul_finrank_lieSubalgebra_of_isAlgClosed
    ((HopfIdeal.isBorel_iff_isBorelOverAlgClosed_baseChange k H.obj B).mp hB)
    (hI.baseChange_of_charZero K)

end TauCeti.reductiveCommHopfAlgProperty
