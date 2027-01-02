/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Dimension.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Dimension.Reductive
import TauCeti.Algebra.AlgebraicGroup.Reductive.JacobsonMorozov
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Basic
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Solvable.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Submodule.Finrank

/-!
# Two Borel subgroups contain a common maximal torus

Let `G` be a reductive group over a field of characteristic zero. This file proves that any two
Borel subgroups `B` and `C` of `G` contain a common maximal torus of `G`. This is the geometric
input of the Bruhat decomposition. The field need not be algebraically closed: `B` and `C` are
subgroups defined over it that are Borel subgroups over its algebraic closure, and the torus, which
is defined over it too, need not be split.

The proof counts dimensions of Lie algebras. Let `T` be a maximal torus of `B`, and write `R_u` for
the unipotent radical.

* `Lie B` is orthogonal to `Lie R_u(B)` for the Killing form of `Lie G`, because `Lie R_u(B)` is an
  ideal of `Lie B` acting nilpotently on `Lie G`.
* The kernel of the Killing form is the centre of `Lie G`, which contains no nonzero nilpotent
  tangent vector, so it meets `Lie R_u(B)` trivially.
* `2 dim B = dim G + dim T`
  (`TauCeti.reductiveCommHopfAlgProperty.two_mul_finrank_lieSubalgebra`).

Together these give `dim (Lie B ∩ Lie C) ≥ dim T + dim (Lie R_u(B) ∩ Lie R_u(C))`. Now let `D` be
the identity component of `B ∩ C`, a connected solvable group with Lie algebra `Lie B ∩ Lie C`, and
let `S` be a maximal torus of `D`. Then `Lie D = Lie R_u(D) + Lie S`, and `R_u(D)` lies in both
`R_u(B)` and `R_u(C)`. Hence `dim S ≥ dim T`, so `S` is a maximal torus of `G`. In characteristic
zero a maximal torus stays maximal over the algebraic closure, so none of this needs the field to be
algebraically closed.

Closed subgroups are cut out by Hopf ideals of the coordinate algebra, which reverses inclusions:
`B ≤ I` says that the subgroup cut out by `B` contains the one cut out by `I`.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.finrank_lieSubalgebra_add_finrank_inf_le`: the lower bound
  for the dimension of `Lie B ∩ Lie C`.
* `TauCeti.reductiveCommHopfAlgProperty.exists_isMaximalTorus_le_le`: two Borel subgroups contain a
  common maximal torus.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §14, for the statement.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §16.4, for the
  analogous argument on Borel subalgebras.
-/

public section

open Module

namespace TauCeti

universe u

open FiniteTypeCommHopfAlgCat

namespace reductiveCommHopfAlgProperty

variable {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The intersection of two Borel subgroups is large.** If `B` and `C` are Borel subgroups of a
reductive group `G` over a field of characteristic zero and `T` is a maximal torus of `G`, then
`dim (Lie B ∩ Lie C) ≥ dim Lie T + dim (Lie R_u(B) ∩ Lie R_u(C))`.

Indeed `Lie B + Lie C` is orthogonal to `W = Lie R_u(B) ∩ Lie R_u(C)` for the Killing form, whose
kernel is the centre of `Lie G` and so meets `W` trivially. Hence `dim (Lie B + Lie C)` is at most
`dim G - dim W`, while `dim B + dim C = dim G + dim T`. -/
theorem finrank_lieSubalgebra_add_finrank_inf_le (hH : reductiveCommHopfAlgProperty k H)
    {B C I : HopfIdeal k H} (hB : HopfIdeal.IsBorel k H.obj B)
    (hC : HopfIdeal.IsBorel k H.obj C) (hI : HopfIdeal.IsMaximalTorus k H.obj I) :
    finrank k (I.lieSubalgebra (B := k)) +
        finrank k ↥((B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule ⊓
          (C.unipotentRadical.lieSubalgebra (B := k)).toSubmodule) ≤
      finrank k ↥((B.lieSubalgebra (B := k)).toSubmodule ⊓
        (C.lieSubalgebra (B := k)).toSubmodule) := by
  have := hH.hasCentralRadical_lieAlgebra
  let κ := killingForm k (Derivation k H (Bialgebra.CounitAlgebra k H k))
  set b := (B.lieSubalgebra (B := k)).toSubmodule with hb
  set c := (C.lieSubalgebra (B := k)).toSubmodule with hc
  set W := (B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule ⊓
    (C.unipotentRadical.lieSubalgebra (B := k)).toSubmodule
  have horth (E : HopfIdeal k H) : (E.lieSubalgebra (B := k)).toSubmodule ≤
      κ.orthogonal (E.unipotentRadical.lieSubalgebra (B := k)).toSubmodule := fun x hx w hw ↦
    (LieModule.traceForm_comm ..).trans
      (HopfIdeal.killingForm_eq_zero_of_mem_lieSubalgebra_unipotentRadical hx hw)
  have hker : W ⊓ κ.ker = ⊥ := by
    rw [← LieIdeal.coe_killingCompl_top, killingCompl_top_eq_center]
    exact ((hH.disjoint_lieSubalgebra_center_of_unipotent
      ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
        B.smoothUnipotent_unipotentRadical).2).mono_left inf_le_left).eq_bot
  have h₁ := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := κ) W
  rw [hker, finrank_bot] at h₁
  have h₂ : finrank k ↥(b ⊔ c) ≤ finrank k (κ.orthogonal W) := Submodule.finrank_mono (sup_le
    ((horth B).trans (LinearMap.BilinForm.orthogonal_le inf_le_left))
    ((horth C).trans (LinearMap.BilinForm.orthogonal_le inf_le_right)))
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq b c
  have h₄ := hH.two_mul_finrank_lieSubalgebra hB hI
  have h₅ := hB.finrank_lieSubalgebra_eq hC
  rw [← LieSubalgebra.finrank_toSubmodule, ← hb] at h₄
  rw [← LieSubalgebra.finrank_toSubmodule, ← LieSubalgebra.finrank_toSubmodule, ← hb, ← hc] at h₅
  lia

/-- **Any two Borel subgroups of a reductive group contain a common maximal torus**, over a field of
characteristic zero. The Borel subgroups and the torus are defined over this field, which need not
be algebraically closed. In Hopf ideal order, `B ≤ I` says that the
subgroup cut out by `B` contains the torus cut out by `I`. -/
theorem exists_isMaximalTorus_le_le (hH : reductiveCommHopfAlgProperty k H)
    {B C : HopfIdeal k H} (hB : HopfIdeal.IsBorel k H.obj B) (hC : HopfIdeal.IsBorel k H.obj C) :
    ∃ I : HopfIdeal k H, HopfIdeal.IsMaximalTorus k H.obj I ∧ B ≤ I ∧ C ≤ I := by
  obtain ⟨J, hJ⟩ := HopfIdeal.exists_isMaximalTorus H
  -- Let `D` be the identity component of the intersection, and `S` a maximal torus of `D`.
  let D := (B ⊔ C).identityComponent
  have hBD : B ≤ D := le_sup_left.trans (B ⊔ C).le_identityComponent
  have hCD : C ≤ D := le_sup_right.trans (B ⊔ C).le_identityComponent
  have hD' : HopfIdeal.IsBorelCandidate k H D :=
    .mk (smoothCommHopfAlgProperty_of_charZero k _)
      (B ⊔ C).geometricallyConnected_identityComponent
      (geometricallySolvablePointsCommHopfAlgProperty_of_surjective k
        (CommHopfAlgCat.quotientMapOfLe H.obj hBD) (CommHopfAlgCat.quotientMapOfLe_surjective _ _)
        hB.isBorelCandidate.geometricallySolvable)
  obtain ⟨S, hDS, hS, hSD⟩ := HopfIdeal.exists_isMaximalTorus_map_mkBialgHom D
  -- `Lie D = Lie B ∩ Lie C` is the sum of `Lie S` and `Lie R_u(D)`, and `R_u(D)` lies in both
  -- unipotent radicals. So the bound on the dimension of the intersection gives `dim S ≥ dim J`.
  have hD : (D.lieSubalgebra (B := k)).toSubmodule =
      (B.lieSubalgebra (B := k)).toSubmodule ⊓ (C.lieSubalgebra (B := k)).toSubmodule := by
    rw [HopfIdeal.lieSubalgebra_identityComponent]
    ext d
    exact HopfIdeal.mem_lieSubalgebra_sup_iff B C d
  have hsum := HopfIdeal.IsMaximalTorus.lieSubalgebra_unipotentRadical_sup_eq_lieSubalgebra hD'
    (hSD.baseChange_of_charZero (AlgebraicClosure k)) hDS
  have hDu := ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
    D.smoothUnipotent_unipotentRadical).2
  have hU : (D.unipotentRadical.lieSubalgebra (B := k)).toSubmodule ≤
      (B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule ⊓
        (C.unipotentRadical.lieSubalgebra (B := k)).toSubmodule :=
    le_inf
      (HopfIdeal.lieSubalgebra_antitone (HopfIdeal.unipotentRadical_le_of_unipotent
        hB.isBorelCandidate (hBD.trans D.le_unipotentRadical) hDu))
      (HopfIdeal.lieSubalgebra_antitone (HopfIdeal.unipotentRadical_le_of_unipotent
        hC.isBorelCandidate (hCD.trans D.le_unipotentRadical) hDu))
  have h₁ := hH.finrank_lieSubalgebra_add_finrank_inf_le hB hC hJ
  have h₂ := Submodule.finrank_mono hU
  have h₃ := Submodule.finrank_add_le_finrank_add_finrank
    (D.unipotentRadical.lieSubalgebra (B := k)).toSubmodule (S.lieSubalgebra (B := k)).toSubmodule
  rw [hsum, hD, LieSubalgebra.finrank_toSubmodule (S.lieSubalgebra (B := k))] at h₃
  exact ⟨S, (hJ.baseChange_of_charZero (AlgebraicClosure k)).of_finrank_lieSubalgebra_le hS
    (by lia), hBD.trans hDS, hCD.trans hDS⟩

end reductiveCommHopfAlgProperty

end TauCeti
