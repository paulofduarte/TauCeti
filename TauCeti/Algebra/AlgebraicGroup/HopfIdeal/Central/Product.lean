/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Product.Homomorphism
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Finiteness
import TauCeti.Algebra.AlgebraicGroup.Product.CentralPoint

/-!
# The product of a central subgroup and a closed subgroup

Let `Z` and `N` be closed subgroups of an affine group `G`, with `Z` central. Multiplication
`Z × N → G`, `(z, n) ↦ z n`, is then a homomorphism of affine groups. This file constructs its
coordinate morphism and proves that its kernel is central. The kernel consists of the pairs
`(z, z⁻¹)` with `z` in `Z ∩ N`, so it is finite if `Z ∩ N` is.

Over a field, if `N` maps onto the quotient `G ⧸ Z`, then multiplication `Z × N → G` is faithfully
flat. If moreover `Z ∩ N` is finite, it is a central isogeny.

## Main definitions

* `CommHopfAlgCat.centralProductMap`: the coordinate morphism of `Z × N → G`.

## Main results

* `TauCeti.CommHopfAlgCat.isCentral_kernelHopfIdeal_centralProductMap`: its kernel is central.
* `TauCeti.CommHopfAlgCat.moduleFinite_quotient_kernelHopfIdeal_centralProductMap`: its kernel is
  finite if `Z ∩ N` is.
* `TauCeti.CommHopfAlgCat.faithfullyFlat_centralProductMap`: over a field, multiplication is
  faithfully flat if `N` maps onto `G ⧸ Z`.
* `TauCeti.CommHopfAlgCat.quotientPointsSubgroup_sup_quotientPointsSubgroup_eq_top`: if
  multiplication is of finite type and faithfully flat, then `G = Z · N` on geometric points.
* `TauCeti.CommHopfAlgCat.isCentralIsogeny_centralProductMap`: the criterion for multiplication to
  be a central isogeny.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 2 and 5.
-/

public section

open _root_.CommHopfAlgCat

open CategoryTheory TensorProduct WithConv

namespace TauCeti.CommHopfAlgCat

open _root_.TauCeti.Bialgebra.TensorProduct

universe u v w

section Ring

variable {R : Type u} [CommRing R] (H : _root_.CommHopfAlgCat.{v} R) (I J : HopfIdeal R H)

/-- The coordinate morphism of multiplication `Z × N → G`, `(z, n) ↦ z n`, where the central closed
subgroup `Z` is cut out by `I` and the closed subgroup `N` is cut out by `J`. -/
noncomputable def _root_.CommHopfAlgCat.centralProductMap (hI : I.IsCentral) :
    H ⟶ _root_.CommHopfAlgCat.of R (quotient H I ⊗[R] quotient H J) :=
  _root_.CommHopfAlgCat.ofHom <|
    AffineGroup.Product.lift (mkQuotient H I).hom (mkQuotient H J).hom <|
      (isCentralPoint_mapDomain_mkQuotient H hI _).commute _

variable {H I J} (hI : I.IsCentral)

/-- On points, `centralProductMap` is `(z, n) ↦ z n`. -/
theorem mapDomain_centralProductMap {A : Type w} [CommRing A] [Algebra R A]
    (p : WithConv (quotient H I ⊗[R] quotient H J →ₐ[R] A)) :
    BialgHom.mapDomain (centralProductMap H I J hI).hom p =
      BialgHom.mapDomain (mkQuotient H I).hom (BialgHom.mapDomain includeLeft p) *
        BialgHom.mapDomain (mkQuotient H J).hom (BialgHom.mapDomain includeRight p) :=
  AffineGroup.Product.mapDomain_lift _ _ _ p

/-- Multiplication `Z × N → G` restricts to the inclusion of `Z`. -/
@[simp]
theorem projectLeft_comp_centralProductMap :
    projectLeft.comp (centralProductMap H I J hI).hom = (mkQuotient H I).hom :=
  AffineGroup.Product.projectLeft_comp_lift _ _ _

/-- Multiplication `Z × N → G` restricts to the inclusion of `N`. -/
@[simp]
theorem projectRight_comp_centralProductMap :
    projectRight.comp (centralProductMap H I J hI).hom = (mkQuotient H J).hom :=
  AffineGroup.Product.projectRight_comp_lift _ _ _

/-- A point `(z, n)` lies in the kernel of multiplication `Z × N → G` exactly when `z n = 1`. -/
theorem mem_quotientPointsSubgroup_kernelHopfIdeal_centralProductMap_iff (A : CommAlgCat.{w} R)
    (p : HopfAlgebra.points (R := R) (H := quotient H I ⊗[R] quotient H J) A) :
    p ∈ quotientPointsSubgroup (.of R (quotient H I ⊗[R] quotient H J))
        (kernelHopfIdeal (centralProductMap H I J hI)) A ↔
      BialgHom.mapDomain (mkQuotient H I).hom (BialgHom.mapDomain includeLeft p) *
        BialgHom.mapDomain (mkQuotient H J).hom (BialgHom.mapDomain includeRight p) = 1 := by
  rw [← mapPointsFunctor_app_eq_one_iff, ← mapDomain_centralProductMap hI,
    BialgHom.mapDomain_apply]

/-- **The kernel of multiplication `Z × N → G` is central.** -/
theorem isCentral_kernelHopfIdeal_centralProductMap :
    (kernelHopfIdeal (centralProductMap H I J hI)).IsCentral := by
  rw [isCentral_iff_forall_isCentralPoint]
  intro A p hp
  rw [mem_quotientPointsSubgroup_kernelHopfIdeal_centralProductMap_iff] at hp
  have hz : HopfAlgebra.IsCentralPoint
      (BialgHom.mapDomain (mkQuotient H I).hom (BialgHom.mapDomain includeLeft p)) :=
    isCentralPoint_mapDomain_mkQuotient H hI _
  have : _root_.Coalgebra.IsCocomm R (quotient H I) := hI.isCocomm_quotient
  refine HopfAlgebra.isCentralPoint_tensorProduct_iff.mpr
    ⟨HopfAlgebra.isCentralPoint_of_isCocomm _, ?_⟩
  -- The component in `N` is central in `G`, because its product with a central point is trivial.
  -- So it is central in `N`.
  have hn := hz.isCentralPoint_mul_iff_right.mp (hp ▸ HopfAlgebra.isCentralPoint_one)
  rw [HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ n
  refine Commute.of_map (BialgHom.mapDomain_injective_of_surjective (mkQuotient H J).hom
    (mkQuotient_surjective H J)) ?_
  rw [BialgHom.mapDomain_mapValue_apply]
  exact hn.commute_mapValue φ _

/-- **If `Z ∩ N` is finite, then so is the kernel of multiplication `Z × N → G`.** -/
theorem moduleFinite_quotient_kernelHopfIdeal_centralProductMap
    [Module.Finite R (H ⧸ (I ⊔ J).toIdeal)] :
    Module.Finite R ((quotient H I ⊗[R] quotient H J) ⧸
      (kernelHopfIdeal (centralProductMap H I J hI)).toIdeal) := by
  set K := kernelHopfIdeal (centralProductMap H I J hI)
  let T := _root_.CommHopfAlgCat.of R (quotient H I ⊗[R] quotient H J)
  let A : CommAlgCat R := .of R (quotient T K)
  -- The universal point `(z, n)` of the kernel; `zG` and `nG` are its components, viewed in `G`.
  let p : WithConv (T →ₐ[R] A) := universalPoint T K
  let zG : WithConv (H →ₐ[R] A) :=
    BialgHom.mapDomain (mkQuotient H I).hom (BialgHom.mapDomain includeLeft p)
  let nG : WithConv (H →ₐ[R] A) :=
    BialgHom.mapDomain (mkQuotient H J).hom (BialgHom.mapDomain includeRight p)
  have hmul : zG * nG = 1 :=
    (mem_quotientPointsSubgroup_kernelHopfIdeal_centralProductMap_iff hI A p).mp
      (universalPoint_mem_quotientPointsSubgroup T K)
  have hz : zG ∈ quotientPointsSubgroup H I A :=
    quotientPointsHom_mem_quotientPointsSubgroup H I A _
  have hn : nG ∈ quotientPointsSubgroup H (I ⊔ J) A := by
    rw [quotientPointsSubgroup_sup]
    exact ⟨(Subgroup.mul_mem_cancel_left _ hz).mp (hmul ▸ one_mem _),
      quotientPointsHom_mem_quotientPointsSubgroup H J A _⟩
  rw [mem_quotientPointsSubgroup_iff] at hn
  have hzG (h : H) : zG.ofConv h = p.ofConv ((mkQuotient H I).hom h ⊗ₜ 1) := by
    simp only [zG, BialgHom.mapDomain_apply]
    exact congrArg p.ofConv (includeLeft_apply _)
  have hnG (h : H) : nG.ofConv h = p.ofConv (1 ⊗ₜ (mkQuotient H J).hom h) := by
    simp only [nG, BialgHom.mapDomain_apply]
    exact congrArg p.ofConv (includeRight_apply _)
  let r : (H ⧸ (I ⊔ J).toIdeal) →ₐ[R] A := (liftQuotientPoint H (I ⊔ J) A nG hn).ofConv
  have hr (h : H) : r (Ideal.Quotient.mk _ h) = nG.ofConv h :=
    liftQuotientPoint_mk H (I ⊔ J) A nG hn h
  refine Module.Finite.of_surjective r.toLinearMap ?_
  suffices h : r.range = ⊤ from AlgHom.range_eq_top r |>.mp h
  have hleft (a : quotient H I) : p.ofConv (a ⊗ₜ 1) ∈ r.range := by
    obtain ⟨h, rfl⟩ := mkQuotient_surjective H I a
    refine ⟨Ideal.Quotient.mk _ (HopfAlgebra.antipode R h), ?_⟩
    rw [← hzG, eq_inv_of_mul_eq_one_left hmul]
    exact (hr _).trans (WithConv.algHom_inv_apply nG h).symm
  have hright (b : quotient H J) : p.ofConv (1 ⊗ₜ b) ∈ r.range := by
    obtain ⟨h, rfl⟩ := mkQuotient_surjective H J b
    exact ⟨Ideal.Quotient.mk _ h, (hr h).trans (hnG h)⟩
  rw [eq_top_iff]
  rintro x -
  obtain ⟨t, rfl⟩ := mkQuotient_surjective T K x
  rw [← BialgHom.coe_toAlgHom, ← ofConv_universalPoint]
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul a b =>
    have := mul_mem (hleft a) (hright b)
    rwa [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at this

/-- **If multiplication `Z × N → G` is of finite type and faithfully flat, then `G = Z · N` on
geometric points.** Every point of `G` valued in an algebraically closed field is a product of
points of `Z` and `N`. The groups themselves need not be of finite type over the base ring. -/
theorem quotientPointsSubgroup_sup_quotientPointsSubgroup_eq_top
    (hfinite : (centralProductMap H I J hI).hom.toAlgHom.FiniteType)
    (hflat : (centralProductMap H I J hI).hom.toAlgHom.toRingHom.FaithfullyFlat)
    (F : Type w) [Field F] [Algebra R F] [IsAlgClosed F] :
    quotientPointsSubgroup H I (.of R F) ⊔ quotientPointsSubgroup H J (.of R F) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun g ↦ ?_
  obtain ⟨p, hp⟩ := mapPointsFunctor_app_surjective_of_faithfullyFlat F _ hfinite hflat g
  have hg := (mapDomain_centralProductMap hI (A := F) p).symm.trans <|
    (BialgHom.mapDomain_apply _ _).trans
      ((CommHopfAlgCat.Hom.mapPointsFunctor_app_apply _ _ _).symm.trans hp)
  rw [← hg]
  exact Subgroup.mul_mem_sup (quotientPointsHom_mem_quotientPointsSubgroup H I (.of R F) _)
    (quotientPointsHom_mem_quotientPointsSubgroup H J (.of R F) _)

end Ring

section Field

variable {k : Type u} [Field k] {H Q : _root_.CommHopfAlgCat.{u} k} {I J : HopfIdeal k H}
  (hI : I.IsCentral)

/-- **If `N` maps onto the quotient of `G` by `Z`, then multiplication `Z × N → G` is faithfully
flat.** The quotient of `G` is given by a coordinate morphism `p` with kernel `Z`, and the
hypothesis on `N` is that the composite `N → G → Spec Q` is injective on coordinate algebras. -/
theorem faithfullyFlat_centralProductMap (p : Q ⟶ H) (hp : kernelHopfIdeal p = I)
    (hpJ : Function.Injective (p ≫ mkQuotient H J).hom) :
    (centralProductMap H I J hI).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  subst hp
  set m := centralProductMap H (kernelHopfIdeal p) J hI
  refine CommHopfAlgCat.Hom.faithfullyFlat_of_comp_of_kernelCompositeMap m p
    (CommHopfAlgCat.Hom.faithfullyFlat_of_injective _ ?_)
    (CommHopfAlgCat.Hom.faithfullyFlat_of_injective _ ?_)
  · have h : (p ≫ mkQuotient H J).hom = projectRight.comp (p ≫ m).hom := by
      rw [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp, ← BialgHom.comp_assoc,
        projectRight_comp_centralProductMap]
    rw [h] at hpJ
    exact Function.Injective.of_comp hpJ
  · -- The first projection induces a retraction of the restriction to kernels.
    have hm : m ≫ _root_.CommHopfAlgCat.ofHom projectLeft = mkQuotient H (kernelHopfIdeal p) :=
      _root_.CommHopfAlgCat.hom_ext (projectLeft_comp_centralProductMap hI)
    have hle : (kernelHopfIdeal (p ≫ m)).toIdeal ≤
        RingHom.ker (_root_.CommHopfAlgCat.ofHom (projectLeft (R := k)
          (H₁ := quotient H (kernelHopfIdeal p)) (H₂ := quotient H J))).hom.toAlgHom.toRingHom := by
      rw [← comp_eq_unit_comp_counit_iff, Category.assoc, hm, comp_mkQuotient_kernelHopfIdeal]
    have hr : kernelCompositeMap p m ≫ liftQuotient _ _ hle = 𝟙 _ := by
      apply mkQuotient_hom_ext
      rw [mkQuotient_comp_kernelCompositeMap_assoc, mkQuotient_comp_liftQuotient, hm,
        Category.comp_id]
    exact Function.LeftInverse.injective (g := (liftQuotient _ _ hle).hom) fun x ↦
      congr($(hr).hom x)

/-- **A criterion for multiplication `Z × N → G` to be a central isogeny.** It suffices that `N`
maps onto the quotient of `G` by `Z` and that `Z ∩ N` is finite. -/
theorem isCentralIsogeny_centralProductMap [Module.Finite k (H ⧸ (I ⊔ J).toIdeal)] (p : Q ⟶ H)
    (hp : kernelHopfIdeal p = I) (hpJ : Function.Injective (p ≫ mkQuotient H J).hom) :
    IsCentralIsogeny (centralProductMap H I J hI) := by
  have hflat := faithfullyFlat_centralProductMap hI p hp hpJ
  exact (isCentralIsogeny_iff _).mpr
    ⟨(finite_iff_moduleFinite_quotient_kernelHopfIdeal _ hflat).mpr
      (moduleFinite_quotient_kernelHopfIdeal_centralProductMap hI), hflat,
      isCentral_kernelHopfIdeal_centralProductMap hI⟩

end Field

end TauCeti.CommHopfAlgCat
