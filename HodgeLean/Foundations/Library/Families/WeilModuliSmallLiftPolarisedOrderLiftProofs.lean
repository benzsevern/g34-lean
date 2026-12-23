module

public import HodgeLean.Foundations.Library.Families.WeilModuliDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformJointLift
import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerRank

/-! # The local PEL realization over a small complex extension -/

public section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftPolarisedOrderLift

/-- The order acts additively in the group of endomorphisms of `grpObjOverMk`, for any
coefficient ring (the `-3, 0` case is `WeilAnalyticGeneratorFieldSteps.homMk_act_add`). -/
private theorem homMk_weilAct_add {O : Type} [CommRing O] {star' : O → O} {sig g d n : ℕ}
    {S : Type} [CommRing S] {X : PolarisedAbelianScheme g d n S}
    (w : WeilModuli.WeilStructure O star' sig X) (x y : O) :
    letI := X.L.grpObjOverMk
    (Over.homMk (w.act (x + y)) (w.act_over (x + y)) : Over.mk X.f ⟶ Over.mk X.f) =
      Over.homMk (w.act x) (w.act_over x) * Over.homMk (w.act y) (w.act_over y) := by
  let := X.L.grpObjOverMk
  have hpt : ∀ z : O, overHomEquivSchemeHomOver (Over.mk X.f) X.f
      (Over.homMk (w.act z) (w.act_over z) : Over.mk X.f ⟶ Over.mk X.f) =
        CerednikDrinfeld.QM.pushPt (w.act z) (w.act_over z) (overHomEquivSchemeHomOver (Over.mk X.f) X.f (𝟙 _)) :=
    fun z ↦ Subtype.ext (Category.id_comp (w.act z)).symm
  apply (overHomEquivSchemeHomOver (Over.mk X.f) X.f).injective
  rw [X.L.overHomEquivSchemeHomOver_mul (Over.mk X.f), hpt, hpt, hpt]
  exact w.act_add x y X.f _


theorem exists_pel_smallLift_with_polarisingLine_aux
    (a b : ℤ) (hdisc : b ^ 2 + 4 * a < 0) {sig d n : ℕ}
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (X : PolarisedAbelianScheme (2 * sig) d n T)
    (w : WeilModuli.WeilStructure (QuadraticAlgebra ℤ a b) star sig X) :
    let σ := Spec.map (CommRingCat.ofHom (π : T' →+* T))
    ∃ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T')) (c : X.A ⟶ Y)
      (hpb : IsPullback c X.f fY σ),
      Smooth fY ∧ IsProper fY ∧
      ∃ (G : RelativeGroupLaw T' fY)
        (_ : ∀ {U : Scheme.{0}} (t : U ⟶ Spec (CommRingCat.of T)) (P Q : SchemeHomOver t X.f),
          (X.L.mul t P Q).1 ≫ c =
            (G.mul (t ≫ σ)
              ⟨P.1 ≫ c, by rw [Category.assoc, hpb.w, ← Category.assoc, P.2]⟩
              ⟨Q.1 ≫ c, by rw [Category.assoc, hpb.w, ← Category.assoc, Q.2]⟩).1)
        (j : Y ⟶ Y),
        j ≫ fY = fY ∧ w.act ⟨0, 1⟩ ≫ c = c ≫ j ∧
        ∃ LY : Y.Modules, Scheme.Modules.IsInvertible LY ∧
          Nonempty ((Scheme.Modules.pullback c).obj LY ≅ X.pol) := by
  intro σ
  let := X.L.grpObjOverMk
  let ω : QuadraticAlgebra ℤ a b := ⟨0, 1⟩
  let α : QuadraticAlgebra ℤ a b → (Over.mk X.f ⟶ Over.mk X.f) :=
    fun z ↦ Over.homMk (w.act z) (w.act_over z)
  let αh : QuadraticAlgebra ℤ a b →+ Additive (Over.mk X.f ⟶ Over.mk X.f) :=
    AddMonoidHom.mk' (fun z ↦ Additive.ofMul (α z)) (fun x y ↦ homMk_weilAct_add w x y)
  have hzsmul : ∀ (m : ℤ) (z : QuadraticAlgebra ℤ a b), α (m • z) = α z ^ m := fun m z ↦ by
    change Additive.toMul (αh (m • z)) = _
    rw [map_zsmul, toMul_zsmul]
    rfl
  have hneg : ∀ z : QuadraticAlgebra ℤ a b, α (-z) = (α z)⁻¹ := fun z ↦ by
    change Additive.toMul (αh (-z)) = _
    rw [map_neg, toMul_neg]
    rfl
  have hone : α 1 = 𝟙 (Over.mk X.f) := Over.OverMorphism.ext w.act_one
  have hadd : ∀ x y : QuadraticAlgebra ℤ a b, α (x + y) = α x * α y :=
    fun x y ↦ homMk_weilAct_add w x y
  have hj : IsMonHom (α ω) :=
    WeilAnalyticGeneratorFieldSteps.isMonHom_of_isGroupEnd X (w.act ω) (w.act_over ω)
      ⟨w.act_over ω, fun t P Q ↦ w.act_hom ω t P Q⟩
  have hωω : ω * ω = b • ω + a • (1 : QuadraticAlgebra ℤ a b) := by
    ext <;> simp [ω]
  have hstar : star ω = b • (1 : QuadraticAlgebra ℤ a b) + -ω := by
    ext <;> simp [ω]
  have hquad : α ω ≫ α ω = α ω ^ b * (𝟙 (Over.mk X.f)) ^ a := by
    have h1 : α ω ≫ α ω = α (ω * ω) := by
      refine Over.OverMorphism.ext ?_
      simp only [α, Over.comp_left, Over.homMk_left, w.act_mul]
    rw [h1, hωω, hadd, hzsmul, hzsmul, hone]
  have hconj : α (star ω) = (𝟙 (Over.mk X.f)) ^ b * (α ω)⁻¹ := by
    rw [hstar, hadd, hzsmul, hone, hneg]
  obtain ⟨A, hprop, G', hmul, m, L', hL', eL⟩ :=
    AbelianDeformJointLift.exists_group_generator_line_lift_of_smallExtension π hπ hres hsmall
      X.f X.L X.comm X.bundle X.pol X.pol_isInvertible
      (WeilModuliSmallLiftStabilizerRank.isAmpleBySections_of_closedImmersionBySections
        X.pol_veryAmple)
      (α ω) (α (star ω)) hj a b hdisc.ne hquad hconj (w.rosati ω)
  exact ⟨A.Y, A.g, A.reduction, A.pullback, A.smooth, hprop, G', hmul, m.hom, m.overBase,
    m.reduce.symm, L', hL', eL⟩

#print axioms exists_pel_smallLift_with_polarisingLine_aux

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftPolarisedOrderLift
