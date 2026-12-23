module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExtClassLiftCocycle

@[expose] public section

/-! Extension classes computed after an actual coefficient augmentation. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CochainComplex HomComplex
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- A lift of the actual coefficient augmentation computes the extension as the negative literal quotient cocycle.
Source: Weibel, An Introduction to Homological Algebra, §3.4; Mathlib ShiftedHom.comp_mk₀. -/
theorem extClass_augmentation_lift
    {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C] [HasDerivedCategory C]
    (S : ShortComplex C) (hS : S.ShortExact)
    (I : CochainComplex C ℤ) [I.IsKInjective]
    (ι : (CochainComplex.singleFunctor C 0).obj S.X₁ ⟶ I)
    (b : S.X₂ ⟶ I.X 0) (w : S.X₃ ⟶ I.X 1)
    (hw : w ≫ I.d 1 2 = 0)
    (hb : S.f ≫ b = (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₁).inv ≫ ι.f 0)
    (hd : S.g ≫ w = b ≫ I.d 0 1) :
    kInjectiveDerivedHomAddEquivCohomologyClass
      ((CochainComplex.singleFunctor C 0).obj S.X₃) I 1
      (hS.extClass.hom ≫ (CategoryTheory.shiftFunctor _ (1 : ℤ)).map
        (DerivedCategory.Q.map ι)) =
      CohomologyClass.mk (-Cocycle.fromSingleMk w (zero_add 1) 2 rfl hw) := by
  have h := extClass_lift_cocycle S hS I 0
    (Cochain.fromSingleMk b (zero_add 0)) (Cocycle.ofHom ι)
    (Cocycle.fromSingleMk w (zero_add 1) 2 rfl hw)
    (by
      rw [← Cochain.fromSingleMk_precomp, hb]
      change Cochain.fromSingleMk _ (zero_add 0) = Cochain.ofHom ι
      simpa only [Cochain.fromSingleEquiv, Cochain.ofHom_v, AddEquiv.coe_mk,
        Equiv.coe_fn_mk] using
        Cochain.fromSingleMk_fromSingleEquiv (zero_add 0) (Cochain.ofHom ι))
    (by
      change δ 0 1 (Cochain.fromSingleMk b (zero_add 0)) =
        (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.g)).comp
          (Cochain.fromSingleMk w (zero_add 1)) (zero_add 1)
      rw [Cochain.δ_fromSingleMk b (zero_add 0) 1 1 (zero_add 1),
        ← Cochain.fromSingleMk_precomp, hd])
  have hι : Cocycle.equivHomShift.symm (Cocycle.ofHom ι) =
      ShiftedHom.mk₀ (0 : ℤ) rfl ι := by
    apply Cocycle.equivHomShift.injective
    rw [AddEquiv.apply_symm_apply]
    ext p
    simp [Cocycle.equivHomShift_apply, ShiftedHom.mk₀,
      Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero p),
      Cochain.comp_v _ _ (add_zero 0) p p p (add_zero p) (add_zero p),
      CategoryTheory.shiftFunctorZero', CochainComplex.shiftFunctorZero_inv_app_f]
  rw [hι, ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀] at h
  simpa using h

#print axioms extClass_augmentation_lift
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
