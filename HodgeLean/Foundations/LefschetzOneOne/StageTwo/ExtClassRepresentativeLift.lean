module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExtClassLiftMorphism

@[expose] public section

/-! Extension action on a specified derived cohomology representative. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CochainComplex HomComplex
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The extension action on a specified cohomology representative is evaluated by an actual lift and its quotient differential, with the graded sign retained.
Source: Weibel, An Introduction to Homological Algebra, §3.4. -/
theorem extClass_representative_lift
    {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C] [HasDerivedCategory C]
    (S : ShortComplex C) (hS : S.ShortExact)
    (I : CochainComplex C ℤ) [I.IsKInjective] (n : ℤ)
    (e : ShiftedHom (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj S.X₁))
      (DerivedCategory.Q.obj I) n)
    (b : S.X₂ ⟶ I.X n) (z : S.X₁ ⟶ I.X n) (w : S.X₃ ⟶ I.X (n + 1))
    (hz : z ≫ I.d n (n + 1) = 0)
    (hw : w ≫ I.d (n + 1) (n + 1 + 1) = 0)
    (he : kInjectiveDerivedHomAddEquivCohomologyClass _ I n e =
      CohomologyClass.mk (Cocycle.fromSingleMk z (zero_add n) (n + 1) rfl hz))
    (hb : S.f ≫ b = z) (hd : S.g ≫ w = b ≫ I.d n (n + 1)) :
    kInjectiveDerivedHomAddEquivCohomologyClass
      ((CochainComplex.singleFunctor C 0).obj S.X₃) I (n + 1)
      (hS.extClass.hom.comp e rfl) =
      CohomologyClass.mk ((n + 1).negOnePow •
        Cocycle.fromSingleMk w (zero_add (n + 1)) (n + 1 + 1) rfl hw) := by
  have h := congrArg (kInjectiveDerivedHomAddEquivCohomologyClass _ I n).symm he
  rw [AddEquiv.symm_apply_apply,
    kInjectiveDerivedHomAddEquivCohomologyClass_symm_mk] at h
  rw [h]
  exact extClass_lift_morphism S hS I n b z w hz hw hb hd

#print axioms extClass_representative_lift
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
