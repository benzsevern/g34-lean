module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExtClassLiftCocycle

@[expose] public section

/-! Graded extension-class computation from actual resolution morphisms. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CochainComplex HomComplex
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- An actual lift into a resolution term computes the extension-class action with its graded sign.
Source: Weibel, An Introduction to Homological Algebra, §3.4; Mathlib HomComplex.Cochain.fromSingleMk_precomp. -/
theorem extClass_lift_morphism
    {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C] [HasDerivedCategory C]
    (S : ShortComplex C) (hS : S.ShortExact)
    (I : CochainComplex C ℤ) [I.IsKInjective] (n : ℤ)
    (b : S.X₂ ⟶ I.X n) (z : S.X₁ ⟶ I.X n) (w : S.X₃ ⟶ I.X (n + 1))
    (hz : z ≫ I.d n (n + 1) = 0)
    (hw : w ≫ I.d (n + 1) (n + 1 + 1) = 0)
    (hb : S.f ≫ b = z) (hd : S.g ≫ w = b ≫ I.d n (n + 1)) :
    kInjectiveDerivedHomAddEquivCohomologyClass
      ((CochainComplex.singleFunctor C 0).obj S.X₃) I (n + 1)
      (hS.extClass.hom.comp
        (ShiftedHom.map (Cocycle.equivHomShift.symm
          (Cocycle.fromSingleMk z (zero_add n) (n + 1) rfl hz)) DerivedCategory.Q) rfl) =
      CohomologyClass.mk ((n + 1).negOnePow •
        Cocycle.fromSingleMk w (zero_add (n + 1)) (n + 1 + 1) rfl hw) := by
  apply extClass_lift_cocycle S hS I n (Cochain.fromSingleMk b (zero_add n))
  · change (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.f)).comp
      (Cochain.fromSingleMk b (zero_add n)) (zero_add n) =
        Cochain.fromSingleMk z (zero_add n)
    rw [← Cochain.fromSingleMk_precomp, hb]
  · change δ n (n + 1) (Cochain.fromSingleMk b (zero_add n)) =
      (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.g)).comp
        (Cochain.fromSingleMk w (zero_add (n + 1))) (zero_add (n + 1))
    rw [Cochain.δ_fromSingleMk b (zero_add n) (n + 1) (n + 1) (zero_add (n + 1)),
      ← Cochain.fromSingleMk_precomp, hd]

#print axioms extClass_lift_morphism
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
