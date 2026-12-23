module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafSectionHypercohomologyClass

@[expose] public section

/-! # Independence of section-class presentations
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Opposite
namespace HodgeLean.Foundations.Motives

/-- Equal closed sections give the same actual hypercohomology class. -/
theorem presheafSectionHypercohomologyClass_congr (X : Over (Spec ↧ℂ))
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℕ)
    (n : ℕ) (a b : (K.X n).obj (op ⊤))
    (ha : (K.d n (n + 1)).app (op ⊤) a = 0)
    (hb : (K.d n (n + 1)).app (op ⊤) b = 0) (h : a = b) :
    presheafSectionHypercohomologyClass X K n a ha =
      presheafSectionHypercohomologyClass X K n b hb := by
  subst b
  rfl

end HodgeLean.Foundations.Motives
