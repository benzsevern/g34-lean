module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexInclusion

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives

/-- Insert a pure tensor of two global sections into the actual total tensor complex. -/
def additiveTensorPresheafGlobalSection (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (a : (K.X p).obj (op ⊤)) (b : (L.X q).obj (op ⊤)) :
    ((additiveTensorPresheafComplex Y K L).X (p + q)).obj (op ⊤) :=
  (additiveTensorPresheafComplexInclusion Y K L p q (p + q) rfl).app (op ⊤) (a ⊗ₜ[ℤ] b)

end HodgeLean.Foundations.Motives
