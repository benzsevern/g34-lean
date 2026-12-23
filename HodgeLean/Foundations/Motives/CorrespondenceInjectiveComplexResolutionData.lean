module

public import HodgeLean.Foundations.Motives.CorrespondenceNonnegativeInjectiveResolution

@[expose] public section

noncomputable section
open CategoryTheory HomologicalComplex
namespace HodgeLean.Foundations.Motives

/-- Data of an actual nonnegative injective replacement of a complex. -/
structure NonnegativeInjectiveComplexResolution {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℕ) where
  complex : CochainComplex C ℕ
  ι : K ⟶ complex
  injective : ∀ n, Injective (complex.X n)
  quasiIso : QuasiIso ι

end HodgeLean.Foundations.Motives
