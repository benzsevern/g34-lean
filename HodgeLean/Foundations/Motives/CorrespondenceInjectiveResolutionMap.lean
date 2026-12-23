module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveComplexResolutionData
public import HodgeLean.Foundations.Motives.CorrespondenceNonnegativeInjectiveComparisonLift

@[expose] public section

/-! # Resolution maps over maps of source complexes
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Lift an arbitrary source map to the specified injective replacements. -/
def nonnegativeInjectiveComplexResolutionMap
    {C : Type*} [Category* C] [Abelian C] {K L : CochainComplex C ℕ}
    (R : NonnegativeInjectiveComplexResolution K)
    (S : NonnegativeInjectiveComplexResolution L) (f : K ⟶ L) : R.complex ⟶ S.complex := by
  letI := R.quasiIso
  letI := S.injective
  exact Classical.choose (exists_nonnegative_KInjective_comparison_lift R.ι (f ≫ S.ι))

/-- The lifted map commutes with the replacement maps up to an actual homotopy. -/
def nonnegativeInjectiveComplexResolutionMapHomotopy
    {C : Type*} [Category* C] [Abelian C] {K L : CochainComplex C ℕ}
    (R : NonnegativeInjectiveComplexResolution K)
    (S : NonnegativeInjectiveComplexResolution L) (f : K ⟶ L) :
    Homotopy (R.ι ≫ nonnegativeInjectiveComplexResolutionMap R S f) (f ≫ S.ι) := by
  letI := R.quasiIso
  letI := S.injective
  exact Classical.choice (Classical.choose_spec
    (exists_nonnegative_KInjective_comparison_lift R.ι (f ≫ S.ι)))

end HodgeLean.Foundations.Motives
