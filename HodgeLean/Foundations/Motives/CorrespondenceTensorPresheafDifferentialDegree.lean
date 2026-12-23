module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafInclusionDifferential

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives

/-- The signed tensor differential formula with an explicitly indexed output degree. -/
theorem additiveTensorPresheafComplexInclusion_differentialOf (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ) (p q n : ℕ)
    (hn : p + q + 1 = n) :
    additiveTensorPresheafComplexInclusion Y K L p q (p + q) rfl ≫
      (additiveTensorPresheafComplex Y K L).d (p + q) n =
    additiveTensorPresheafMap (K.d p (p + 1)) (𝟙 (L.X q)) ≫
      additiveTensorPresheafComplexInclusion Y K L (p + 1) q n (by omega) +
    ((-1 : ℤˣ) ^ p) •
      (additiveTensorPresheafMap (𝟙 (K.X p)) (L.d q (q + 1)) ≫
        additiveTensorPresheafComplexInclusion Y K L p (q + 1) n (by omega)) := by
  subst n
  exact additiveTensorPresheafComplexInclusion_differential Y K L p q

end HodgeLean.Foundations.Motives
