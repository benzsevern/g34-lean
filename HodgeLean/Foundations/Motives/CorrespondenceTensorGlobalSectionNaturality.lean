module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorComplexInclusionNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafGlobalSection
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafMapEvaluation

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Actual tensor maps preserve the global pure tensor sections. -/
theorem additiveTensorPresheafGlobalSection_naturality (Y : TopCat.{0})
    {K L K' L' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    (f : K ⟶ K') (g : L ⟶ L') (p q : ℕ)
    (a : (K.X p).obj (op ⊤)) (b : (L.X q).obj (op ⊤)) :
    ((additiveTensorPresheafComplexMap Y f g).f (p + q)).app (op ⊤)
      (additiveTensorPresheafGlobalSection Y K L p q a b) =
    additiveTensorPresheafGlobalSection Y K' L' p q
      ((f.f p).app (op ⊤) a) ((g.f q).app (op ⊤) b) := by
  have h := NatTrans.congr_app
    (additiveTensorPresheafComplexInclusion_naturality Y f g p q (p + q) rfl) (op ⊤)
  have he := ConcreteCategory.congr_hom h (a ⊗ₜ[ℤ] b)
  change ((additiveTensorPresheafComplexMap Y f g).f (p + q)).app (op ⊤)
    (additiveTensorPresheafGlobalSection Y K L p q a b) =
    (additiveTensorPresheafComplexInclusion Y K' L' p q (p + q) rfl).app (op ⊤)
      ((additiveTensorPresheafMap (f.f p) (g.f q)).app (op ⊤) (a ⊗ₜ[ℤ] b)) at he
  rw [additiveTensorPresheafMap_tmul] at he
  exact he

end HodgeLean.Foundations.Motives
