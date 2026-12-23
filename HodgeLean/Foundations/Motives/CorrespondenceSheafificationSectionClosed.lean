module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafComplexSheafificationUnit

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual complex sheafification unit carries a closed global section to a closed section. -/
theorem additivePresheafComplexSheafificationUnit_section_closed (Y : TopCat.{0})
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ)
    (s : (K.X n).obj (op ⊤)) (hs : (K.d n (n + 1)).app (op ⊤) s = 0) :
    (((additiveSheafificationComplexFunctor Y).obj K).d n (n + 1)).hom.app (op ⊤)
      (((additivePresheafComplexSheafificationUnit Y K).f n).app (op ⊤) s) = 0 := by
  let u := additivePresheafComplexSheafificationUnit Y K
  have h := congrArg
    (fun f : K.X n ⟶
      (((TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)).obj
        ((additiveSheafificationComplexFunctor Y).obj K)).X (n + 1) => f.app (op ⊤) s)
    (u.comm n (n + 1))
  change (((additiveSheafificationComplexFunctor Y).obj K).d n (n + 1)).hom.app (op ⊤)
      (((u.f n).app (op ⊤)) s) =
    ((u.f (n + 1)).app (op ⊤)) ((K.d n (n + 1)).app (op ⊤) s) at h
  rw [hs] at h
  exact h.trans (map_zero _)

end HodgeLean.Foundations.Motives
