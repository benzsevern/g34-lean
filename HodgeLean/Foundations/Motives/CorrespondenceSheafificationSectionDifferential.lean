module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafComplexSheafificationUnit

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual complex sheafification unit commutes with global section differentials. -/
theorem additivePresheafComplexSheafificationUnit_section_differential (Y : TopCat.{0})
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ) (n m : ℕ)
    (s : (K.X n).obj (op ⊤)) :
    (((additiveSheafificationComplexFunctor Y).obj K).d n m).hom.app (op ⊤)
      (((additivePresheafComplexSheafificationUnit Y K).f n).app (op ⊤) s) =
    ((additivePresheafComplexSheafificationUnit Y K).f m).app (op ⊤)
      ((K.d n m).app (op ⊤) s) :=
  congrArg
    (fun f : K.X n ⟶
      (((TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)).obj
        ((additiveSheafificationComplexFunctor Y).obj K)).X m => f.app (op ⊤) s)
    ((additivePresheafComplexSheafificationUnit Y K).comm n m)

end HodgeLean.Foundations.Motives
