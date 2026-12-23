module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafificationSectionDifferential

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives

/-- Every actual differential section in a sheaf complex is closed. -/
theorem additiveSheafComplex_differential_section_closed (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (i n : ℕ)
    (s : (I.X i).obj.obj (op ⊤)) :
    (I.d n (n + 1)).hom.app (op ⊤) ((I.d i n).hom.app (op ⊤) s) = 0 :=
  ConcreteCategory.congr_hom
    (congrArg (fun f : I.X i ⟶ I.X (n + 1) => f.hom.app (op ⊤))
      (I.d_comp_d i n (n + 1))) s

end HodgeLean.Foundations.Motives
