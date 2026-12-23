module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorLineFaithfulness
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorLines
public import HodgeLean.Foundations.LefschetzOneOne.GagaGlobalSectionMorphisms

@[expose] public section

/-! # Actual Hom-line sections extracted from algebraic line arrows -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne
variable {X : Scheme}

/-- The actual tensor line with the target factor and reciprocal source factor. -/
def algebraicHomLine (M N : Line X) : Line X := N.tensor M.dual

/-- A specified actual line arrow gives a structure-module morphism into its actual Hom line. -/
def algebraicHomSectionMorph (M N : Line X) (f : M.module ⟶ N.module) :
    unit X ⟶ (algebraicHomLine M N).module :=
  M.contraction.inv ≫ tensorMap f (𝟙 M.dual.module)

/-- The specified contraction and actual tensor morphism retain every original line arrow. -/
theorem algebraicHomSectionMorph_injective (M N : Line X) :
    Function.Injective (algebraicHomSectionMorph M N) := by
  intro f g h
  apply tensorMap_right_line_injective M N M.dual f g
  exact (cancel_epi M.contraction.inv).mp h

/-- The retained algebraic Hom-line morphism gives its actual global section by its unit image. -/
def algebraicHomGlobalSection (M N : Line X) (f : M.module ⟶ N.module) :
    Γ((algebraicHomLine M N).module, ⊤) :=
  globalSectionMorphEquiv X.ringCatSheaf (algebraicHomLine M N).module
    (algebraicHomSectionMorph M N f)

/-- The actual global Hom-line section uniquely determines its original algebraic arrow. -/
theorem algebraicHomGlobalSection_injective (M N : Line X) :
    Function.Injective (algebraicHomGlobalSection M N) :=
  (globalSectionMorphEquiv X.ringCatSheaf (algebraicHomLine M N).module).injective.comp
    (algebraicHomSectionMorph_injective M N)

#print axioms algebraicHomGlobalSection
#print axioms algebraicHomGlobalSection_injective

#print axioms algebraicHomLine
#print axioms algebraicHomSectionMorph
#print axioms algebraicHomSectionMorph_injective
end HodgeLean.Foundations.LefschetzOneOne
