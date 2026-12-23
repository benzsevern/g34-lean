module

public import HodgeLean.Foundations.LefschetzOneOne.GagaTensorGlobalArrow
public import HodgeLean.Foundations.LefschetzOneOne.GagaAlgebraicHomSections

@[expose] public section

/-! # Global reconstruction from actual algebraic Hom-line sections -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne
variable {X : Scheme}

/-- Every actual Hom-line section morphism reconstructs an arrow without a global source frame. -/
theorem algebraicHomSectionMorph_surjective (M N : Line X) :
    Function.Surjective (algebraicHomSectionMorph M N) := by
  intro s
  obtain ⟨f, hf⟩ := (tensorMap_right_line_bijective M N M.dual).surjective
    (M.contraction.hom ≫ s)
  refine ⟨f, ?_⟩
  change tensorMap f (𝟙 M.dual.module) = M.contraction.hom ≫ s at hf
  change M.contraction.inv ≫ tensorMap f (𝟙 M.dual.module) = s
  rw [hf, Iso.inv_hom_id_assoc]

/-- Every actual global Hom-line section reconstructs an actual algebraic arrow. -/
theorem algebraicHomGlobalSection_surjective (M N : Line X) :
    Function.Surjective (algebraicHomGlobalSection M N) := by
  intro t
  obtain ⟨f, hf⟩ := algebraicHomSectionMorph_surjective M N
    (globalSectionMorph X.ringCatSheaf (algebraicHomLine M N).module t)
  refine ⟨f, ?_⟩
  unfold algebraicHomGlobalSection
  rw [hf]
  exact globalSectionMorph_top_one X.ringCatSheaf (algebraicHomLine M N).module t

/-- Actual algebraic line arrows and actual sections of their tensor-dual Hom line are equivalent. -/
def algebraicHomGlobalSectionEquiv (M N : Line X) :
    (M.module ⟶ N.module) ≃ Γ((algebraicHomLine M N).module, ⊤) :=
  Equiv.ofBijective (algebraicHomGlobalSection M N)
    ⟨algebraicHomGlobalSection_injective M N, algebraicHomGlobalSection_surjective M N⟩

#print axioms algebraicHomSectionMorph_surjective
#print axioms algebraicHomGlobalSection_surjective
#print axioms algebraicHomGlobalSectionEquiv
end HodgeLean.Foundations.LefschetzOneOne
