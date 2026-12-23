module

public import Mathlib.AlgebraicGeometry.Cover.Directed

@[expose] public section

/-! # A locally directed refinement of an arbitrary scheme open cover
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace HodgeLean.Foundations.Curves.Picard.Families
namespace OpenCoverRefinement
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme} (U : X.OpenCover)

/-- All open pieces of the original cover form a refinement.
Source: Mathlib, Scheme.Cover.mkOfCovers. -/
def refinement : X.OpenCover :=
  Scheme.Cover.mkOfCovers (Σ i : U.I₀, (U.X i).Opens) (fun k => k.2)
    (fun k => k.2.ι ≫ U.f k.1) (by
      intro x
      obtain ⟨i, y, rfl⟩ := U.exists_eq x
      exact ⟨⟨i, ⊤⟩, ⟨y, trivial⟩, rfl⟩)

/-- The refinement is ordered by inclusion of its images in the original scheme.
Source: Mathlib, Preorder.lift. -/
instance refinementPreorder : Preorder (refinement U).I₀ :=
  Preorder.lift (fun k => ((refinement U).f k).opensRange)

/-- The images of the refinement form a topological basis.
Source: Mathlib, TopologicalSpace.Opens.isBasis_iff_nbhd. -/
theorem refinement_isBasis :
    Opens.IsBasis (Set.range (fun k => ((refinement U).f k).opensRange)) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro W x hx
  obtain ⟨i, y, hy⟩ := U.exists_eq x
  let V : (U.X i).Opens := (U.f i) ⁻¹ᵁ W
  let k : (refinement U).I₀ := ⟨i, V⟩
  refine ⟨((refinement U).f k).opensRange, ⟨k, rfl⟩, ?_, ?_⟩
  · refine ⟨⟨y, ?_⟩, ?_⟩
    · change U.f i y ∈ W
      rwa [hy]
    · exact hy
  · rintro z ⟨v, rfl⟩
    exact v.property

/-- The refinement carries the directed transition maps required for relative gluing.
Source: Mathlib, Scheme.Cover.LocallyDirected.ofIsBasisOpensRange. -/
instance refinementLocallyDirected : (refinement U).LocallyDirected :=
  Scheme.Cover.LocallyDirected.ofIsBasisOpensRange (by intros; rfl) (refinement_isBasis U)

end OpenCoverRefinement
end HodgeLean.Foundations.Curves.Picard.Families
