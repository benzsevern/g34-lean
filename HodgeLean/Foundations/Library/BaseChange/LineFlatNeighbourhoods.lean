module

public import HodgeLean.Foundations.Library.BaseChange.FlatFramedSections

@[expose] public section

/-! # Actual affine flat-section neighbourhoods for a line on a flat family -/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace HodgeLean.Foundations.Curves.Picard.LineBundles

variable {R : Type} [CommRing R] {X : Scheme}
  (f : X ⟶ Spec (.of R)) [Flat f]

/-- A line on a flat family has an affine neighbourhood of each point
whose original section module is flat over the base. -/
theorem Line.exists_flat_affine_section_neighbourhood (L : Line X) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ IsAffineOpen V ∧
      Module.Flat R (Scheme.Modules.sectionModuleOverBase f L.module V) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := L.trivial x
  obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  exact ⟨V, hxV, hV, flat_sections_of_geometric_frame f e V hV hVU⟩

end HodgeLean.Foundations.Curves.Picard.LineBundles
