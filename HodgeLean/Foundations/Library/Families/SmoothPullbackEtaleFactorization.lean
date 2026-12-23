module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackEtaleChartsDefs

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

/-- At a point over the rank window there are affine relative étale coordinates of rank `r`.
Source: Stacks Project (2026), Lemma 29.37.21, Tag 054L (checked against source). -/
theorem exists_etaleCoordinateChart {X M : Over (Spec ↧ℂ)} (p : X ⟶ M)
    (W : M.left.Opens) (r : ℕ) (hr : SmoothOfRelativeDimension r (pullback.snd p.left W.ι))
    (x : X.left) (hx : p.left x ∈ W) :
    ∃ (V : X.left.Opens) (_ : x ∈ V) (coord : Fin r → Γ(X.left, V)),
      IsEtaleCoordinateChart p W V coord := by
  let x' : (p.left ⁻¹ᵁ W).toScheme := ⟨x, hx⟩
  have heq : p.left ∣_ W = (pullbackRestrictIsoRestrict p.left W).inv ≫ pullback.snd p.left W.ι := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict, Iso.inv_hom_id_assoc]
  have hres : SmoothOfRelativeDimension r (p.left ∣_ W) := by
    rw [heq]
    let : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension r) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange (n := r)).respectsIso
    exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension r) _ _).2 hr
  obtain ⟨A, hA, D, hD, hxD, hDA, hstd⟩ := hres.exists_isStandardSmoothOfRelativeDimension x'
  let U : M.left.affineOpens := ⟨W.ι ''ᵁ A, hA.image_of_isOpenImmersion W.ι⟩
  let V : X.left.Opens := (p.left ⁻¹ᵁ W).ι ''ᵁ D
  have hVU : V ≤ p.left ⁻¹ᵁ U.1 :=
    (Set.image_mono hDA).trans (image_morphismRestrict_preimage p.left W A).le
  have hstd' : (p.left.appLE U.1 V hVU).hom.IsStandardSmoothOfRelativeDimension r := by
    rw [← morphismRestrict_appLE p.left W A D hDA]
    exact hstd
  obtain ⟨a, haC, ha⟩ := hstd'.exists_etale_mvPolynomial
  exact ⟨V, ⟨x', hxD, rfl⟩, fun i ↦ a (MvPolynomial.X i),
    hD.image_of_isOpenImmersion _, U, W.ι_image_le A, hVU, a, ha, haC, fun _ ↦ rfl⟩

#print axioms exists_etaleCoordinateChart

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
