module

public import HodgeLean.Foundations.Motives.CorrespondenceProperGenericEtaleOpen
public import HodgeLean.Foundations.Motives.CorrespondenceDimensions
public import HodgeLean.Foundations.Motives.CorrespondenceEtaleNeighbourhoodTopTransport
public import HodgeLean.Foundations.Program.SchoenTowerComplexPointsExist

@[expose] public section

/-! # Original top-cycle transport for proper dominant equal-dimensional maps
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A proper dominant map between equal-dimensional smooth projective schemes
carries the original canonical top cycle with its actual generic degree.
Source: Fulton, Intersection Theory, §§1.4 and 19.1; Hatcher, Proposition 2.30. -/
theorem canonicalTopCycle_pushforward_proper_dominant
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) (hX : dim X.left = n) (hY : dim Y.left = n)
    (f : X ⟶ Y) [IsProper f.left]
    (hgen : f.left (genericPoint X.left) = genericPoint Y.left) :
    homologyMap ℚ (2 * n) (TopCat.ofHom (Point.continuousMap f))
      (canonicalTopCycle X n hX) =
      (a1p_degree f.left (genericPoint X.left) : ℚ) • canonicalTopCycle Y n hY := by
  letI : SmoothOfRelativeDimension n X.hom := by rw [← hX]; infer_instance
  letI : SmoothOfRelativeDimension n Y.hom := by rw [← hY]; infer_instance
  have hdim : Order.height (genericPoint Y.left) = Order.height (genericPoint X.left) := by
    have hx := height_add_coheight_eq_dimension X (genericPoint X.left)
    have hy := height_add_coheight_eq_dimension Y (genericPoint Y.left)
    rw [coheight_genericPoint, add_zero, hX] at hx
    rw [coheight_genericPoint, add_zero, hY] at hy
    exact hy.trans hx.symm
  obtain ⟨W, hWne, hW, hfin, hEt⟩ := proper_generic_finite_etale_affine_open f hgen hdim
  let U := openScheme X (f.left ⁻¹ᵁ W)
  let V := openScheme Y W
  let g := s2e_c11_restricted_over_morphism X Y f W
  let u := openInclusion X (f.left ⁻¹ᵁ W)
  let v := openInclusion Y W
  letI : Nonempty V.left := hWne.to_subtype
  have hyW : genericPoint Y.left ∈ W :=
    ((genericPoint_spec Y.left).mem_open_set_iff W.isOpen).mpr (by simpa only [Set.univ_inter] using hWne)
  letI : Nonempty U.left := ⟨⟨genericPoint X.left, by
    change f.left (genericPoint X.left) ∈ W
    rwa [hgen]⟩⟩
  letI : IsIntegral U.left := isIntegral_of_isOpenImmersion (f.left ⁻¹ᵁ W).ι
  letI : IsIntegral V.left := isIntegral_of_isOpenImmersion W.ι
  letI : IsFinite g.left := hfin
  letI : Etale g.left := hEt
  letI : IsAffine V.left := hW
  letI : IsAffine U.left := isAffine_of_isAffineHom g.left
  letI : SmoothOfRelativeDimension n U.hom := by
    change SmoothOfRelativeDimension n ((f.left ⁻¹ᵁ W).ι ≫ X.hom)
    simpa only [Nat.zero_add] using smoothOfRelativeDimension_comp 0 n (f.left ⁻¹ᵁ W).ι X.hom
  letI : SmoothOfRelativeDimension n V.hom := by
    change SmoothOfRelativeDimension n (W.ι ≫ Y.hom)
    simpa only [Nat.zero_add] using smoothOfRelativeDimension_comp 0 n W.ι Y.hom
  letI : LocallyOfFiniteType U.hom := by
    change LocallyOfFiniteType ((f.left ⁻¹ᵁ W).ι ≫ X.hom)
    infer_instance
  letI : LocallyOfFiniteType V.hom := by
    change LocallyOfFiniteType (W.ι ≫ Y.hom)
    infer_instance
  letI : IsSeparated U.hom := by
    change IsSeparated ((f.left ⁻¹ᵁ W).ι ≫ X.hom)
    infer_instance
  letI : IsSeparated V.hom := by
    change IsSeparated (W.ι ≫ Y.hom)
    infer_instance
  letI : Smooth U.hom := by
    change Smooth ((f.left ⁻¹ᵁ W).ι ≫ X.hom)
    infer_instance
  letI : Smooth V.hom := by
    change Smooth (W.ι ≫ Y.hom)
    infer_instance
  letI : T2Space (ComplexPoint U) := HodgeLean.Foundations.Analytic.f4_t2Space U
  obtain ⟨y⟩ := s2t_nonempty_complexPoints V
  have hu : Function.Injective (Point.map u) := (isOpenEmbedding_map_open X _).injective
  have hv : Function.Injective (Point.map v) := (isOpenEmbedding_map_open Y W).injective
  have hc : u ≫ f = g ≫ v := (s2e_c11_restricted_over_morphism_inclusion X Y f W).symm
  have hfull : ∀ x : ComplexPoint X, Point.map f x = Point.map v y →
      ∃ z : ComplexPoint U, Point.map u z = x ∧ Point.map g z = y := by
    intro x hx
    have hxW : x.underlying ∈ f.left ⁻¹ᵁ W := by
      change (Point.map f x).underlying ∈ W
      rw [hx]
      exact (openEquiv Y W y).property
    let z := (openEquiv X (f.left ⁻¹ᵁ W)).symm ⟨x, hxW⟩
    have huz : Point.map u z = x :=
      congrArg Subtype.val ((openEquiv X (f.left ⁻¹ᵁ W)).apply_symm_apply ⟨x, hxW⟩)
    refine ⟨z, huz, hv ?_⟩
    have hcz : Point.map f (Point.map u z) = Point.map v (Point.map g z) := by
      rw [← Point.map_comp_apply, hc, Point.map_comp_apply]
    exact hcz.symm.trans ((congrArg (Point.map f) huz).trans hx)
  letI : Etale u.left := by
    change Etale (f.left ⁻¹ᵁ W).ι
    infer_instance
  letI : Etale v.left := by
    change Etale W.ι
    infer_instance
  letI : Nonempty (f.left ⁻¹ᵁ W) := inferInstanceAs (Nonempty U.left)
  have ht := canonicalTopCycle_pushforward_of_etale_neighbourhood X Y U V n hX hY f g u v hu hv hc y hfull
  have hdegree : a1p_degree g.left (genericPoint U.left) =
      a1p_degree f.left (genericPoint X.left) := generic_degree_morphismRestrict f.left W
  rw [hdegree] at ht
  exact ht

end HodgeLean.Foundations.Motives
