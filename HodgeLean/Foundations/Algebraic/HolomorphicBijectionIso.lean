module

public import HodgeLean.Adapters.GagaMaps
public import HodgeLean.Foundations.AbelianQuotient.IntegralInverse

@[expose] public section

/-!
# H-mod HM-B2: an isomorphism from a biholomorphism of complex points

For integral smooth projective complex schemes `X` and `Y`, a bijection of complex points which
is holomorphic with holomorphic inverse is induced by a unique isomorphism `X ≅ Y` over `ℂ`.
Existence algebraizes both directions with `gagam_algebraize`; the two composites agree with the
identity on complex points, hence are identities by `abq_over_hom_ext_of_point_map` (morphisms
out of a reduced finite-type complex scheme are determined by their complex points).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeLean.Foundations

/-- A bijection of complex points between integral smooth projective complex schemes which is
holomorphic with holomorphic inverse is induced by an isomorphism of schemes over `ℂ`.
Source: Serre, GAGA, Ann. Inst. Fourier 6 (1956), Prop. 13 (Chow) and its corollaries (section number unverified).
Serre, *Géométrie algébrique et géométrie analytique*: an analytic isomorphism of projective
varieties is algebraic; applied in both directions through `gagam_algebraize`. -/
theorem iso_of_holomorphic_bijection (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (F : ComplexPoint X ≃ ComplexPoint Y)
    (hF : ContMDiff (modelWithCornersSelf ℂ (Fin (dim X.left) → ℂ))
      (modelWithCornersSelf ℂ (Fin (dim Y.left) → ℂ)) ω F)
    (hFsymm : ContMDiff (modelWithCornersSelf ℂ (Fin (dim Y.left) → ℂ))
      (modelWithCornersSelf ℂ (Fin (dim X.left) → ℂ)) ω F.symm) :
    ∃ e : X ≅ Y, Point.map e.hom = F ∧ Point.map e.inv = F.symm := by
  obtain ⟨f, hf⟩ := HodgeLean.Adapters.gagam_algebraize X Y F hF
  obtain ⟨g, hg⟩ := HodgeLean.Adapters.gagam_algebraize Y X F.symm hFsymm
  have hfg : f ≫ g = 𝟙 X := by
    apply HodgeLean.Foundations.AbelianQuotient.abq_over_hom_ext_of_point_map
    funext z
    rw [Point.map_comp_apply, hf, hg, Point.map_id]
    exact F.symm_apply_apply z
  have hgf : g ≫ f = 𝟙 Y := by
    apply HodgeLean.Foundations.AbelianQuotient.abq_over_hom_ext_of_point_map
    funext z
    rw [Point.map_comp_apply, hf, hg, Point.map_id]
    exact F.apply_symm_apply z
  exact ⟨⟨f, g, hfg, hgf⟩, hf, hg⟩

/-- The isomorphism of `iso_of_holomorphic_bijection` is unique: two isomorphisms `e e' : X ≅ Y`
inducing the same map of complex points are equal. Source: Hartshorne, *Algebraic Geometry*, GTM 52
(1977), Ch. II, Exercise 4.2 (citation not checked against the text). The argument of that exercise
(reduced source, separated target), with closed points dense by the Nullstellensatz (Jacobson). -/
theorem iso_of_holomorphic_bijection_unique (X Y : Over (Spec ↧ℂ))
    [IsReduced X.left] [LocallyOfFiniteType X.hom] [IsProjective Y.hom]
    (e e' : X ≅ Y) (h : Point.map e.hom = Point.map e'.hom) : e = e' :=
  Iso.ext (HodgeLean.Foundations.AbelianQuotient.abq_over_hom_ext_of_point_map h)

end HodgeLean.Foundations
