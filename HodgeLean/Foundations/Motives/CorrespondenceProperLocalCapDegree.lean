module

public import HodgeLean.Foundations.Motives.CorrespondenceFourthSplitChecks
public import HodgeLean.Foundations.Motives.CorrespondenceProperLocalCapDegreeProofs
public import HodgeLean.Foundations.Motives.CorrespondencePrimePushGeometry
public import HodgeLean.Foundations.Motives.CorrespondencePrimeClassNormalization
public import HodgeLean.Foundations.Motives.CorrespondencePrimeDeRhamComparison

@[expose] public section


/-! # Proper degree on supported normal-chart caps
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Supported chart-cap detection globalizes the local sheet-degree computation
before forgetting support. Singular image boundaries are retained by detection.
Source: Fulton, Intersection Theory, §19.1; Voisin I, §11.1. -/
theorem proper_prime_gysin_degree (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hp : p ≤ nX) (hq : q ≤ nY) (hd : p + nY = q + nX)
    (f : X ⟶ Y) [IsProper f.left] (z : X.left) (hz : Order.coheight z = p)
    (hdeg : a1p_degree f.left z ≠ 0) :
    gysin f nX nY p q hq hd (cycleComponentSheafClass X z hz) =
      (a1p_degree f.left z : ℚ) • cycleComponentSheafClass Y (f.left z)
        (prime_push_nonzero_degree_coheight X Y nX nY p q hX hY hp hq hd f z hz hdeg) := by
  have hy := prime_push_nonzero_degree_coheight X Y nX nY p q hX hY hp hq hd f z hz hdeg
  obtain ⟨β, hβ, _⟩ := exists_normalized_actual_prime Y q (f.left z) hy
  obtain ⟨α, hα, hcaps⟩ := proper_prime_local_cap_degree_aux
    X Y nX nY p q hX hY hp hq hd f z hz hdeg β hβ
  have heq : α = (a1p_degree f.left z : ℚ) • β := by
    apply prime_supported_class_eq_of_chart_caps Y q (nY - q) (by omega)
      (f.left z) hy
    intro x hx hxS
    obtain ⟨e, he, hS, hhol, hcap⟩ := hcaps x hx hxS
    refine ⟨e, he, hS, hhol, ?_⟩
    dsimp only at hcap ⊢
    rw [map_smul]
    exact hcap
  have habs := congrArg (relativeCohomologyToAbsolute ℚ _ (2 * q)) heq
  rw [hα, map_smul] at habs
  have hbabs : relativeCohomologyToAbsolute ℚ _ (2 * q) β =
      cupComparison Y (2 * q) (cycleComponentSheafClass Y (f.left z) hy) := by
    let (U : Opens (ComplexPoint Y)) : ParacompactSpace U := openParacompactSpace Y U
    apply (spec_singularToFieldCohomology_bijective ℚ Y (2 * q)).injective
    rw [singularToFieldCohomology_cupComparison]
    exact normalized_prime_absolute_field_comparison Y q (f.left z) hy β hβ
  rw [hbabs] at habs
  exact (cupComparison Y (2 * q)).injective
    (habs.trans ((cupComparison Y (2 * q)).map_smul
      (a1p_degree f.left z : ℚ) (cycleComponentSheafClass Y (f.left z) hy)).symm)

example := FourthSplitChecks.proper_prime_gysin_degree_scale_mutation

end HodgeLean.Foundations.Motives
