module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.TentRoundSmoothingProofs

/-! Smooth a tent round through a fibre-preserving cylinder homeomorphism relative to the marked images.
-/

public section

noncomputable section

open HodgeLean.Foundations.Program
open scoped Manifold ContDiff

open Filter Topology

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

namespace HodgeLean.Foundations.Library.Families

/-- Smooth a tent round through a fibre-preserving cylinder homeomorphism relative to the marked images.
Source: G34 v1.5, §3.2, Lemma 3.5 (flatness application). -/
theorem tentRound_smooth_isotopy_rel_marks {n : ℕ} (c v : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hv : ∀ j, ‖v j‖ < R) (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j)) :
    ∃ E : OnePoint ℂ ≃ₜ OnePoint ℂ, ∃ H : unitInterval × OnePoint ℂ ≃ₜ unitInterval × OnePoint ℂ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ E ∧
      (∀ t z, (H (t, z)).1 = t) ∧
      (∀ z, (H (0, z)).2 = OnePoint.map (b65x_round c v R) z) ∧
      (∀ z, (H (1, z)).2 = E z) ∧
      (∀ t j, (H (t, (c j : OnePoint ℂ))).2 = ((c j + v j : ℂ) : OnePoint ℂ)) ∧
      (∃ U ∈ 𝓝 (OnePoint.infty : OnePoint ℂ), ∀ t z, z ∈ U → (H (t, z)).2 = z) ∧
      (∀ j, ∀ᶠ z : ℂ in 𝓝 (c j), E (z : OnePoint ℂ) = ((z + v j : ℂ) : OnePoint ℂ)) ∧
      ∀ (z : OnePoint ℂ) (a d : ℂ), SignType.sign (b3_orient ℂ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E z a)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E z d)) = SignType.sign (b3_orient ℂ a d) :=
  tentRound_smooth_isotopy_rel_marks_aux c v hR hv hsep

#print axioms tentRound_smooth_isotopy_rel_marks
