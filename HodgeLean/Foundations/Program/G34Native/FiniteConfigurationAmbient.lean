module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.FiniteConfigurationAmbientProofs

/-! Implication from a parameterized collision-free affine homotopy to a
normalized ambient chart. The normalization fixes the reference track. -/

@[expose] public section

noncomputable section
open Set Topology
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
/-- A continuous homotopy of finite affine configurations from one fixed configuration
gives an ambient family over the parameter space, fixed on the constant reference track.
Source: Fadell–Neuwirth, Configuration Spaces, Math. Scand. 10 (1962), Theorem 1;
the local displacement construction in `b65x_isotopy_sphere`. -/
theorem finite_configuration_ambient_of_homotopy
    {B : Type*} [MetricSpace B] {r : ℕ} (b₀ : B)
    (P : C(B × unitInterval, Fin r → ℂ))
    (hstart : ∀ b j, P (b, 0) j = P (b₀, 0) j)
    (hfixed : ∀ u j, P (b₀, u) j = P (b₀, 0) j)
    (hinj : ∀ b u, Function.Injective (P (b, u))) :
    ∃ (E : (B × OnePoint ℂ) ≃ₜ (B × OnePoint ℂ)),
      (∀ b z, (E (b, z)).1 = b) ∧
      (∀ z, E (b₀, z) = (b₀, z)) ∧
      ∀ b j, E (b, (P (b₀, 0) j : OnePoint ℂ)) =
        (b, (P (b, 1) j : OnePoint ℂ)) :=
  finite_configuration_ambient_of_homotopy_aux b₀ P hstart hfixed hinj

example :
    ∃ E : (unitInterval × OnePoint ℂ) ≃ₜ (unitInterval × OnePoint ℂ),
      (∀ b z, (E (b, z)).1 = b) ∧
      (∀ z, E (0, z) = (0, z)) ∧
      E (1, ((0 : ℂ) : OnePoint ℂ)) = (1, ((1 : ℂ) : OnePoint ℂ)) := by
  let P : C(unitInterval × unitInterval, Fin 1 → ℂ) :=
    ⟨fun p _ ↦ ((p.1 : ℝ) * (p.2 : ℝ) : ℝ), continuous_pi fun _ ↦
      Complex.continuous_ofReal.comp
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))⟩
  obtain ⟨E, hfibre, href, hmove⟩ :=
    finite_configuration_ambient_of_homotopy 0 P (by intro b j; simp [P])
      (by intro u j; simp [P]) (fun _ _ _ _ _ ↦ Subsingleton.elim _ _)
  refine ⟨E, hfibre, href, ?_⟩
  simpa [P] using hmove 1 (0 : Fin 1)

end HodgeLean.Foundations.Program.G34Native
