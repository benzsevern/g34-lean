module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCircleConstructors
public import HodgeLean.Foundations.Program.G34Native.PeripheralLassoConjugation

@[expose] public section

/-! # Sphere presentations retaining their geometric peripheral representatives -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- Retain the positive affine circles and the reversed outer circle used in the
punctured-sphere construction, together with the full presentation.
Source: `RiemannRochTop_sphere_positive_basis_outer`; Hatcher §1.3;
Fried, Israel J. Math. 179 (2010), §§1.1–1.2. -/
theorem peripheral_sphere_ordered (B : Set (OnePoint ℂ)) (hB : B.Finite)
    (hi : OnePoint.infty ∈ B) (hne : ∃ a : ℂ, (a : OnePoint ℂ) ∈ B)
    (o : ↥Bᶜ) :
    ∃ n : ℕ, ∃ j : Fin (n + 1) ≃ {a : ℂ // (a : OnePoint ℂ) ∈ B},
    let β : Fin (n + 2) → OnePoint ℂ :=
      Fin.cases OnePoint.infty (fun i ↦ ((j i : ℂ) : OnePoint ℂ))
    ∃ γ : Fin (n + 2) → FundamentalGroup ↥Bᶜ o,
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin (n + 2) → H), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup ↥Bᶜ o →* H, ∀ i, φ (γ i) = v i) ∧
      ∀ i, ∃ L : PeripheralLasso B o (β i), FundamentalGroup.fromPath ⟦L.loop⟧ = γ i := by
  obtain ⟨g, hgeom, hout, hu⟩ := RiemannRochTop_sphere_positive_basis_outer B hB hi hne o
  obtain ⟨n, j, R, hR, w, hw0, hw, havoid, y, k, d, hd, hclass⟩ := hout
  have hu' : ∀ (H : Type) [Group H] (v : Fin (n + 1) → H),
      ∃! φ : FundamentalGroup ↥Bᶜ o →* H, ∀ i, φ (g (j i)) = v i := by
    intro H _ v
    obtain ⟨φ, hφ, huniq⟩ := hu H (fun a ↦ v (j.symm a))
    refine ⟨φ, fun i ↦ by simpa using hφ (j i), ?_⟩
    intro ψ hψ
    apply huniq
    intro a
    simpa using hψ (j.symm a)
  obtain ⟨hp, hu''⟩ := RiemannRochTop_adjoin_inverse_product (fun i ↦ g (j i)) hu'
  refine ⟨n, j, _, hp, hu'', ?_⟩
  intro i
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero]
    obtain ⟨L, hL⟩ := peripheral_infinity_circle B 0 R
      (by simpa only [zero_add] using havoid) w hw hw0 k d
      (fun t ↦ by rw [zero_add]; exact hd t)
    refine ⟨L, ?_⟩
    rw [hL]
    exact (congrArg FundamentalGroup.fromPath
      (Quotient.sound (Path.Homotopic.trans_assoc k d.symm k.symm))).symm.trans hclass
  | succ i =>
    simp only [Fin.cases_succ]
    obtain ⟨ρ, v, hv0, hv, hav, z, a, e, he, heclass⟩ := hgeom (j i)
    obtain ⟨L, hL⟩ := peripheral_affine_circle B (j i) ρ hav v hv hv0 a e he
    refine ⟨L, ?_⟩
    rw [hL]
    exact (congrArg FundamentalGroup.fromPath
      (Quotient.sound (Path.Homotopic.trans_assoc a e a.symm))).symm.trans heclass

#print axioms peripheral_sphere_ordered
end HodgeLean.Foundations.Program.G34Native
