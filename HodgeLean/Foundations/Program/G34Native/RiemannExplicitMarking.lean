module

public import HodgeLean.Foundations.Program.G34Native.RiemannExplicitMarkingProofs

/-! # Explicit peripheral marking in a prescribed coordinate

The first implication transports a presentation across equal label lists. The second
starts from a prescribed holomorphic coordinate and an increasing real-projection
order and exports its slit lassos on both punctured spheres. The affine word comparison
and the comparison with the selected cover are deferred. -/

@[expose] public section

noncomputable section
open Manifold Topology
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program

/-- The equal-list reorder uses the input generators themselves.
Source: `RiemannRochTop_presentation_reorder`, the zero-swap case. -/
theorem RiemannRochTop_presentation_reorder_of_eq {α Γ : Type} [Group Γ]
    {l₁ l₂ : List α} (heq : l₁ = l₂) (γ : α → Γ)
    (hp : (l₁.map γ).prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : α → H), (l₁.map v).prod = 1 →
      ∃! φ : Γ →* H, ∀ a, φ (γ a) = v a) :
    (l₂.map γ).prod = 1 ∧ (∀ a, IsConj (γ a) (γ a)) ∧
    ∀ (H : Type) [Group H] (v : α → H), (l₂.map v).prod = 1 →
      ∃! φ : Γ →* H, ∀ a, φ (γ a) = v a :=
  RiemannRochTop_presentation_reorder_of_eq_aux heq γ hp hu

example {α Γ : Type} [Group Γ]
    {l₁ l₂ : List α} (heq : l₁ = l₂) (γ : α → Γ)
    (hp : (l₁.map γ).prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : α → H), (l₁.map v).prod = 1 →
      ∃! φ : Γ →* H, ∀ a, φ (γ a) = v a) :
    (l₂.map γ).prod = 1 ∧ (∀ a, IsConj (γ a) (γ a)) ∧
    ∀ (H : Type) [Group H] (v : α → H), (l₂.map v).prod = 1 →
      ∃! φ : Γ →* H, ∀ a, φ (γ a) = v a :=
  RiemannRochTop_presentation_reorder_of_eq heq γ hp hu

end HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- In an ordered sphere coordinate, retain the upper-slit stems, positive finite circles
and the clockwise outer circle. Pull each based loop back to the original sphere.
Source: `RiemannRochTop_positive_basis_outer_relation`,
`peripheral_affine_circle`, `peripheral_infinity_circle` and `peripheral_lasso_pullback`;
Hatcher, Algebraic Topology, §1.3. -/
theorem peripheral_presentation_in_ordered_coordinate {n : ℕ} (b : Fin (n + 2) → OnePoint ℂ)
    (e : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (he : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e)
    (a : Fin (n + 1) → ℂ) (ha : StrictMono (fun i ↦ (a i).re))
    (hb : e ∘ b = Fin.cases OnePoint.infty (fun i ↦ (a i : OnePoint ℂ)))
    (o : ↥(Set.range b)ᶜ)
    (eB : ↥(Set.range b)ᶜ ≃ₜ ↥(Set.range (e ∘ b))ᶜ)
    (heB : ∀ z, (eB z : OnePoint ℂ) = e z)
    (ho : (eB o : OnePoint ℂ) ∈ upperSlitComplement (Set.range a)) :
    ∃ (γ : Fin (n + 2) → FundamentalGroup ↥(Set.range b)ᶜ o)
      (L : ∀ i, PeripheralLasso (Set.range b) o (b i))
      (W : ∀ i, PeripheralLasso (Set.range (e ∘ b)) (eB o) (e (b i))),
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin (n + 2) → H), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup ↥(Set.range b)ᶜ o →* H, ∀ i, φ (γ i) = v i) ∧
      (∀ i, FundamentalGroup.fromPath ⟦(L i).loop⟧ = γ i ∧
        (L i).loop.map eB.continuous = (W i).loop ∧
        ∀ t, ((W i).stem t : OnePoint ℂ) ∈ upperSlitComplement (Set.range a)) ∧
      (∀ i : Fin (n + 1), ∃ u : ℂ, u ≠ 0 ∧
        (∀ j, j ≠ i → ‖u‖ < |(a j).re - (a i).re|) ∧
        ∀ t, ((W i.succ).circle t : OnePoint ℂ) =
          ((a i + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * u :
            ℂ) : OnePoint ℂ)) ∧
      ∃ R : ℝ, 0 < R ∧ (∀ j, ‖a j‖ < R) ∧
        ∀ t, ((W 0).circle t : OnePoint ℂ) =
          ((Complex.exp (((-((t : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) * (R : ℂ) :
            ℂ) : OnePoint ℂ) :=
  peripheral_presentation_in_ordered_coordinate_aux b e he a ha hb o eB heB ho

example {n : ℕ} (b : Fin (n + 2) → OnePoint ℂ)
    (e : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (he : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e)
    (a : Fin (n + 1) → ℂ) (ha : StrictMono (fun i ↦ (a i).re))
    (hb : e ∘ b = Fin.cases OnePoint.infty (fun i ↦ (a i : OnePoint ℂ)))
    (o : ↥(Set.range b)ᶜ)
    (eB : ↥(Set.range b)ᶜ ≃ₜ ↥(Set.range (e ∘ b))ᶜ)
    (heB : ∀ z, (eB z : OnePoint ℂ) = e z)
    (ho : (eB o : OnePoint ℂ) ∈ upperSlitComplement (Set.range a)) :
    ∃ (γ : Fin (n + 2) → FundamentalGroup ↥(Set.range b)ᶜ o)
      (L : ∀ i, PeripheralLasso (Set.range b) o (b i))
      (W : ∀ i, PeripheralLasso (Set.range (e ∘ b)) (eB o) (e (b i))),
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin (n + 2) → H), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup ↥(Set.range b)ᶜ o →* H, ∀ i, φ (γ i) = v i) ∧
      (∀ i, FundamentalGroup.fromPath ⟦(L i).loop⟧ = γ i ∧
        (L i).loop.map eB.continuous = (W i).loop ∧
        ∀ t, ((W i).stem t : OnePoint ℂ) ∈ upperSlitComplement (Set.range a)) ∧
      (∀ i : Fin (n + 1), ∃ u : ℂ, u ≠ 0 ∧
        (∀ j, j ≠ i → ‖u‖ < |(a j).re - (a i).re|) ∧
        ∀ t, ((W i.succ).circle t : OnePoint ℂ) =
          ((a i + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * u :
            ℂ) : OnePoint ℂ)) ∧
      ∃ R : ℝ, 0 < R ∧ (∀ j, ‖a j‖ < R) ∧
        ∀ t, ((W 0).circle t : OnePoint ℂ) =
          ((Complex.exp (((-((t : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) * (R : ℂ) :
            ℂ) : OnePoint ℂ) :=
  peripheral_presentation_in_ordered_coordinate b e he a ha hb o eB heB ho

end HodgeLean.Foundations.Program.G34Native
