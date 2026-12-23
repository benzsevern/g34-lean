module

public import HodgeLean.Foundations.Program.G34Native.PeripheralSpherePresentation

@[expose] public section

/-! # Universal properties for prescribed geometric cut representatives -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Any family of left-to-right cut loops has the free universal property. The widths
and paths may differ from those chosen by the existing punctured-plane export.
Source: `RiemannRochTop_cut_loops_universal_property` and
`RiemannRochTop_cut_loops_homotopic`. -/
theorem peripheral_cut_family_universal
    (A : Set ℂ) (hA : A.Finite) (hi : Set.InjOn Complex.re A)
    (w : A → ℝ) (hw : ∀ a, 0 < w a)
    (hiso : ∀ (a : A) (b : ℂ), b ∈ A → |b.re - (a : ℂ).re| < w a → b = a)
    (o : {z : ℂ // z ∉ A})
    (ho : ∀ b ∈ A, (o : ℂ).re = b.re → (o : ℂ).im < b.im)
    (γ : A → FundamentalGroup {z : ℂ // z ∉ A} o)
    (hγ : ∀ a : A, ∃ (p q : {z : ℂ // z ∉ A})
      (α : Path o p) (d : Path p q) (β : Path q o),
      (∀ t b, b ∈ A → (α t : ℂ).re = b.re → (α t : ℂ).im < b.im) ∧
      (∀ t, |(d t : ℂ).re - (a : ℂ).re| < w a ∧ (a : ℂ).im < (d t : ℂ).im) ∧
      (∀ t b, b ∈ A → (β t : ℂ).re = b.re → (β t : ℂ).im < b.im) ∧
      (p : ℂ).re < (a : ℂ).re ∧ (a : ℂ).re < (q : ℂ).re ∧
      FundamentalGroup.fromPath ⟦(α.trans d).trans β⟧ = γ a) :
    ∀ (H : Type) [Group H] (v : A → H),
      ∃! φ : FundamentalGroup {z : ℂ // z ∉ A} o →* H, ∀ a, φ (γ a) = v a := by
  obtain ⟨ε, hε, hεiso, γ₀, hγ₀, _, hu⟩ :=
    RiemannRochTop_cut_loops_universal_property A hA hi o ho
  have heq (a : A) : γ a = γ₀ a := by
    obtain ⟨p, q, α, d, β, hα, hd, hβ, hp, hq, hc⟩ := hγ a
    obtain ⟨p₀, q₀, α₀, d₀, β₀, hα₀, hd₀, hβ₀, hp₀, hq₀, hc₀⟩ := hγ₀ a
    let W := max (w a) (ε a)
    have hW : 0 < W := (hw a).trans_le (le_max_left _ _)
    have hWiso : ∀ b ∈ A, |b.re - (a : ℂ).re| < W → b = a := by
      intro b hb h
      by_cases hle : w a ≤ ε a
      · apply hεiso a b hb
        simpa only [W, max_eq_right hle] using h
      · apply hiso a b hb
        simpa only [W, max_eq_left (le_of_not_ge hle)] using h
    rw [← hc, ← hc₀]
    apply congrArg FundamentalGroup.fromPath
    apply Quotient.sound
    exact RiemannRochTop_cut_loops_homotopic A hA a a.property W hW hWiso
      α d β α₀ d₀ β₀ hα
      (fun t => ⟨(hd t).1.trans_le (le_max_left _ _), (hd t).2⟩) hβ hα₀
      (fun t => ⟨(hd₀ t).1.trans_le (le_max_right _ _), (hd₀ t).2⟩) hβ₀
      (Or.inl ⟨hp, hp₀⟩) (Or.inr ⟨hq, hq₀⟩)
  have ht : γ = γ₀ := funext heq
  rw [ht]
  exact hu

#print axioms peripheral_cut_family_universal
end HodgeLean.Foundations.Program.G34Native
