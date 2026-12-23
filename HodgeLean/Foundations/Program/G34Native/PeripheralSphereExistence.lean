module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPresentationReorder
public import HodgeLean.Foundations.Program.G34Native.PeripheralLassoTransport

@[expose] public section

/-! # Geometric peripheral presentations for arbitrary finite sphere branch sets -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- The punctured sphere presentation retains actual positive peripheral lassos at every
branch value, through the same holomorphic sphere coordinate and basepoint.
Source: `RiemannRochTop_move_puncture_biholomorphic`; Hatcher §1.3;
Fried, Israel J. Math. 179 (2010), §§1.1–1.2. -/
theorem peripheral_sphere_presentation {r : ℕ} (hr : 2 ≤ r)
    (b : Fin r → OnePoint ℂ) (hb : Function.Injective b)
    (o : {y : OnePoint ℂ // y ∉ Set.range b}) :
    ∃ γ : Fin r → FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} o,
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} o →* H,
          ∀ i, φ (γ i) = v i) ∧
      ∀ i, ∃ L : PeripheralLasso (Set.range b) o (b i),
        FundamentalGroup.fromPath ⟦L.loop⟧ = γ i := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  obtain ⟨e, he, hehol, _⟩ := RiemannRochTop_move_puncture_biholomorphic (b i₀)
  let b' : Fin r → OnePoint ℂ := e ∘ b
  have hb' : Function.Injective b' := e.injective.comp hb
  have hi : OnePoint.infty ∈ Set.range b' := ⟨i₀, he⟩
  have hn : ∃ a : ℂ, (a : OnePoint ℂ) ∈ Set.range b' := by
    have hne : b' i₁ ≠ OnePoint.infty := by
      rw [← he]
      intro h
      have hh := hb (e.injective h)
      have := congrArg Fin.val hh
      simp only [i₀, i₁] at this
      omega
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hne
    exact ⟨a, ⟨i₁, ha.symm⟩⟩
  let eB : {y : OnePoint ℂ // y ∉ Set.range b} ≃ₜ
      {y : OnePoint ℂ // y ∉ Set.range b'} :=
    e.subtype (fun y ↦ by simp [b', Set.mem_range, Function.comp_def])
  obtain ⟨δ, hp, hu, hl⟩ := peripheral_sphere_enumerated
    (Set.range b') (Set.finite_range b') hi hn (Equiv.ofInjective b' hb') (eB o)
  obtain ⟨g, hg⟩ := RiemannRochTop_homeomorph_pi1_map eB o
  refine ⟨fun i ↦ g.symm (δ i), ?_, ?_, ?_⟩
  · have h := congrArg g.symm hp
    simpa only [map_list_prod, List.map_ofFn, Function.comp_def, map_one] using h
  · intro H _ v hv
    obtain ⟨φ, hφ, huniq⟩ := hu H v hv
    refine ⟨φ.comp g.toMonoidHom, ?_, ?_⟩
    · intro i
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g.apply_symm_apply] using hφ i
    · intro ψ hψ
      have heq : ψ.comp g.symm.toMonoidHom = φ := huniq _ hψ
      ext x
      have hx := congrArg (fun f ↦ f (g x)) heq
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g.symm_apply_apply] using hx
  · intro i
    obtain ⟨L, hL⟩ := hl i
    obtain ⟨M, hM⟩ := peripheral_lasso_pullback e hehol eB (fun _ => rfl) L
    refine ⟨M, ?_⟩
    apply g.injective
    rw [g.apply_symm_apply, hg, hM]
    exact hL

/-- The same geometric presentation on a literally equal branch-complement set.
Source: `peripheral_sphere_presentation`, equality transport. -/
theorem peripheral_presentation_on_set {r : ℕ} (hr : 2 ≤ r)
    (b : Fin r → OnePoint ℂ) (hb : Function.Injective b)
    (B : Set (OnePoint ℂ)) (hB : B = Set.range b) (o : ↥Bᶜ) :
    ∃ γ : Fin r → FundamentalGroup ↥Bᶜ o,
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup ↥Bᶜ o →* H, ∀ i, φ (γ i) = v i) ∧
      ∀ i, ∃ L : PeripheralLasso B o (b i),
        FundamentalGroup.fromPath ⟦L.loop⟧ = γ i := by
  subst B
  exact peripheral_sphere_presentation hr b hb o

#print axioms peripheral_sphere_presentation
#print axioms peripheral_presentation_on_set
end HodgeLean.Foundations.Program.G34Native
