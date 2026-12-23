module

public import HodgeLean.Foundations.Program.G34Native.NielsenCurveCovers

@[expose] public section

/-! # Retaining the based data in the B4 construction -/
set_option maxHeartbeats 400000
noncomputable section
open Manifold Topology
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- A presentation on an equal branch-complement set.
Source: `b4_punctured_presentation_aux`; equality transport. -/
theorem punctured_presentation_on_set (hE : Module.finrank ℂ ℂ = 1)
    (hE' : Module.finrank ℂ ℂ = 1)
    (hY : Module.finrank ℂ (b3_HolForm ℂ (OnePoint ℂ)) = 0)
    {r : ℕ} (b : Fin r → (OnePoint ℂ)) (hb : Function.Injective b) (B : Set (OnePoint ℂ)) (hB : B = Set.range b) (y₀ : {y : (OnePoint ℂ) // y ∉ B}) :
    ∃ γ : Fin r → FundamentalGroup {y : (OnePoint ℂ) // y ∉ B} y₀,
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (k : Fin r → H), (List.ofFn k).prod = 1 →
        ∃! φ : FundamentalGroup {y : (OnePoint ℂ) // y ∉ B} y₀ →* H, ∀ j, φ (γ j) = k j) ∧
      ∀ (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C]
        [CompactSpace C] [ConnectedSpace C] (G : Type) [Group G] [Finite G] [MulAction G C]
        [FaithfulSMul G C],
        (∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C ↦ g • x)) →
        ∀ f : C → (OnePoint ℂ), ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f → b4_IsGaloisCover G f →
        (∀ x, f x ∉ B → MulAction.stabilizer G x = ⊥) →
        ∀ (j : Fin r) (c : Path y₀ y₀), FundamentalGroup.fromPath ⟦c⟧ = γ j →
        ∀ (Γ : C(unitInterval, C)) (k : G), (∀ t, f (Γ t) = (c t : (OnePoint ℂ))) → Γ 1 = k • Γ 0 →
          ∃ x, f x = b j ∧ b4_IsRotGen ℂ x k := by
  subst B
  exact b4_punctured_presentation_aux hE hE' hY b hb y₀

/-- The B4 construction with its original based covering and compactification embedding.
The positive presentation is indexed by reversed branch order; its monodromies are
`g j.rev` in the opposite group. No assertion about a separately selected cover is made.
Source: Forster, Lectures on Riemann Surfaces, Theorem 8.4;
`b4_riemannExistence_aux`, with the based witnesses retained. -/
theorem riemannExistence_marked {G : Type} [Group G] [Finite G] {r : ℕ} (g : Fin r → G) (hg : b4_Nielsen g)
    (b : Fin r → OnePoint ℂ) (hb : Function.Injective b) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C) (_ : IsManifold 𝓘(ℂ, ℂ) ω C)
      (_ : T2Space C) (_ : CompactSpace C) (_ : ConnectedSpace C) (_ : Nonempty C)
      (_ : MulAction G C)
      (_ : FaithfulSMul G C) (f : C → OnePoint ℂ),
      (∀ h : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C ↦ h • x)) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f ∧ b4_IsGaloisCover G f ∧
      (∀ x, f x ∉ Set.range b → MulAction.stabilizer G x = ⊥) ∧
      (∀ j, ∃ x, f x = b j ∧ b4_IsRotGen ℂ x (g j)) ∧
      ∃ (y₀ : {y : OnePoint ℂ // y ∉ Set.range b})
        (γ : Fin r → FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} y₀)
        (U : Type) (_ : TopologicalSpace U) (_ : MulAction G U)
        (p : U → {y : OnePoint ℂ // y ∉ Set.range b})
        (hp : IsQuotientCoveringMap p G) (e : p ⁻¹' {y₀}) (ι : U → C),
        (List.ofFn γ).prod = 1 ∧
        (∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
          ∃! φ : FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} y₀ →* H,
            ∀ j, φ (γ j) = v j) ∧
        (∀ j, hp.fundamentalGroupToMulOpposite e (γ j) = MulOpposite.op (g j.rev)) ∧
        Topology.IsOpenEmbedding ι ∧ Set.range ι = f ⁻¹' (Set.range b)ᶜ ∧
        (∀ u, f (ι u) = p u) ∧ (∀ (h : G) (u : U), ι (h • u) = h • ι u) := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  have hE' := hE
  have hY : Module.finrank ℂ (b3_HolForm ℂ (OnePoint ℂ)) = 0 := by
    have hz : b3_HolForm ℂ (OnePoint ℂ) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun θ hθ ↦ b4cov_sphere_form_eq_zero θ hθ
    rw [hz, finrank_bot]
  set b' : Fin r → OnePoint ℂ := b ∘ Fin.rev
  have hb' : Function.Injective b' := hb.comp Fin.rev_injective
  have hrange : Set.range b' = Set.range b := Fin.rev_surjective.range_comp b
  have hBfin : (Set.range b).Finite := Set.finite_range b
  obtain ⟨y₀, hy₀⟩ := HurwitzPrymRR_exists_not_mem hE' hBfin
  have hpresentation := punctured_presentation_on_set hE hE' hY b' hb'
    (Set.range b) hrange.symm ⟨y₀, hy₀⟩
  obtain ⟨γ, hprod, huniv, hlift⟩ := hpresentation
  obtain ⟨φ, hφ, -⟩ := huniv Gᵐᵒᵖ (fun j ↦ MulOpposite.op (g j.rev))
    ((HurwitzPrymRR_prod_op_rev g).trans (by rw [hg.1, MulOpposite.op_one]))
  have hφs : Function.Surjective φ := by
    intro z
    have hz : z.unop ∈ Subgroup.closure (Set.range g) := by rw [hg.2]; trivial
    have key : ∀ x ∈ Subgroup.closure (Set.range g), ∃ a, φ a = MulOpposite.op x := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact ⟨γ i.rev, by rw [hφ, Fin.rev_rev]⟩
      | one => exact ⟨1, by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨c, hc⟩ := hy
        exact ⟨c * a, by rw [map_mul, ha, hc, MulOpposite.op_mul]⟩
      | inv x _ hx =>
        obtain ⟨a, ha⟩ := hx
        exact ⟨a⁻¹, by rw [map_inv, ha, MulOpposite.op_inv]⟩
    obtain ⟨a, ha⟩ := key _ hz
    exact ⟨a, by rw [ha, MulOpposite.op_unop]⟩
  obtain ⟨U, _, _, p, hp, hUc, e, he⟩ :=
    b4_exists_galoisCovering_aux hE' (Set.range b) hBfin ⟨y₀, hy₀⟩ φ hφs
  obtain ⟨C, _, _, _, _, _, _, _, _, f, ι, hG, hf, hgal, hι, hιr, hfι, hιeq⟩ :=
    b4_extend_galoisCovering_aux (E := ℂ) hE hE' (Set.range b) hBfin p hp
  have hfree : ∀ (k : G) (u : U), k • u = u → k = 1 := by
    intro k u hku
    obtain ⟨V, hV, hV'⟩ := hp.disjoint u
    exact hV' k ⟨u, ⟨u, mem_of_mem_nhds hV, hku⟩, mem_of_mem_nhds hV⟩
  have hstab : ∀ x, f x ∉ Set.range b → MulAction.stabilizer G x = ⊥ := by
    intro x hx
    have : x ∈ Set.range ι := by rw [hιr]; exact hx
    obtain ⟨u, rfl⟩ := this
    rw [eq_bot_iff]
    intro k hk
    rw [MulAction.mem_stabilizer_iff, ← hιeq] at hk
    exact hfree k u (hι.injective hk)
  have hfaith : FaithfulSMul G C := by
    refine ⟨fun {k₁ k₂} h ↦ ?_⟩
    obtain ⟨u⟩ : Nonempty U := inferInstance
    have h1 : (k₂⁻¹ * k₁) • ι u = ι u := by rw [mul_smul, h, inv_smul_smul]
    rw [← hιeq] at h1
    have := hfree _ u (hι.injective h1)
    rwa [inv_mul_eq_one, eq_comm] at this
  have hrotation : ∀ j, ∃ x, f x = b j ∧ b4_IsRotGen ℂ x (g j) := by
    intro j
    obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective (γ j.rev).toPath
    have hc' : FundamentalGroup.fromPath ⟦c⟧ = γ j.rev := congrArg FundamentalGroup.fromPath hc
    have hcov := hp.isCoveringMap
    let L := hcov.liftPath c.toContinuousMap e.1 (c.source.trans e.2.symm)
    have hL1 : L 1 = g j • e.1 := by
      have h1 := hcov.monodromy_eq_apply_one (γ := c) (e := e) (Γ := L) (hcov.liftPath_lifts _ _ _)
        (hcov.liftPath_zero _ _ _)
      have h2 := hp.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := γ j.rev)
      rw [he, hφ, Fin.rev_rev, MulOpposite.unop_op] at h2
      change L 1 = _
      rw [← h1, h2, show (γ j.rev).asHom = Path.Homotopic.Quotient.mk c from hc.symm]
    obtain ⟨x, hx, hrot⟩ := hlift C G hG f hf hgal hstab j.rev c hc'
      ⟨ι ∘ L, hι.continuous.comp L.continuous⟩ (g j) (fun t ↦ by
        simp only [ContinuousMap.coe_mk, Function.comp_apply, hfι]
        exact congrArg Subtype.val (congrFun (hcov.liftPath_lifts _ _ _) t))
      (by
        simp only [ContinuousMap.coe_mk, Function.comp_apply, hL1, hιeq]
        exact congrArg (g j • ·) (congrArg ι (hcov.liftPath_zero _ _ _).symm))
    exact ⟨x, by rw [hx]; simp [b'], hrot⟩
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hfaith, f, hG, hf, hgal,
    hstab, hrotation,
    ⟨y₀, hy₀⟩, γ, U, inferInstance, inferInstance, p, hp, e, ι, hprod, huniv, ?_,
    hι, ?_, hfι, hιeq⟩
  · intro j
    rw [he, hφ]
  · exact hιr

#print axioms riemannExistence_marked
end HodgeLean.Foundations.Program.G34Native
