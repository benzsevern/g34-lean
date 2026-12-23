module

public import HodgeLean.Foundations.Program.HurwitzPrymDefs
public import HodgeLean.Foundations.Program.HurwitzPrymCovAlg
public import HodgeLean.Foundations.Program.HurwitzPrymCovIsotypic
public import HodgeLean.Foundations.Program.HurwitzPrymCovLocal
public import HodgeLean.Foundations.Program.HurwitzPrymCovConnected
public import HodgeLean.Foundations.Program.HurwitzPrymCovRot
public import HodgeLean.Foundations.Program.HurwitzPrymCovDegree
public import HodgeLean.Foundations.Program.HurwitzPrymCovGalois
public import HodgeLean.Foundations.Program.HurwitzPrymCovLoop
public import HodgeLean.Foundations.Program.HurwitzPrymCovHodge
public import HodgeLean.Foundations.Program.HurwitzPrymCovSphere
public import HodgeLean.Foundations.Program.HurwitzPrymCovInvariant
public import HodgeLean.Foundations.Program.HurwitzPrymCovDescent
public import HodgeLean.Foundations.Program.HurwitzPrymAlgElliptic
public import HodgeLean.Foundations.Program.HurwitzPrymAlg2Torus
public import HodgeLean.Foundations.Program.HurwitzPrymRexConj
public import HodgeLean.Foundations.Program.G32Finite
public import HodgeLean.Foundations.ComplexFractionalAngle
public import HodgeLean.Foundations.Program.HurwitzPrymRexCW
public import HodgeLean.Foundations.Program.HurwitzPrymRexCoverLocal
public import HodgeLean.Foundations.Program.HurwitzPrymRexFillMain
public import HodgeLean.Foundations.Program.HurwitzPrymRRExist
public import HodgeLean.Foundations.Program.HurwitzPrymRRForm
public import HodgeLean.Foundations.Program.RiemannRoch
public import HodgeLean.Foundations.Program.HurwitzPrymProofsPart1

@[expose] public section

noncomputable section

open Manifold TopologicalSpace HodgeLean.Papers
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Symplectic
open HodgeLean.Adapters
open scoped TensorProduct ContDiff

namespace HodgeLean.Foundations.Program

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-! ## Images of endomorphisms and isotypic ranks -/

section Isotypic

set_option maxHeartbeats 400000 in
theorem b4_finrank_imageQuot_aux {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F) (f : Λ →+ Λ)
    (hf : F ≤ F.comap (b2_cplxMap f)) :
    Module.finrank ℂ ((ℂ ⊗[ℤ] f.range) ⧸ b2_imageF F f) =
      Module.finrank ℂ ((b2_conjSubmodule Λ F).map (b2_cplxMap f)) := by
  exact b4cov_finrank_imageQuot F hF f hf

set_option maxHeartbeats 400000 in
theorem b4_finrank_imageF_aux {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F) (f : Λ →+ Λ)
    (hf : F ≤ F.comap (b2_cplxMap f)) :
    Module.finrank ℂ (b2_imageF F f) = Module.finrank ℂ (F.map (b2_cplxMap f)) := by
  exact b4cov_finrank_imageF F hF f hf

set_option maxHeartbeats 400000 in
theorem b4_finrank_map_isotypic_aux {G : Type} [Group G] [Fintype G]
    {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (σ : Representation ℂ G M) (W : Submodule ℂ M) (hW : ∀ g, W ≤ W.comap (σ g))
    {k : ℕ} {V : Fin k → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible]
    (hdist : ∀ i j, i ≠ j → ∀ φ : Representation.IntertwiningMap (ρ i) (ρ j), φ = 0)
    (a : G → ℂ)
    (hkill : ∀ (V' : Type) [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
      (ρ' : Representation ℂ G V'), ρ'.IsIrreducible →
        (∀ i, ∀ φ : Representation.IntertwiningMap ρ' (ρ i), φ = 0) → ∑ g, a g • ρ' g = 0) :
    Module.finrank ℂ (W.map (∑ g, a g • σ g)) =
      ∑ i, Module.finrank ℂ (b4_HomG (ρ i) (fun g ↦ σ g) W) *
        Module.finrank ℂ (LinearMap.range (∑ g, a g • ρ i g)) := by
  exact b4cov_finrank_map_isotypic σ ρ hdist a hkill W hW

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {C : Type} [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]
variable {G : Type} [Group G] [Fintype G] [MulAction G C]

set_option maxHeartbeats 400000 in
theorem b4_prym_finrank_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (σ : Representation ℂ G (ℂ ⊗[ℤ] b3_periodLattice E C)) (hσ : ∀ g, σ g = b4_cplxAct E g)
    {k : ℕ} {V : Fin k → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible]
    (hdist : ∀ i j, i ≠ j → ∀ φ : Representation.IntertwiningMap (ρ i) (ρ j), φ = 0)
    (a : G → ℤ)
    (hkill : ∀ (V' : Type) [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
      (ρ' : Representation ℂ G V'), ρ'.IsIrreducible →
        (∀ i, ∀ φ : Representation.IntertwiningMap ρ' (ρ i), φ = 0) →
          ∑ g, (a g : ℂ) • ρ' g = 0) :
    Module.finrank ℂ ((ℂ ⊗[ℤ] (b4_groupEnd E (C := C) a).range) ⧸ b4_prymF E a) =
      ∑ i, Module.finrank ℂ (b4_HomG (ρ i) (fun g ↦ σ g) (b2_conjSubmodule _ (b3_periodF E C))) *
        Module.finrank ℂ (LinearMap.range (∑ g, (a g : ℂ) • ρ i g)) := by
  have := b3_periodLattice_finite (C := C) hE
  have := b3_periodLattice_free (E := E) (C := C)
  rw [b4_prymF, b4cov_finrank_imageQuot _ (b3_isWeightOne hE) _ (b4_groupEnd_periodF_aux hG a),
    b4_cplxMap_groupEnd_aux,
    show (∑ g, (a g : ℂ) • b4_cplxAct E (C := C) g) = ∑ g, (a g : ℂ) • σ g from
      Finset.sum_congr rfl fun g _ ↦ by rw [hσ]]
  exact b4cov_finrank_map_isotypic σ ρ hdist (fun g ↦ (a g : ℂ)) hkill _
    fun g ↦ (hσ g).symm ▸ b4_cplxAct_conjF_aux hG g

set_option maxHeartbeats 400000 in
theorem b4_prymF_finrank_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (σ : Representation ℂ G (ℂ ⊗[ℤ] b3_periodLattice E C)) (hσ : ∀ g, σ g = b4_cplxAct E g)
    {k : ℕ} {V : Fin k → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible]
    (hdist : ∀ i j, i ≠ j → ∀ φ : Representation.IntertwiningMap (ρ i) (ρ j), φ = 0)
    (a : G → ℤ)
    (hkill : ∀ (V' : Type) [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
      (ρ' : Representation ℂ G V'), ρ'.IsIrreducible →
        (∀ i, ∀ φ : Representation.IntertwiningMap ρ' (ρ i), φ = 0) →
          ∑ g, (a g : ℂ) • ρ' g = 0) :
    Module.finrank ℂ (b4_prymF E (C := C) a) =
      ∑ i, Module.finrank ℂ (b4_HomG (ρ i) (fun g ↦ σ g) (b3_periodF E C)) *
        Module.finrank ℂ (LinearMap.range (∑ g, (a g : ℂ) • ρ i g)) := by
  have := b3_periodLattice_finite (C := C) hE
  rw [b4_prymF, b4cov_finrank_imageF _ (b3_isWeightOne hE) _ (b4_groupEnd_periodF_aux hG a),
    b4_cplxMap_groupEnd_aux,
    show (∑ g, (a g : ℂ) • b4_cplxAct E (C := C) g) = ∑ g, (a g : ℂ) • σ g from
      Finset.sum_congr rfl fun g _ ↦ by rw [hσ]]
  exact b4cov_finrank_map_isotypic σ ρ hdist (fun g ↦ (a g : ℂ)) hkill _
    fun g ↦ (hσ g).symm ▸ b4_cplxAct_periodF_aux hG g

end Isotypic

/-! ## Riemann existence -/

section Existence

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℂ, E') ω Y]

set_option maxHeartbeats 400000 in
theorem b4_exists_genusZero_aux :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : IsManifold 𝓘(ℂ, ℂ) ω Y)
      (_ : T2Space Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : Nonempty Y),
      Module.finrank ℂ (b3_HolForm ℂ Y) = 0 := by
  exact b4cov_exists_genusZero

set_option maxHeartbeats 400000 in
theorem b4_exists_galoisCovering_aux [T2Space Y] [ConnectedSpace Y]
    (hE' : Module.finrank ℂ E' = 1) (B : Set Y) (hB : B.Finite) (y₀ : {y : Y // y ∉ B})
    {G : Type} [Group G] [Finite G] (φ : FundamentalGroup {y : Y // y ∉ B} y₀ →* Gᵐᵒᵖ)
    (hφ : Function.Surjective φ) :
    ∃ (U : Type) (_ : TopologicalSpace U) (_ : MulAction G U) (p : U → {y : Y // y ∉ B})
      (hp : IsQuotientCoveringMap p G),
      ConnectedSpace U ∧ ∃ e : p ⁻¹' {y₀}, hp.fundamentalGroupToMulOpposite e = φ := by
  have := HurwitzPrymRexCover.pathConnectedSpace_compl E' hE' hB y₀
  exact HurwitzPrymRexCover.exists_galoisCovering
    (fun x N hN ↦ HurwitzPrymRexCover.good_nhds E' hB x N hN) φ hφ

set_option maxHeartbeats 400000 in
theorem b4_extend_galoisCovering_aux (hE : Module.finrank ℂ E = 1)
    [Nonempty Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] (hE' : Module.finrank ℂ E' = 1)
    (B : Set Y) (hB : B.Finite) {G : Type} [Group G] [Finite G]
    {U : Type} [TopologicalSpace U] [MulAction G U] [ConnectedSpace U]
    (p : U → {y : Y // y ∉ B}) (hp : IsQuotientCoveringMap p G) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace E C) (_ : IsManifold 𝓘(ℂ, E) ω C)
      (_ : T2Space C) (_ : CompactSpace C) (_ : ConnectedSpace C) (_ : Nonempty C)
      (_ : MulAction G C)
      (f : C → Y) (ι : U → C),
      (∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x)) ∧
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ω f ∧ b4_IsGaloisCover G f ∧
      Topology.IsOpenEmbedding ι ∧ Set.range ι = f ⁻¹' Bᶜ ∧
      (∀ u, f (ι u) = p u) ∧ ∀ (g : G) (u : U), ι (g • u) = g • ι u := by
  exact HurwitzPrymRexFill.extend hE hE' B hB p hp

set_option maxHeartbeats 400000 in
theorem b4_punctured_presentation_aux (hE : Module.finrank ℂ E = 1)
    [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] (hE' : Module.finrank ℂ E' = 1)
    (hY : Module.finrank ℂ (b3_HolForm E' Y) = 0)
    {r : ℕ} (b : Fin r → Y) (hb : Function.Injective b) (y₀ : {y : Y // y ∉ Set.range b}) :
    ∃ γ : Fin r → FundamentalGroup {y : Y // y ∉ Set.range b} y₀,
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (k : Fin r → H), (List.ofFn k).prod = 1 →
        ∃! φ : FundamentalGroup {y : Y // y ∉ Set.range b} y₀ →* H, ∀ j, φ (γ j) = k j) ∧
      ∀ (C : Type) [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C] [T2Space C]
        [CompactSpace C] [ConnectedSpace C] (G : Type) [Group G] [Finite G] [MulAction G C]
        [FaithfulSMul G C],
        (∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x)) →
        ∀ f : C → Y, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ω f → b4_IsGaloisCover G f →
        (∀ x, f x ∉ Set.range b → MulAction.stabilizer G x = ⊥) →
        ∀ (j : Fin r) (c : Path y₀ y₀), FundamentalGroup.fromPath ⟦c⟧ = γ j →
        ∀ (Γ : C(unitInterval, C)) (k : G), (∀ t, f (Γ t) = (c t : Y)) → Γ 1 = k • Γ 0 →
          ∃ x, f x = b j ∧ b4_IsRotGen E x k := by
  obtain ⟨e, he, heinv⟩ := b4c_genusZero_equiv hE' hY
  let b' : Fin r → OnePoint ℂ := e ∘ b
  have hb' : Function.Injective b' := e.injective.comp hb
  let eB : {y : Y // y ∉ Set.range b} ≃ₜ
      {y : OnePoint ℂ // y ∉ Set.range b'} :=
    e.subtype (fun y ↦ by simp [b', Set.mem_range, Function.comp_def])
  obtain ⟨δ, hp, hu, hm⟩ := b4c_pi1_puncturedSphere b' hb' (eB y₀)
  obtain ⟨g, hg⟩ := RiemannRochTop_homeomorph_pi1_map eB y₀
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
      have hx := congrArg (fun q ↦ q (g x)) heq
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g.symm_apply_apply] using hx
  · intro C _ _ _ _ _ _ G _ _ _ _ hG f hf hgal hfree i c hc Γ k hΓ hend
    have hgal' : b4_IsGaloisCover G (e ∘ f) := by
      refine ⟨fun l x ↦ congrArg e (hgal.1 l x), ?_⟩
      intro x z hxz
      exact hgal.2 x z (e.injective hxz)
    have hfree' : ∀ x, (e ∘ f) x ∉ Set.range b' →
        MulAction.stabilizer G x = ⊥ := by
      intro x hx
      apply hfree x
      rintro ⟨j, hj⟩
      exact hx ⟨j, congrArg e hj⟩
    have hc' : FundamentalGroup.fromPath ⟦c.map eB.continuous⟧ = δ i := by
      rw [← hg, hc, g.apply_symm_apply]
    obtain ⟨q, hq, hrot⟩ := hm E hE C G hG (e ∘ f) (he.comp hf) hgal' hfree'
      i (c.map eB.continuous) hc' Γ k (fun t ↦ congrArg e (hΓ t)) hend
    exact ⟨q, e.injective hq, hrot⟩

set_option maxHeartbeats 400000 in
theorem b4_riemannExistence_aux (hE : Module.finrank ℂ E = 1)
    [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] (hE' : Module.finrank ℂ E' = 1)
    (hY : Module.finrank ℂ (b3_HolForm E' Y) = 0)
    {G : Type} [Group G] [Finite G] {r : ℕ} (g : Fin r → G) (hg : b4_Nielsen g)
    (b : Fin r → Y) (hb : Function.Injective b) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace E C) (_ : IsManifold 𝓘(ℂ, E) ω C)
      (_ : T2Space C) (_ : CompactSpace C) (_ : ConnectedSpace C) (_ : Nonempty C)
      (_ : MulAction G C)
      (_ : FaithfulSMul G C) (f : C → Y),
      (∀ h : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ h • x)) ∧
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ω f ∧ b4_IsGaloisCover G f ∧
      (∀ x, f x ∉ Set.range b → MulAction.stabilizer G x = ⊥) ∧
      ∀ j, ∃ x, f x = b j ∧ b4_IsRotGen E x (g j) := by
  set b' : Fin r → Y := b ∘ Fin.rev
  have hb' : Function.Injective b' := hb.comp Fin.rev_injective
  have hrange : Set.range b' = Set.range b := Fin.rev_surjective.range_comp b
  have hBfin : (Set.range b').Finite := Set.finite_range b'
  obtain ⟨y₀, hy₀⟩ := HurwitzPrymRR_exists_not_mem hE' hBfin
  obtain ⟨γ, -, huniv, hlift⟩ :=
    b4_punctured_presentation_aux hE hE' hY b' hb' ⟨y₀, hy₀⟩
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
    b4_exists_galoisCovering_aux hE' (Set.range b') hBfin ⟨y₀, hy₀⟩ φ hφs
  obtain ⟨C, _, _, _, _, _, _, _, _, f, ι, hG, hf, hgal, hι, hιr, hfι, hιeq⟩ :=
    b4_extend_galoisCovering_aux (E := E) hE hE' (Set.range b') hBfin p hp
  have hfree : ∀ (k : G) (u : U), k • u = u → k = 1 := by
    intro k u hku
    obtain ⟨V, hV, hV'⟩ := hp.disjoint u
    exact hV' k ⟨u, ⟨u, mem_of_mem_nhds hV, hku⟩, mem_of_mem_nhds hV⟩
  have hstab : ∀ x, f x ∉ Set.range b' → MulAction.stabilizer G x = ⊥ := by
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
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hfaith, f, hG, hf, hgal,
    fun x hx ↦ hstab x (hrange ▸ hx), fun j ↦ ?_⟩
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

end Existence

/-! ## The explicit instance: `μ₄` on `ℂ ⧸ (ℤ + iℤ)` -/

section Elliptic

set_option maxHeartbeats 400000 in
theorem b4_ellipticRot_contMDiff_aux (g : Multiplicative (ZMod 4)) :
    ContMDiff 𝓘(ℂ, b3_EllipticModel) 𝓘(ℂ, b3_EllipticModel) ω (fun x : b3_Elliptic ↦ g • x) := by
  exact HurwitzPrymAlg_ellipticScale_contMDiff (Multiplicative.toAdd g).val

set_option maxHeartbeats 400000 in
theorem b4_ellipticRot_faithful_aux : FaithfulSMul (Multiplicative (ZMod 4)) b3_Elliptic := by
  constructor
  intro g h heq
  have hp : Complex.I ^ (Multiplicative.toAdd g).val =
      Complex.I ^ (Multiplicative.toAdd h).val :=
    HurwitzPrymAlg_ellipticScale_scalar_eq heq
  apply Multiplicative.ext
  apply ZMod.val_injective
  have hg := (Multiplicative.toAdd g).val_lt
  have hh := (Multiplicative.toAdd h).val_lt
  interval_cases (Multiplicative.toAdd g).val <;>
    interval_cases (Multiplicative.toAdd h).val
  all_goals norm_num [Complex.I_sq] at hp
  all_goals try norm_num
  all_goals have hi := congrArg Complex.im hp; norm_num at hi

set_option maxHeartbeats 400000 in
theorem b4_ellipticRot_invariantForms_aux :
    b4_invariantForms b3_EllipticModel b3_Elliptic (Multiplicative (ZMod 4)) = ⊥ := by
  rw [eq_bot_iff]
  intro θ hθ
  have hhol : θ ∈ b3_HolForm b3_EllipticModel b3_Elliptic := hθ.1
  have hfix : θ ∈ LinearMap.ker
      (b4_formAct b3_EllipticModel (C := b3_Elliptic)
        (Multiplicative.ofAdd (1 : ZMod 4)) - LinearMap.id) := by
    exact (Submodule.mem_iInf _).mp hθ.2 (Multiplicative.ofAdd (1 : ZMod 4))
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hfix
  apply (Submodule.mem_bot ℂ).mpr
  funext p
  letI : ConnectedSpace b3_Elliptic := b3_elliptic_connectedSpace
  have hform := HurwitzPrymAlg2_torus_form_eq b2_stdF ⟨θ, hhol⟩
  change θ = HurwitzPrymAlg2_invForm b2_stdF (LinearMap.toContinuousLinearMap
    (HurwitzPrymAlg2_formFunctional b2_stdF ⟨θ, hhol⟩)) at hform
  have hp := congrFun hfix p
  change θ ⟨(Multiplicative.ofAdd (1 : ZMod 4))⁻¹ • p.1,
    mfderiv 𝓘(ℂ, b3_EllipticModel) 𝓘(ℂ, b3_EllipticModel)
      (fun x : b3_Elliptic ↦ (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ • x) p.1 p.2⟩ = θ p at hp
  change θ ⟨_, mfderiv 𝓘(ℂ, b3_EllipticModel) 𝓘(ℂ, b3_EllipticModel)
    (b4_ellipticScale 3) p.1 p.2⟩ = θ p at hp
  have hd := HurwitzPrymAlg_ellipticScale_mfderiv 3 p.1 p.2
  change mfderiv 𝓘(ℂ, b3_EllipticModel) 𝓘(ℂ, b3_EllipticModel)
    (b4_ellipticScale 3) p.1 p.2 = Complex.I ^ (3 : ℕ) • p.2 at hd
  rw [congrFun hform _, congrFun hform _] at hp
  change (LinearMap.toContinuousLinearMap
      (HurwitzPrymAlg2_formFunctional b2_stdF ⟨θ, hhol⟩))
        (mfderiv 𝓘(ℂ, b3_EllipticModel) 𝓘(ℂ, b3_EllipticModel)
          (b4_ellipticScale 3) p.1 p.2) =
    (LinearMap.toContinuousLinearMap
      (HurwitzPrymAlg2_formFunctional b2_stdF ⟨θ, hhol⟩)) p.2 at hp
  rw [hd] at hp
  have hm := (LinearMap.toContinuousLinearMap
    (HurwitzPrymAlg2_formFunctional b2_stdF ⟨θ, hhol⟩)).map_smul
      (Complex.I ^ (3 : ℕ)) p.2
  have hp' := hm.symm.trans hp
  have hi : Complex.I ^ (3 : ℕ) = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hi] at hp'
  have hne : (-Complex.I : ℂ) - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hv : (LinearMap.toContinuousLinearMap
      (HurwitzPrymAlg2_formFunctional b2_stdF ⟨θ, hhol⟩)) p.2 = 0 :=
    (mul_eq_zero.mp (show
      (-Complex.I - 1) * (LinearMap.toContinuousLinearMap
        (HurwitzPrymAlg2_formFunctional b2_stdF ⟨θ, hhol⟩)) p.2 = 0 by
    calc
      ((-Complex.I - 1) * (LinearMap.toContinuousLinearMap
          (HurwitzPrymAlg2_formFunctional b2_stdF ⟨θ, hhol⟩)) p.2) =
          (-Complex.I) * (LinearMap.toContinuousLinearMap
            (HurwitzPrymAlg2_formFunctional b2_stdF ⟨θ, hhol⟩)) p.2 -
            (LinearMap.toContinuousLinearMap
              (HurwitzPrymAlg2_formFunctional b2_stdF ⟨θ, hhol⟩)) p.2 := by ring
      _ = 0 := sub_eq_zero.mpr hp')).resolve_left hne
  simpa [HurwitzPrymAlg2_invForm] using (congrFun hform p).trans hv

set_option maxHeartbeats 400000 in
theorem b4_ellipticRot_rotGen_zero_aux :
    b4_IsRotGen b3_EllipticModel (0 : b3_Elliptic) (Multiplicative.ofAdd (1 : ZMod 4)) := by
  have hord : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
    rw [orderOf_eq_iff (by norm_num)]
    constructor
    · decide
    · intro m hm hm0
      interval_cases m <;> decide
  refine ⟨by change b4_ellipticScale 1 0 = 0; exact map_zero _, ?_, ?_⟩
  · have hstab : MulAction.stabilizer (Multiplicative (ZMod 4)) (0 : b3_Elliptic) = ⊤ := by
      ext g
      change g • (0 : b3_Elliptic) = 0 ↔ _
      change b4_ellipticScale (Multiplicative.toAdd g).val 0 = 0 ↔ _
      simp
    rw [hstab]
    simpa [Nat.card_eq_fintype_card] using hord
  · intro v
    change mfderiv (modelWithCornersSelf ℂ b3_EllipticModel)
      (modelWithCornersSelf ℂ b3_EllipticModel)
      (b4_ellipticScale 1) 0 v = _
    rw [HurwitzPrymAlg_ellipticScale_mfderiv]
    congr 1
    rw [hord]
    norm_num only [pow_one, Nat.cast_ofNat]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 4 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp

set_option maxHeartbeats 400000 in
theorem HurwitzPrymAlg2_formAct_apply (g : Multiplicative (ZMod 4))
    (θ : b3_HolForm b3_EllipticModel b3_Elliptic) :
    b4_formAct b3_EllipticModel (C := b3_Elliptic) g θ =
      Complex.I ^ (Multiplicative.toAdd g⁻¹).val • θ := by
  funext p
  letI : ConnectedSpace b3_Elliptic := b3_elliptic_connectedSpace
  have hform := HurwitzPrymAlg2_torus_form_eq b2_stdF θ
  change (θ : TangentBundle 𝓘(ℂ, b3_EllipticModel) b3_Elliptic → ℂ) =
    HurwitzPrymAlg2_invForm b2_stdF (LinearMap.toContinuousLinearMap
      (HurwitzPrymAlg2_formFunctional b2_stdF θ)) at hform
  change (θ : TangentBundle 𝓘(ℂ, b3_EllipticModel) b3_Elliptic → ℂ)
    ⟨_, mfderiv 𝓘(ℂ, b3_EllipticModel) 𝓘(ℂ, b3_EllipticModel)
      (b4_ellipticScale (Multiplicative.toAdd g⁻¹).val) p.1 p.2⟩ =
    Complex.I ^ (Multiplicative.toAdd g⁻¹).val *
      (θ : TangentBundle 𝓘(ℂ, b3_EllipticModel) b3_Elliptic → ℂ) p
  rw [congrFun hform _, congrFun hform _]
  change (LinearMap.toContinuousLinearMap (HurwitzPrymAlg2_formFunctional b2_stdF θ))
      (mfderiv 𝓘(ℂ, b3_EllipticModel) 𝓘(ℂ, b3_EllipticModel)
        (b4_ellipticScale (Multiplicative.toAdd g⁻¹).val) p.1 p.2) = _
  have hd := HurwitzPrymAlg_ellipticScale_mfderiv
    (Multiplicative.toAdd g⁻¹).val p.1 p.2
  change mfderiv 𝓘(ℂ, b3_EllipticModel) 𝓘(ℂ, b3_EllipticModel)
    (b4_ellipticScale (Multiplicative.toAdd g⁻¹).val) p.1 p.2 =
      Complex.I ^ (Multiplicative.toAdd g⁻¹).val • p.2 at hd
  rw [hd]
  exact map_smul _ _ _

set_option maxHeartbeats 400000 in
theorem b4_ellipticRot_finrank_forms_aux (a : ℕ) :
    Module.finrank ℂ (b4_HomG (b4_char4 a)
      (fun g ↦ b4_formAct b3_EllipticModel (C := b3_Elliptic) g)
      (b3_HolForm b3_EllipticModel b3_Elliptic)) = if a % 4 = 3 then 1 else 0 := by
  let M := b3_HolForm b3_EllipticModel b3_Elliptic
  let H := b4_HomG (b4_char4 a)
    (fun g ↦ b4_formAct b3_EllipticModel (C := b3_Elliptic) g) M
  have hact := HurwitzPrymAlg2_formAct_apply
  have hdim : Module.finrank ℂ (ℂ →ₗ[ℂ] M) = 1 := by
    rw [Module.finrank_linearMap, b3_elliptic_finrank_holForm]
    simp
  split_ifs with ha
  · have hscalar (g : Multiplicative (ZMod 4)) :
        Complex.I ^ (a * (Multiplicative.toAdd g).val) =
          Complex.I ^ (Multiplicative.toAdd g⁻¹).val := by
      let z := Multiplicative.toAdd g
      change Complex.I ^ (a * z.val) = Complex.I ^ (-z).val
      rw [b4_I_pow_mod, Nat.mul_mod, ha]
      rw [ZMod.neg_val']
      have hz := z.val_lt
      interval_cases z.val <;> norm_num [b4_I_pow_mod, Complex.I_sq]
    let e : H ≃ₗ[ℂ] M :=
      { toFun := fun φ ↦ ⟨φ.1 1, φ.2.1 1⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun θ ↦ ⟨
          { toFun := fun z ↦ z • (θ : TangentBundle 𝓘(ℂ, b3_EllipticModel) b3_Elliptic → ℂ)
            map_add' := fun x y ↦ by simp [add_smul]
            map_smul' := fun x y ↦ by simp [mul_smul] },
          fun v ↦ M.smul_mem v θ.2,
          fun g v ↦ by
            change (Complex.I ^ (a * (Multiplicative.toAdd g).val) * v) •
                (θ : TangentBundle 𝓘(ℂ, b3_EllipticModel) b3_Elliptic → ℂ) =
              b4_formAct b3_EllipticModel (C := b3_Elliptic) g
              (v • (θ : TangentBundle 𝓘(ℂ, b3_EllipticModel) b3_Elliptic → ℂ))
            rw [map_smul, hact]
            rw [smul_smul, hscalar]
            simp [mul_comm] ⟩
        left_inv := fun φ ↦ by
          apply Subtype.ext
          ext v p
          simpa using congrFun (φ.1.map_smul v 1).symm p
        right_inv := fun θ ↦ by
          apply Subtype.ext
          exact one_smul ℂ (θ : TangentBundle 𝓘(ℂ, b3_EllipticModel) b3_Elliptic → ℂ) }
    change Module.finrank ℂ H = 1
    rw [e.finrank_eq]
    exact b3_elliptic_finrank_holForm
  · have hbot : H = ⊥ := by
      rw [eq_bot_iff]
      intro φ hφ
      apply LinearMap.ext
      intro v
      have heq := hφ.2 (Multiplicative.ofAdd (1 : ZMod 4)) v
      have hv : φ v ∈ M := hφ.1 v
      have hactv := hact (Multiplicative.ofAdd (1 : ZMod 4)) ⟨φ v, hv⟩
      change φ ((b4_char4 a) (Multiplicative.ofAdd (1 : ZMod 4)) v) =
        b4_formAct b3_EllipticModel (C := b3_Elliptic)
          (Multiplicative.ofAdd (1 : ZMod 4)) (φ v) at heq
      rw [hactv] at heq
      change φ ((Complex.I ^ (a * 1)) • v) = Complex.I ^ 3 • φ v at heq
      rw [φ.map_smul] at heq
      simp only [mul_one] at heq
      have hamod : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
      interval_cases hmod : a % 4
      all_goals try contradiction
      all_goals rw [b4_I_pow_mod a, hmod] at heq
      all_goals ext p
      all_goals have hp := congrFun heq p
      all_goals norm_num [Complex.I_sq] at hp ⊢
      all_goals apply Complex.ext
      all_goals
        have hr := congrArg Complex.re hp
        have hi := congrArg Complex.im hp
        simp [Complex.mul_re, Complex.mul_im] at hr hi ⊢
        linarith
    change Module.finrank ℂ H = 0
    rw [hbot]
    simp

set_option maxHeartbeats 400000 in
theorem b4_ellipticRot_finrank_lattice_aux (a : ℕ) :
    Module.finrank ℂ (b4_HomG (b4_char4 a)
      (fun g ↦ b4_cplxAct b3_EllipticModel (C := b3_Elliptic) g) ⊤) =
      if a % 4 = 1 ∨ a % 4 = 3 then 1 else 0 := by
  let _ : ConnectedSpace b3_Elliptic := b3_elliptic_connectedSpace
  have hE := b3_ellipticModel_finrank
  have hG := b4_ellipticRot_contMDiff_aux
  have := b3_periodLattice_finite (C := b3_Elliptic) hE
  have hconj (g : Multiplicative (ZMod 4)) :
      b4_char4 (3 * a) g = (starRingEnd ℂ) (Complex.I ^ (a * (Multiplicative.toAdd g).val)) •
        LinearMap.id := by
    change (Complex.I ^ (3 * a * (Multiplicative.toAdd g).val)) • LinearMap.id = _
    rw [map_pow, Complex.conj_I, show -Complex.I = Complex.I ^ 3 by
      rw [pow_succ, Complex.I_sq]; ring, ← pow_mul, mul_assoc]
  have h4 : Module.finrank ℂ (b4_HomG (b4_char4 a)
      (fun g ↦ b4_cplxAct b3_EllipticModel (C := b3_Elliptic) g)
      (b2_conjSubmodule _ (b3_periodF b3_EllipticModel b3_Elliptic))) =
      Module.finrank ℂ (b4_HomG (b4_char4 (3 * a))
      (fun g ↦ b4_cplxAct b3_EllipticModel (C := b3_Elliptic) g)
      (b3_periodF b3_EllipticModel b3_Elliptic)) :=
    (HurwitzPrymRex_finrank_homG_char (b4_char4 a)
      (fun g ↦ Complex.I ^ (a * (Multiplicative.toAdd g).val)) (fun g ↦ rfl) _ _).trans
      ((HurwitzPrymRex_finrank_eig_conj
        (fun g ↦ b4_latticeAct b3_EllipticModel (C := b3_Elliptic) g) _ _).trans
        (HurwitzPrymRex_finrank_homG_char _ _ hconj _ _).symm)
  have hsum := congrArg₂ (· + ·)
    ((b4_hodge_eq_holo_aux hE hG (b4_char4 a)).trans (b4_ellipticRot_finrank_forms_aux a))
    (h4.trans ((b4_hodge_eq_holo_aux hE hG (b4_char4 (3 * a))).trans
      (b4_ellipticRot_finrank_forms_aux (3 * a))))
  refine (b4_homG_split_aux hE hG (b4_char4 a)).trans (hsum.trans ?_)
  exact HurwitzPrymRex_char4_count a

end Elliptic

/-! ## The G32 adapter -/


#print axioms b4_formRepresentation_invariants_eq_bot
#print axioms b4_formRepresentation_character_sum_eq_zero
#print axioms b4_fixedKernel
#print axioms b4_fixedKernel_finiteSupport
#print axioms b4_lam_rotGen_pow
#print axioms b4_sum_fixed_eq_sum_rotGen_powers
#print axioms b4_holo_multiplicity_fixedKernel
#print axioms b4_fixedKernel_character_sum
#print axioms b4_chevalleyWeil_holo_aux

end HodgeLean.Foundations.Program
