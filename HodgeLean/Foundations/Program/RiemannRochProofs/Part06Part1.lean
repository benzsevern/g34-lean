module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part05

@[expose] public section
set_option maxHeartbeats 400000
noncomputable section
open Manifold Set Filter Topology
open TauCeti.Contour
open MeasureTheory
open scoped ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]

/-- RiemannRochTop: the once-punctured presentation with its rotation-generator clause. -/
lemma RiemannRochTop_single_puncture_full (b : Fin 1 → OnePoint ℂ)
    (hb : Function.Injective b) (y₀ : {y : OnePoint ℂ // y ∉ Set.range b}) :
    ∃ γ : Fin 1 → FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} y₀,
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (k : Fin 1 → H), (List.ofFn k).prod = 1 →
        ∃! φ : FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} y₀ →* H, ∀ j, φ (γ j) = k j) ∧
      ∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E']
        (hE' : Module.finrank ℂ E' = 1) (C' : Type) [TopologicalSpace C'] [ChartedSpace E' C'] [IsManifold 𝓘(ℂ, E') ω C']
        [T2Space C'] [CompactSpace C'] [ConnectedSpace C'] (G : Type) [Group G] [Finite G]
        [MulAction G C'] [FaithfulSMul G C'],
        (∀ g : G, ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E') ω (fun x : C' ↦ g • x)) →
        ∀ f : C' → OnePoint ℂ, ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, ℂ) ω f → b4_IsGaloisCover G f →
        (∀ x, f x ∉ Set.range b → MulAction.stabilizer G x = ⊥) →
        ∀ (j : Fin 1) (c : Path y₀ y₀), FundamentalGroup.fromPath ⟦c⟧ = γ j →
        ∀ (Γ : C(unitInterval, C')) (k : G), (∀ t, f (Γ t) = (c t : OnePoint ℂ)) →
          Γ 1 = k • Γ 0 → ∃ x, f x = b j ∧ b4_IsRotGen E' x k := by
  obtain ⟨γ, hprod, huniv⟩ := RiemannRochTop_single_puncture_presentation b y₀
  refine ⟨γ, hprod, huniv, ?_⟩
  intro E' _ _ hE' C' _ _ _ _ _ _ G _ _ _ _ hG f hf hgal hfree j c _hc Γ k hΓ _hk
  have hfree' : ∀ x, f x ≠ b 0 → MulAction.stabilizer G x = ⊥ := by
    intro x hx
    apply hfree x
    rintro ⟨i, hi⟩
    exact hx (hi.symm.trans (congrArg b (Subsingleton.elim i 0)))
  have hu : f (Γ 0) ≠ b 0 := by
    rw [hΓ 0]
    intro h
    exact (c 0).property ⟨0, h.symm⟩
  have hall := RiemannRochTop_single_branch_trivial hE' hG f hf hgal (b 0) hfree' (Γ 0) hu
  have hsurj : Function.Surjective f := b4cov_surjective (by simp) f hf
    (b4cov_nonconst_of_galois hE' f hgal (Γ 0))
  obtain ⟨x, hx⟩ := hsurj (b j)
  obtain ⟨g, hg⟩ := b4cov_exists_rotGen hE' hG x
  refine ⟨x, hx, ?_⟩
  simpa only [hall g, hall k] using hg

/-- RiemannRochTop: the presentation of the sphere with no punctures. -/
lemma RiemannRochTop_unpunctured_full (b : Fin 0 → OnePoint ℂ)
    (hb : Function.Injective b) (y₀ : {y : OnePoint ℂ // y ∉ Set.range b}) :
    ∃ γ : Fin 0 → FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} y₀,
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (k : Fin 0 → H), (List.ofFn k).prod = 1 →
        ∃! φ : FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} y₀ →* H, ∀ j, φ (γ j) = k j) ∧
      ∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E']
        (hE' : Module.finrank ℂ E' = 1) (C' : Type) [TopologicalSpace C'] [ChartedSpace E' C'] [IsManifold 𝓘(ℂ, E') ω C']
        [T2Space C'] [CompactSpace C'] [ConnectedSpace C'] (G : Type) [Group G] [Finite G]
        [MulAction G C'] [FaithfulSMul G C'],
        (∀ g : G, ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E') ω (fun x : C' ↦ g • x)) →
        ∀ f : C' → OnePoint ℂ, ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, ℂ) ω f → b4_IsGaloisCover G f →
        (∀ x, f x ∉ Set.range b → MulAction.stabilizer G x = ⊥) →
        ∀ (j : Fin 0) (c : Path y₀ y₀), FundamentalGroup.fromPath ⟦c⟧ = γ j →
        ∀ (Γ : C(unitInterval, C')) (k : G), (∀ t, f (Γ t) = (c t : OnePoint ℂ)) →
          Γ 1 = k • Γ 0 → ∃ x, f x = b j ∧ b4_IsRotGen E' x k := by
  have : SimplyConnectedSpace (OnePoint ℂ) := RiemannRochTop_sphere_simplyConnected
  have : SimplyConnectedSpace {y : OnePoint ℂ // y ∉ Set.range b} := by
    have hrange : Set.range b = ∅ := by simp
    change IsSimplyConnected (Set.range b)ᶜ
    rw [hrange, Set.compl_empty]
    exact (Homeomorph.Set.univ (OnePoint ℂ)).toHomotopyEquiv.simplyConnectedSpace
  refine ⟨Fin.elim0, by simp, ?_, ?_⟩
  · intro H _ k _
    refine ⟨1, fun j ↦ Fin.elim0 j, ?_⟩
    intro φ _
    ext x
    have hx : x = 1 := Subsingleton.elim _ _
    simp only [hx, map_one]
  · intro E' _ _ hE' C' _ _ _ _ _ _ G _ _ _ _ hG f hf hgal hfree j
    exact Fin.elim0 j

/-- RiemannRochTop: scalar endomorphisms commute with a change of tangent coordinates. -/
lemma RiemannRochTop_scalar_conjugate (hE : Module.finrank ℂ E = 1)
    (A B T : E →L[ℂ] E) (hAB : A.comp B = ContinuousLinearMap.id ℂ E) :
    A.comp (T.comp B) = T := by
  ext v
  change A (T (B v)) = T v
  rw [b4cov_eq_smul hE T (B v), map_smul]
  have hv : A (B v) = v := congrArg (fun L : E →L[ℂ] E ↦ L v) hAB
  rw [hv, b4cov_eq_smul hE T v]

theorem b4c_rotation_chart_independent_aux (hE : Module.finrank ℂ E = 1) (s : C → C)
    (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s) (p : C) (hp : s p = p)
    (φ : OpenPartialHomeomorph C E) (hφ : φ ∈ atlas E C) (hpφ : p ∈ φ.source) :
    b4c_rotation hE s p = (b4cov_lineEquiv hE).symm
      (fderiv ℂ (φ ∘ s ∘ φ.symm) (φ p) (b4cov_lineEquiv hE 1)) := by
  have hφd := mdifferentiable_of_mem_atlas (I := 𝓘(ℂ, E)) hφ
  have hd := (hs p).mdifferentiableAt (by simp)
  have hleft := φ.left_inv hpφ
  have hsd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) s (φ.symm (φ p)) := by
    rw [hleft]
    exact hd
  have hφs : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) φ (s (φ.symm (φ p))) := by
    rw [hleft, hp]
    exact hφd.mdifferentiableAt hpφ
  have hsym := hφd.mdifferentiableAt_symm (φ.map_source hpφ)
  have hchain := mfderiv_comp (φ p) hφs (hsd.comp (φ p) hsym)
  rw [mfderiv_comp (φ p) hsd hsym] at hchain
  simp only [Function.comp_apply, mfderiv_eq_fderiv] at hchain
  have hAB := hφd.comp_symm_deriv (φ.map_source hpφ)
  have hAB' : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) φ p : E →L[ℂ] E).comp
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) φ.symm (φ p)) = ContinuousLinearMap.id ℂ E := by
    convert hAB using 1 <;> rw [hleft]
    rfl
  have hchain' : fderiv ℂ (φ ∘ s ∘ φ.symm) (φ p) =
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) φ p : E →L[ℂ] E).comp
        ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) s p : E →L[ℂ] E).comp
          (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) φ.symm (φ p))) := by
    convert hchain using 1 <;> rw [hleft, hp]
    rfl
  have heq := hchain'.trans (RiemannRochTop_scalar_conjugate hE _ _ _ hAB')
  exact congrArg (fun T : E →L[ℂ] E ↦
    (b4cov_lineEquiv hE).symm (T (b4cov_lineEquiv hE 1))) heq.symm

/-- RiemannRochTop: fixed points of a nonidentity holomorphic map are isolated. -/
lemma RiemannRochTop_fixed_isolated [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1)
    (s : C → C) (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s)
    (hne : s ≠ id) (x : C) (hx : s x = x) : ∀ᶠ z in 𝓝 x, s z = z → z = x := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  have := FiniteDimensional.complete ℂ E
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  have hfr : ∃ᶠ z in 𝓝[≠] x, s z = z := by
    rw [frequently_nhdsWithin_iff]
    exact hcon.mono fun z hz ↦ ⟨(not_imp.1 hz).1, (not_imp.1 hz).2⟩
  set φ := extChartAt 𝓘(ℂ, E) x
  have hfr' := b4cov_frequently_chart (E := E) (E' := E) (id : C → C) continuous_id x hfr
  let T : E → E := fun w ↦ φ (s (φ.symm w)) - w
  have hT : AnalyticAt ℂ T (φ x) := by
    have := b4cov_analyticAt_chart (fun z : C ↦ s z) hs x x (φ x) (mem_extChartAt_target x)
      (by simp only [φ, extChartAt_to_inv, hx]; exact mem_extChartAt_source x)
    exact this.sub analyticAt_id
  have hTz : ∃ᶠ w in 𝓝[≠] (φ x), T w = 0 := by
    refine hfr'.mono fun w ⟨hw, hP⟩ ↦ ?_
    have hP' : s (φ.symm w) = φ.symm w := hP
    simp only [T]
    rw [hP', φ.right_inv hw.1, sub_self]
  have hev := b4cov_eventually_zero_of_frequently hE hT hTz
  have hcont : ContinuousAt (fun z ↦ s z) x := hs.continuous.continuousAt
  have hloc : ∀ᶠ z in 𝓝 x, s z = z := by
    have h1 := (continuousAt_extChartAt x).preimage_mem_nhds hev
    have h2 : ∀ᶠ z in 𝓝 x, s z ∈ φ.source :=
      hcont.preimage_mem_nhds (by rw [hx]; exact extChartAt_source_mem_nhds x)
    filter_upwards [h1, h2, extChartAt_source_mem_nhds (I := 𝓘(ℂ, E)) x] with z hz1 hz2 hz3
    have : φ (s (φ.symm (φ z))) - φ z = 0 := hz1
    rw [φ.left_inv hz3, sub_eq_zero] at this
    exact φ.injOn hz2 hz3 this
  have hall := b4cov_eq_of_eventuallyEq (fun z : C ↦ s z) id hs contMDiff_id x hloc
  exact hne hall

/-- RiemannRochTop: a nonidentity holomorphic self-map of a compact surface has finitely many fixed points. -/
lemma RiemannRochTop_fixed_finite [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (s : C → C)
    (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s) (hne : s ≠ id) :
    {x : C | s x = x}.Finite := by
  have hcl : IsClosed {x : C | s x = x} := isClosed_eq hs.continuous continuous_id
  refine hcl.isCompact.finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
  intro x hx
  have hiso := RiemannRochTop_fixed_isolated hE s hs hne x hx
  rw [Filter.inf_principal_eq_bot]
  exact Filter.mem_inf_of_inter hiso (Filter.mem_principal_self {x}ᶜ) fun z ⟨hz, hzx⟩ hfix ↦
    hzx (hz hfix)

/-- RiemannRochTop: a nonidentity finite-order automorphism has no unit tangent rotation at a fixed point. -/
lemma RiemannRochTop_rotation_ne_one [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (s : C ≃ₜ C)
    (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s) (hne : s ≠ Homeomorph.refl C)
    (n : ℕ) (hn : 0 < n) (hord : s^[n] = id) (p : C) (hp : s p = p) :
    b4c_rotation hE s p ≠ 1 := by
  let e : Equiv.Perm C := s.toEquiv
  have he : e ^ n = 1 := by
    ext x
    exact congrFun hord x
  have hfinite : IsOfFinOrder e := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, he⟩
  have hfin : (Subgroup.zpowers e : Set (Equiv.Perm C)).Finite := by
    rw [← hfinite.powers_eq_zpowers]
    exact hfinite.finite_powers
  letI : Finite (Subgroup.zpowers e) := hfin.to_subtype
  have hG : ∀ g : Subgroup.zpowers e,
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x) := by
    intro g
    obtain ⟨m, hm⟩ := hfinite.mem_powers_iff_mem_zpowers.mpr g.property
    have heq : (fun x : C ↦ g • x) = s^[m] := by
      funext x
      change g.val x = s^[m] x
      rw [← hm]
      rfl
    rw [heq]
    exact hs.iterate m
  let k : Subgroup.zpowers e := ⟨e, Subgroup.mem_zpowers e⟩
  intro hl
  have hk := b4cov_eq_one_of_lam hE hG p k hp hl
  apply hne
  ext x
  exact congrArg (fun g : Subgroup.zpowers e ↦ g.val x) hk

/-- RiemannRochTop: tangent rotations multiply under composition when the inner map fixes the point. -/
lemma RiemannRochTop_rotation_comp (hE : Module.finrank ℂ E = 1) (f g : C → C)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω g) (p : C) (hgp : g p = p) :
    b4c_rotation hE (f ∘ g) p = b4c_rotation hE f p * b4c_rotation hE g p := by
  have hchain : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (f ∘ g) p : E →L[ℂ] E) =
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f p : E →L[ℂ] E).comp
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) g p) := by
    convert mfderiv_comp p ((hf _).mdifferentiableAt (by simp))
      ((hg _).mdifferentiableAt (by simp)) using 1 <;> rw [hgp]
  have hscalar (A B : E →L[ℂ] E) :
      (b4cov_lineEquiv hE).symm ((A.comp B) (b4cov_lineEquiv hE 1)) =
        (b4cov_lineEquiv hE).symm (A (b4cov_lineEquiv hE 1)) *
          (b4cov_lineEquiv hE).symm (B (b4cov_lineEquiv hE 1)) := by
    rw [ContinuousLinearMap.comp_apply, b4cov_eq_smul hE B, map_smul, map_smul]
    simp only [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul, mul_one, one_mul, mul_comm]
  exact (congrArg (fun T : E →L[ℂ] E ↦
    (b4cov_lineEquiv hE).symm (T (b4cov_lineEquiv hE 1))) hchain).trans (hscalar _ _)

/-- RiemannRochTop: the identity map has tangent rotation one. -/
lemma RiemannRochTop_rotation_id (hE : Module.finrank ℂ E = 1) (p : C) :
    b4c_rotation hE id p = 1 := by
  unfold b4c_rotation
  rw [mfderiv_id]
  exact (b4cov_lineEquiv hE).symm_apply_apply 1

/-- RiemannRochTop: tangent rotation of an iterate is a power at a fixed point. -/
lemma RiemannRochTop_rotation_iterate (hE : Module.finrank ℂ E = 1) (f : C → C)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (p : C) (hp : f p = p) (n : ℕ) :
    b4c_rotation hE (f^[n]) p = b4c_rotation hE f p ^ n := by
  induction n with
  | zero => simpa only [Function.iterate_zero, pow_zero] using RiemannRochTop_rotation_id hE p
  | succ n ih =>
    rw [Function.iterate_succ,
      RiemannRochTop_rotation_comp hE (f^[n]) f (hf.iterate n) hf p hp, ih, pow_succ]

/-- RiemannRochTop: periodic maps have root-of-unity tangent rotations at fixed points. -/
lemma RiemannRochTop_rotation_pow (hE : Module.finrank ℂ E = 1) (f : C → C)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (p : C) (hp : f p = p)
    (n : ℕ) (hord : f^[n] = id) : b4c_rotation hE f p ^ n = 1 := by
  rw [← RiemannRochTop_rotation_iterate hE f hf p hp n, hord,
    RiemannRochTop_rotation_id]

/-- RiemannRochTop: periodic maps have unit-norm tangent rotations at fixed points. -/
lemma RiemannRochTop_rotation_norm (hE : Module.finrank ℂ E = 1) (f : C → C)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (p : C) (hp : f p = p)
    (n : ℕ) (hn : 0 < n) (hord : f^[n] = id) : ‖b4c_rotation hE f p‖ = 1 := by
  exact Complex.norm_eq_one_of_pow_eq_one
    (RiemannRochTop_rotation_pow hE f hf p hp n hord) (Nat.ne_of_gt hn)

/-- RiemannRochTop: the inverse of a periodic holomorphic homeomorphism is holomorphic. -/
lemma RiemannRochTop_symm_holomorphic (s : C ≃ₜ C)
    (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s)
    (n : ℕ) (hn : 0 < n) (hord : s^[n] = id) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s.symm := by
  have heq : (s.symm : C → C) = s^[n.pred] := by
    funext p
    apply s.injective
    rw [s.apply_symm_apply]
    have h := congrFun (Function.comp_iterate_pred_of_pos (f := (s : C → C)) hn) p
    rw [hord] at h
    exact h.symm
  rw [heq]
  exact hs.iterate n.pred

/-- RiemannRochTop: inverse maps have inverse tangent rotations at fixed points. -/
lemma RiemannRochTop_rotation_symm (hE : Module.finrank ℂ E = 1) (s : C ≃ₜ C)
    (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s)
    (hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s.symm) (p : C) (hp : s p = p) :
    b4c_rotation hE s.symm p = (b4c_rotation hE s p)⁻¹ := by
  have h := RiemannRochTop_rotation_comp hE s.symm s hi hs p hp
  have heq : (s.symm : C → C) ∘ s = id := funext s.symm_apply_apply
  rw [heq, RiemannRochTop_rotation_id] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- RiemannRochTop: inversion conjugates the tangent rotation of a periodic map. -/
lemma RiemannRochTop_rotation_symm_conj (hE : Module.finrank ℂ E = 1) (s : C ≃ₜ C)
    (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s) (p : C) (hp : s p = p)
    (n : ℕ) (hn : 0 < n) (hord : s^[n] = id) :
    b4c_rotation hE s.symm p = starRingEnd ℂ (b4c_rotation hE s p) := by
  rw [RiemannRochTop_rotation_symm hE s hs
    (RiemannRochTop_symm_holomorphic s hs n hn hord) p hp]
  exact Complex.inv_eq_conj (RiemannRochTop_rotation_norm hE s hs p hp n hn hord)

/-- RiemannRochTop: a unit rotation different from one has local contribution of real part minus one half. -/
lemma RiemannRochTop_local_trace_re (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    (z / (1 - z)).re = -(1 / 2 : ℝ) := by
  have hz0 : z ≠ 0 := by
    intro h
    simpa only [h, norm_zero, zero_ne_one] using hz
  have hsum : z / (1 - z) + starRingEnd ℂ (z / (1 - z)) = -1 := by
    rw [map_div₀, map_sub, map_one, ← Complex.inv_eq_conj hz]
    field_simp [hz0, sub_ne_zero.mpr (Ne.symm hne)]
    <;> ring
  have hr := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.conj_re, Complex.neg_re, Complex.one_re] at hr
  linarith

/-- RiemannRochTop: the support of the local trace contributions is the fixed-point set. -/
lemma RiemannRochTop_local_trace_support [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (s : C ≃ₜ C)
    (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s) (hne : s ≠ Homeomorph.refl C)
    (n : ℕ) (hn : 0 < n) (hord : s^[n] = id) :
    Function.support (fun p : C ↦
      if s p = p then b4c_rotation hE s p / (1 - b4c_rotation hE s p) else 0) =
      {p : C | s p = p} := by
  ext p
  by_cases hp : s p = p
  · have hz : b4c_rotation hE s p ≠ 0 := by
      intro hz
      have hnorm := RiemannRochTop_rotation_norm hE s hs p hp n hn hord
      simpa only [hz, norm_zero, zero_ne_one] using hnorm
    have hden : 1 - b4c_rotation hE s p ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (RiemannRochTop_rotation_ne_one hE s hs hne n hn hord p hp))
    simp only [Function.mem_support, Set.mem_ofPred_eq, hp, ite_true, iff_true]
    exact div_ne_zero hz hden
  · simp only [Function.mem_support, Set.mem_ofPred_eq, hp, ite_false, ne_eq,
      not_true_eq_false]

/-- RiemannRochTop: the real part of the fixed-point expression counts fixed points. -/
lemma RiemannRochTop_fixed_sum_re [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (s : C ≃ₜ C)
    (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s) (hne : s ≠ Homeomorph.refl C)
    (n : ℕ) (hn : 0 < n) (hord : s^[n] = id) :
    (1 + ∑ᶠ p : C,
      if s p = p then b4c_rotation hE s p / (1 - b4c_rotation hE s p) else 0).re =
      1 - ({p : C | s p = p}.ncard : ℝ) / 2 := by
  have hne' : (s : C → C) ≠ id := by
    intro heq
    exact hne (Homeomorph.ext (congrFun heq))
  have hfin := RiemannRochTop_fixed_finite hE s hs hne'
  rw [finsum_eq_sum_of_support_subset_of_finite _
    (RiemannRochTop_local_trace_support hE s hs hne n hn hord).subset hfin]
  rw [Complex.add_re, Complex.one_re, Complex.re_sum,
    Set.ncard_eq_toFinset_card _ hfin]
  have heq : ∀ p ∈ hfin.toFinset,
      (if s p = p then b4c_rotation hE s p / (1 - b4c_rotation hE s p) else 0).re =
        -(1 / 2 : ℝ) := by
    intro p hp
    have hp' : s p = p := hfin.mem_toFinset.mp hp
    rw [if_pos hp']
    exact RiemannRochTop_local_trace_re _
      (RiemannRochTop_rotation_norm hE s hs p hp' n hn hord)
      (RiemannRochTop_rotation_ne_one hE s hs hne n hn hord p hp')
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  ring

/-- RiemannRochTop: the local fixed-point contribution is a simple-pole residue. -/
lemma RiemannRochTop_local_trace_residue (f : ℂ → ℂ) (z : ℂ)
    (hf : AnalyticAt ℂ f z) (hz : f z = z) (hd : deriv f z ≠ 1) :
    residue (fun w ↦ deriv f w / (w - f w)) z = deriv f z / (1 - deriv f z) := by
  have hden : deriv (fun w ↦ w - f w) z = 1 - deriv f z :=
    (hasDerivAt_id z |>.sub hf.differentiableAt.hasDerivAt).deriv
  have hne : deriv (fun w ↦ w - f w) z ≠ 0 := by
    rw [hden, sub_ne_zero]
    exact Ne.symm hd
  have hres := residue_div_of_zero_deriv_ne_zero hf.deriv (analyticAt_id.sub hf)
    (by change z - f z = 0; rw [hz, sub_self]) hne
  change residue (fun w ↦ deriv f w / (w - f w)) z =
    deriv f z / deriv (fun w ↦ w - f w) z at hres
  rw [hden] at hres
  exact hres

/-- RiemannRochTop: pullback reverses composition of holomorphic self-maps. -/
lemma RiemannRochTop_pullback_comp (f g : C → C)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω g) :
    b4c_formPullbackEnd (f ∘ g) (hf.comp hg) =
      (b4c_formPullbackEnd g hg) * (b4c_formPullbackEnd f hf) := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  funext p
  change w.val ⟨f (g p.1), mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (f ∘ g) p.1 p.2⟩ =
    w.val ⟨f (g p.1), mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f (g p.1)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) g p.1 p.2)⟩
  rw [mfderiv_comp p.1 ((hf _).mdifferentiableAt (by simp))
    ((hg _).mdifferentiableAt (by simp))]
  rfl

/-- RiemannRochTop: identity pullback is the identity on holomorphic forms. -/
lemma RiemannRochTop_pullback_id :
    b4c_formPullbackEnd (E := E) (id : C → C) contMDiff_id = 1 := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  funext p
  change w.val ⟨p.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) id p.1 p.2⟩ = w.val p
  rw [mfderiv_id]
  rfl

/-- RiemannRochTop: iterating a map iterates its action on holomorphic forms. -/
lemma RiemannRochTop_pullback_iterate (f : C → C)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (n : ℕ) :
    b4c_formPullbackEnd (f^[n]) (hf.iterate n) = (b4c_formPullbackEnd f hf) ^ n := by
  induction n with
  | zero => exact RiemannRochTop_pullback_id
  | succ n ih =>
    calc
      _ = (b4c_formPullbackEnd f hf) *
          (b4c_formPullbackEnd (f^[n]) (hf.iterate n)) := by
        simpa only [Function.iterate_succ] using
          RiemannRochTop_pullback_comp (f^[n]) f (hf.iterate n) hf
      _ = _ := by rw [ih, pow_succ']

/-- RiemannRochTop: a periodic holomorphic map acts periodically on holomorphic forms. -/
lemma RiemannRochTop_pullback_pow (f : C → C)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (n : ℕ) (hn : f^[n] = id) :
    (b4c_formPullbackEnd f hf) ^ n = 1 := by
  rw [← RiemannRochTop_pullback_iterate]
  simpa only [hn] using (RiemannRochTop_pullback_id (E := E) (C := C))

/-- RiemannRochTop: finite-order pullback on holomorphic forms is semisimple. -/
lemma RiemannRochTop_pullback_semisimple (f : C → C)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (n : ℕ) (hn : 0 < n)
    (hord : f^[n] = id) : (b4c_formPullbackEnd f hf).IsSemisimple := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := (Polynomial.X : Polynomial ℂ) ^ n - 1)
  · simpa only [Polynomial.C_1] using
      (Polynomial.separable_X_pow_sub_C (1 : ℂ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) one_ne_zero).squarefree
  · simp only [map_sub, map_pow, Polynomial.aeval_X, map_one,
      RiemannRochTop_pullback_pow f hf n hord, sub_self]

/-- RiemannRochTop: the trace of an inverse periodic complex endomorphism is the conjugate trace. -/
lemma RiemannRochTop_periodic_trace_inverse {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (f g : Module.End ℂ V) (hgf : g * f = 1)
    (n : ℕ) (hn : 0 < n) (hf : f ^ n = 1) :
    LinearMap.trace ℂ V g = starRingEnd ℂ (LinearMap.trace ℂ V f) := by
  classical
  have hss : f.IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X ^ n - 1)
    · simpa only [Polynomial.C_1] using
        (Polynomial.separable_X_pow_sub_C (1 : ℂ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) one_ne_zero).squarefree
    · simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, hf, sub_self]
  let S : Set V := {v | ∃ μ : ℂ, f v = μ • v}
  have hspan : ⊤ ≤ Submodule.span ℂ S := by
    rw [← hss.iSup_eigenspace_eq_top]
    refine iSup_le fun μ ↦ ?_
    intro v hv
    exact Submodule.subset_span ⟨μ, Module.End.mem_eigenspace_iff.mp hv⟩
  let b := Module.Basis.ofSpan hspan
  letI := FiniteDimensional.fintypeBasisIndex b
  have hb : ∀ i, ∃ μ : ℂ, f (b i) = μ • b i := fun i ↦
    Module.Basis.ofSpan_subset hspan (Set.mem_range_self i)
  choose μ hμ using hb
  have hμpow : ∀ i, μ i ^ n = 1 := by
    intro i
    have hv : f.HasEigenvector (μ i) (b i) :=
      ⟨Module.End.mem_eigenspace_iff.mpr (hμ i), b.ne_zero i⟩
    apply smul_left_injective ℂ (b.ne_zero i)
    simpa only [hf, Module.End.one_apply, one_smul] using (hv.pow_apply n).symm
  have hμnorm : ∀ i, ‖μ i‖ = 1 := fun i ↦
    Complex.norm_eq_one_of_pow_eq_one (hμpow i) (Nat.ne_of_gt hn)
  have hg : ∀ i, g (b i) = starRingEnd ℂ (μ i) • b i := by
    intro i
    have hz : μ i ≠ 0 := by
      intro hz
      simpa only [hz, norm_zero, zero_ne_one] using hμnorm i
    have h := congrArg (fun T : Module.End ℂ V ↦ T (b i)) hgf
    change g (f (b i)) = b i at h
    rw [hμ i, map_smul] at h
    calc
      g (b i) = (μ i)⁻¹ • (μ i • g (b i)) := (inv_smul_smul₀ hz _).symm
      _ = starRingEnd ℂ (μ i) • b i := by rw [h, Complex.inv_eq_conj (hμnorm i)]
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, hg, hμ, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one, map_sum]

/-- RiemannRochTop: inverse pullback has conjugate trace on holomorphic forms. -/
lemma RiemannRochTop_pullback_trace_symm [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (s : C ≃ₜ C)
    (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s)
    (n : ℕ) (hn : 0 < n) (hord : s^[n] = id) :
    LinearMap.trace ℂ (b3_HolForm E C)
      (b4c_formPullbackEnd s.symm (RiemannRochTop_symm_holomorphic s hs n hn hord)) =
      starRingEnd ℂ (LinearMap.trace ℂ (b3_HolForm E C) (b4c_formPullbackEnd s hs)) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  have : Module.Finite ℂ (b3_HolForm E C) := b3Forms_holForm_finiteDimensional hE
  have hi := RiemannRochTop_symm_holomorphic s hs n hn hord
  apply RiemannRochTop_periodic_trace_inverse (b4c_formPullbackEnd s hs)
    (b4c_formPullbackEnd s.symm hi) _ n hn (RiemannRochTop_pullback_pow s hs n hord)
  rw [← RiemannRochTop_pullback_comp s s.symm hs hi]
  have hid : (s : C → C) ∘ s.symm = id := funext s.apply_symm_apply
  simpa only [hid] using (RiemannRochTop_pullback_id (E := E) (C := C))

/-- RiemannRochTop: inversion conjugates the entire fixed-point expression. -/
lemma RiemannRochTop_fixed_sum_symm (hE : Module.finrank ℂ E = 1) (s : C ≃ₜ C)
    (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s)
    (n : ℕ) (hn : 0 < n) (hord : s^[n] = id) :
    (1 + ∑ᶠ p : C, if s.symm p = p then
      b4c_rotation hE s.symm p / (1 - b4c_rotation hE s.symm p) else 0) =
    starRingEnd ℂ (1 + ∑ᶠ p : C, if s p = p then
      b4c_rotation hE s p / (1 - b4c_rotation hE s p) else 0) := by
  rw [map_add, map_one]
  have hsum := (starRingEnd ℂ).toAddMonoidHom.map_finsum_of_injective
    (starRingEnd ℂ).injective (fun p : C ↦ if s p = p then
      b4c_rotation hE s p / (1 - b4c_rotation hE s p) else 0)
  change starRingEnd ℂ (∑ᶠ p : C, if s p = p then
      b4c_rotation hE s p / (1 - b4c_rotation hE s p) else 0) = _ at hsum
  rw [hsum]
  congr 1
  apply finsum_congr
  intro p
  have hfix : s.symm p = p ↔ s p = p := by
    constructor
    · intro h
      simpa only [s.apply_symm_apply] using (congrArg s h).symm
    · intro h
      simpa only [s.symm_apply_apply] using (congrArg s.symm h).symm
  by_cases hp : s p = p
  · rw [if_pos hp, if_pos (hfix.mpr hp),
      RiemannRochTop_rotation_symm_conj hE s hs p hp n hn hord]
    simp only [map_div₀, map_sub, map_one, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
  · rw [if_neg hp, if_neg (mt hfix.mp hp)]
    exact (map_zero (starRingEnd ℂ).toAddMonoidHom).symm

theorem b4c_dz_elliptic_loc_eventuallyEq_one (x : b3_Elliptic) :
    HurwitzPrymRR_loc b3_ellipticModel_finrank b4c_dz_elliptic x =ᶠ[nhds 0]
      (fun _ ↦ (1 : ℂ)) := by
  let e := extChartAt (modelWithCornersSelf ℂ b3_EllipticModel) x
  let L := b4cov_lineEquiv b3_ellipticModel_finrank
  have hxs : x ∈ e.source := mem_extChartAt_source x
  have hxt : e x ∈ e.target := e.map_source hxs
  have hcont : Continuous (fun t : ℂ ↦ e x + L t) := continuous_const.add L.continuous
  have hev : ∀ᶠ t in nhds (0 : ℂ), e x + L t ∈ e.target :=
    hcont.continuousAt.preimage_mem_nhds
      (by simpa [e] using (isOpen_extChartAt_target x).mem_nhds hxt)
  filter_upwards [hev] with t ht
  have hys : e.symm (e x + L t) ∈ e.source := e.map_target ht
  have hys' : e.symm (e x + L t) ∈ (chartAt b3_EllipticModel x).source := by
    rw [← extChartAt_source (I := modelWithCornersSelf ℂ b3_EllipticModel) x]
    exact hys
  have hvec : b4cov_vec x (e.symm (e x + L t)) (L 1) = L 1 := by
    have h := b4cov_vec_triv x (e.symm (e x + L t)) hys (L 1)
    rw [b3A_torus_triv_snd b2_stdF x ⟨e.symm (e x + L t), L 1⟩ hys'] at h
    exact h
  dsimp only [HurwitzPrymRR_loc, b4cov_coef, b4c_dz_elliptic]
  rw [hvec, ContinuousLinearEquiv.symm_apply_apply]

theorem b4c_dz_elliptic_ordForm_eq_zero (x : b3_Elliptic) :
    b4c_ordForm (hE := b3_ellipticModel_finrank) b4c_dz_elliptic x = 0 := by
  unfold b4c_ordForm
  rw [meromorphicOrderAt_congr
    ((b4c_dz_elliptic_loc_eventuallyEq_one x).filter_mono nhdsWithin_le_nhds)]
  rw [meromorphicOrderAt_const]
  simp

theorem b4c_dz_sphere_secInf {w : ℂ} (hw : w ≠ 0) :
    b4c_dz_sphere (b4cov_secInf w) = -1 / w ^ 2 := by
  have hpt : (b4cov_secInf w).proj = ((w⁻¹ : ℂ) : OnePoint ℂ) := by
    change b4cov_chartInf.symm w = _
    rw [b4cov_chartInf_symm, b4cov_sphInv_coe hw]
  have key : ∀ (pt : OnePoint ℂ) (_ : pt = ((w⁻¹ : ℂ) : OnePoint ℂ)) (c : ℂ),
      (trivializationAt ℂ (TangentSpace (modelWithCornersSelf ℂ ℂ))
        (OnePoint.infty : OnePoint ℂ) ⟨pt, c⟩).2 = 1 →
        b4c_dz_sphere ⟨pt, c⟩ = -1 / w ^ 2 := by
    rintro _ rfl c hc
    rw [TangentBundle.trivializationAt_apply] at hc
    simp only [b4cov_chartAt_coe, b4cov_chartAt_infty, modelWithCornersSelf_coe,
      Set.range_id, fderivWithin_univ] at hc
    have hF :
        (⇑(b4cov_chartInf.extend (modelWithCornersSelf ℂ ℂ)) ∘
          ⇑(b4cov_chart0.extend (modelWithCornersSelf ℂ ℂ)).symm) =ᶠ[nhds w⁻¹]
          fun u ↦ u⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds (inv_ne_zero hw)] with u hu
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
        b4cov_chart0_symm, b4cov_chartInf_apply, b4cov_chart0_sphInv hu]
    have hz : (b4cov_chart0.extend (modelWithCornersSelf ℂ ℂ))
        ((w⁻¹ : ℂ) : OnePoint ℂ) = w⁻¹ := by
      simp [OpenPartialHomeomorph.extend_coe, b4cov_chart0_coe]
    rw [hz, hF.fderiv_eq, fderiv_inv] at hc
    change c * -(w⁻¹ ^ 2)⁻¹ = 1 at hc
    simp only [b4c_dz_sphere, OnePoint.coe_ne_infty, ↓reduceIte]
    have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
    field_simp at hc ⊢
    linear_combination -hc
  exact key _ hpt _ (b4cov_triv_secInf w)

theorem b4c_dz_sphere_smul (x : OnePoint ℂ) (a : ℂ)
    (v : TangentSpace (modelWithCornersSelf ℂ ℂ) x) :
    b4c_dz_sphere ⟨x, a • v⟩ = a * b4c_dz_sphere ⟨x, v⟩ := by
  induction x using OnePoint.rec with
  | infty => simp [b4c_dz_sphere]
  | coe z =>
      simp only [b4c_dz_sphere, OnePoint.coe_ne_infty, ↓reduceIte]
      rfl

theorem b4c_dz_sphere_loc_infty_eventuallyEq :
    HurwitzPrymRR_loc (by simp) b4c_dz_sphere (OnePoint.infty : OnePoint ℂ) =ᶠ[nhdsWithin 0 {0}ᶜ]
      (fun w ↦ (b4cov_lineEquiv (by simp : Module.finrank ℂ ℂ = 1) 1) *
        (-1 / (b4cov_lineEquiv (by simp : Module.finrank ℂ ℂ = 1) w) ^ 2)) := by
  let L := b4cov_lineEquiv (by simp : Module.finrank ℂ ℂ = 1)
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : w ≠ 0 := hw
  have hLw : L w ≠ 0 := by simpa using L.injective.ne hw0
  have hpoint :
      (extChartAt (modelWithCornersSelf ℂ ℂ) (OnePoint.infty : OnePoint ℂ)).symm
        ((extChartAt (modelWithCornersSelf ℂ ℂ) (OnePoint.infty : OnePoint ℂ))
          OnePoint.infty + L w) = b4cov_chartInf.symm (L w) := by
    change b4cov_chartInf.symm (b4cov_chartInf OnePoint.infty + L w) = _
    rw [b4cov_chartInf_apply, b4cov_sphInv_infty, b4cov_chart0_coe]
    simp
  have hsrc : b4cov_chartInf.symm (L w) ∈
      (extChartAt (modelWithCornersSelf ℂ ℂ) (OnePoint.infty : OnePoint ℂ)).source := by
    rw [extChartAt_source, b4cov_chartAt_infty]
    exact b4cov_chartInf_symm_mem (L w)
  have hc : L 1 • b4cov_vec OnePoint.infty (b4cov_chartInf.symm (L w)) 1 =
      b4cov_vec OnePoint.infty (b4cov_chartInf.symm (L w)) (L 1) := by
    rw [← b4cov_vec_smul OnePoint.infty _ hsrc]
    congr 1
    simp [smul_eq_mul]
  simp only [HurwitzPrymRR_loc, b4cov_coef]
  rw [hpoint]
  rw [← hc]
  rw [b4c_dz_sphere_smul]
  change L 1 * b4c_dz_sphere (b4cov_secInf (L w)) = _
  rw [b4c_dz_sphere_secInf hLw]

theorem b4c_dz_sphere_loc_coe_eventuallyEq (z : ℂ) :
    HurwitzPrymRR_loc (by simp) b4c_dz_sphere (z : OnePoint ℂ) =ᶠ[nhds 0]
      (fun _ ↦ b4cov_lineEquiv (by simp : Module.finrank ℂ ℂ = 1) 1) := by
  let e := extChartAt (modelWithCornersSelf ℂ ℂ) (z : OnePoint ℂ)
  let L := b4cov_lineEquiv (by simp : Module.finrank ℂ ℂ = 1)
  have hxs : (z : OnePoint ℂ) ∈ e.source := mem_extChartAt_source _
  have hxt : e (z : OnePoint ℂ) ∈ e.target := e.map_source hxs
  have hcont : Continuous (fun t : ℂ ↦ e (z : OnePoint ℂ) + L t) :=
    continuous_const.add L.continuous
  have hev : ∀ᶠ t in nhds (0 : ℂ), e (z : OnePoint ℂ) + L t ∈ e.target :=
    hcont.continuousAt.preimage_mem_nhds
      (by simpa [e] using (isOpen_extChartAt_target (z : OnePoint ℂ)).mem_nhds hxt)
  filter_upwards [hev] with t ht
  let y := e.symm (e (z : OnePoint ℂ) + L t)
  have hys : y ∈ e.source := e.map_target ht
  have hycoe : ∃ u : ℂ, y = (u : OnePoint ℂ) := by
    rw [extChartAt_source, b4cov_chartAt_coe, b4cov_chart0_source] at hys
    obtain ⟨u, hu⟩ := hys
    exact ⟨u, hu.symm⟩
  have htriv :
      (trivializationAt ℂ (TangentSpace (modelWithCornersSelf ℂ ℂ))
        (z : OnePoint ℂ) ⟨y, L 1⟩).2 = L 1 := by
    obtain ⟨u, hu⟩ := hycoe
    rw [hu]
    rw [TangentBundle.trivializationAt_apply]
    simp only [b4cov_chartAt_coe, modelWithCornersSelf_coe, Set.range_id,
      fderivWithin_univ]
    have hid :
        ⇑(b4cov_chart0.extend (modelWithCornersSelf ℂ ℂ)) ∘
          ⇑(b4cov_chart0.extend (modelWithCornersSelf ℂ ℂ)).symm = id := by
      funext w
      simp [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        b4cov_chart0_symm, b4cov_chart0_coe]
    rw [hid, fderiv_id]
    rfl
  have hvec : b4cov_vec (z : OnePoint ℂ) y (L 1) = L 1 := by
    have h := b4cov_vec_triv (z : OnePoint ℂ) y hys (L 1)
    rw [htriv] at h
    exact h
  dsimp only [HurwitzPrymRR_loc, b4cov_coef]
  rw [hvec]
  obtain ⟨u, hu⟩ := hycoe
  change b4c_dz_sphere ⟨y, L 1⟩ = L 1
  rw [hu]
  simp [b4c_dz_sphere]

theorem b4c_dz_sphere_ordForm_coe (z : ℂ) :
    b4c_ordForm (hE := by simp) b4c_dz_sphere (z : OnePoint ℂ) = 0 := by
  unfold b4c_ordForm
  rw [meromorphicOrderAt_congr
    ((b4c_dz_sphere_loc_coe_eventuallyEq z).filter_mono nhdsWithin_le_nhds)]
  rw [meromorphicOrderAt_const]
  simp [b4cov_lineEquiv_one_ne_zero]

theorem b4c_dz_sphere_ordForm_infty :
    b4c_ordForm (hE := by simp) b4c_dz_sphere (OnePoint.infty : OnePoint ℂ) = -2 := by
  let L := b4cov_lineEquiv (by simp : Module.finrank ℂ ℂ = 1)
  let c := L 1
  have hc : c ≠ 0 := by
    dsimp [c]
    simpa using L.injective.ne one_ne_zero
  have hev : (fun w : ℂ ↦ L 1 * (-1 / (L w) ^ 2)) =ᶠ[nhdsWithin 0 {0}ᶜ]
      (fun w ↦ (-c⁻¹) * w ^ (-2 : ℤ)) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : w ≠ 0 := hw
    have hL : L w = w * c := by
      dsimp [c]
      calc
        L w = L (w • (1 : ℂ)) := by simp
        _ = w • L 1 := map_smul L w 1
        _ = w * L 1 := by rfl
    rw [hL]
    dsimp [c]
    field_simp
  unfold b4c_ordForm
  rw [meromorphicOrderAt_congr b4c_dz_sphere_loc_infty_eventuallyEq]
  rw [meromorphicOrderAt_congr hev]
  change (meromorphicOrderAt ((-c⁻¹) • (fun w : ℂ ↦ w ^ (-2 : ℤ))) 0).untop₀ = -2
  rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt]
  · rw [show (fun w : ℂ ↦ w ^ (-2 : ℤ)) = (fun w : ℂ ↦ w - 0) ^ (-2 : ℤ) by
      funext w
      simp]
    rw [meromorphicOrderAt_zpow_id_sub_const]
    rfl
  · simp [hc]

theorem b4c_sphere_dz_aux : b4c_divForm (hE := by simp) b4c_dz_sphere =
    -2 • Finsupp.single OnePoint.infty 1 ∧
      b4c_deg (b4c_divForm (hE := by simp) b4c_dz_sphere) = -2 := by
  have hsupp : (Function.support
      (b4c_ordForm (hE := by simp) b4c_dz_sphere)).Finite := by
    refine Set.Finite.subset (Set.finite_singleton (OnePoint.infty : OnePoint ℂ)) ?_
    intro x hx
    induction x using OnePoint.rec with
    | infty => simp
    | coe z =>
        exfalso
        exact hx (b4c_dz_sphere_ordForm_coe z)
  have hd : b4c_divForm (hE := by simp) b4c_dz_sphere =
      -2 • Finsupp.single OnePoint.infty 1 := by
    unfold b4c_divForm
    rw [dif_pos hsupp]
    ext x
    induction x using OnePoint.rec with
    | infty => simp [b4c_dz_sphere_ordForm_infty]
    | coe z => simp [b4c_dz_sphere_ordForm_coe]
  refine ⟨hd, ?_⟩
  rw [hd]
  unfold b4c_deg
  rw [Finsupp.sum_smul_index (by simp)]
  simp
theorem b4c_elliptic_dz_aux :
    b4c_divForm (hE := b3_ellipticModel_finrank) b4c_dz_elliptic = 0 := by
  unfold b4c_divForm
  split_ifs with h
  · ext x
    simp [b4c_dz_elliptic_ordForm_eq_zero]
  · rfl
theorem b4c_dz_sphere_mem_aux : b4c_IsMeroForm (E := ℂ) (C := OnePoint ℂ) (by simp) b4c_dz_sphere := by
  refine ⟨?_, ?_⟩
  · intro x a v w
    induction x using OnePoint.rec with
    | infty => simp [b4c_dz_sphere]
    | coe z =>
        simp only [b4c_dz_sphere, OnePoint.coe_ne_infty, ↓reduceIte]
        rfl
  · intro x
    induction x using OnePoint.rec with
    | infty =>
        let L := b4cov_lineEquiv (by simp : Module.finrank ℂ ℂ = 1)
        have hm : MeromorphicAt (fun w : ℂ ↦ L 1 * (-1 / (L w) ^ 2)) 0 := by
          have hL : MeromorphicAt (fun w : ℂ ↦ L w) 0 :=
            (L.toContinuousLinearMap.analyticAt 0).meromorphicAt
          exact (MeromorphicAt.const (L 1) 0).mul
            ((MeromorphicAt.const (-1) 0).div (hL.pow 2))
        exact hm.congr b4c_dz_sphere_loc_infty_eventuallyEq.symm
    | coe z =>
        exact (MeromorphicAt.const
          (b4cov_lineEquiv (by simp : Module.finrank ℂ ℂ = 1) 1) 0).congr
            ((b4c_dz_sphere_loc_coe_eventuallyEq z).filter_mono nhdsWithin_le_nhds).symm

theorem b4c_dz_elliptic_mem_aux : b4c_IsMeroForm b3_ellipticModel_finrank b4c_dz_elliptic := by
  refine ⟨?_, ?_⟩
  · intro x a v w
    change b3A_invForm b2_stdF (b4cov_lineEquiv b3_ellipticModel_finrank).symm
      ⟨x, a • v + w⟩ = _
    exact (b3A_invForm_mem b2_stdF
      (b4cov_lineEquiv b3_ellipticModel_finrank).symm).2 x a v w
  · intro x
    exact (MeromorphicAt.const 1 0).congr
      ((b4c_dz_elliptic_loc_eventuallyEq_one x).filter_mono nhdsWithin_le_nhds).symm

theorem b4c_dbar_mem_aux (u : b4c_SmoothFun E C) :
    b4c_dbar E C u ∈ b4c_Smooth01 E C := by
  refine ⟨RiemannRochAna_dbar_smooth u, ?_⟩
  intro x a v w
  exact RiemannRochAna_antilinear (E := E)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (u : C → ℂ) x) a v w

theorem b4c_dbar_image_eq_aux (hE : Module.finrank ℂ E = 1) :
    (Submodule.span ℂ (b4c_dbar E C '' (b4c_SmoothFun E C : Set (C → ℂ))) :
      Set (TangentBundle 𝓘(ℂ, E) C → ℂ)) =
      b4c_dbar E C '' (b4c_SmoothFun E C : Set (C → ℂ)) := by
  have hr : b4c_dbar E C '' (b4c_SmoothFun E C : Set (C → ℂ)) =
      (LinearMap.range (RiemannRochAna_dbarLinear (E := E) (C := C)) : Set _) := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.property, rfl⟩
  rw [hr, Submodule.span_eq]

theorem b4c_dbar_holomorphic_aux (u : C → ℂ) (hu : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u) :
    b4c_dbar E C u = 0 := by
  funext p
  let du : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u p.1
  change (du p.2 + Complex.I * du (Complex.I • (show E from p.2))) / 2 = 0
  have h : du (Complex.I • (show E from p.2)) = Complex.I * du p.2 :=
    RiemannRochAna_real_derivative_smul u hu p.1 Complex.I p.2
  rw [h]
  simp only [← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, zero_div]

section RiemannRochAnaDolbeault

open ContinuousAlternatingMap

attribute [local instance] b3Forms_isManifold_real
set_option backward.isDefEq.respectTransparency false

/-- RiemannRochAna: the exterior differential of a smooth real function evaluates as its manifold derivative. -/
theorem RiemannRochAna_d_fun_apply (g : C → ℝ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g) (x : C) (v : E) :
    b3Forms_d (b3Forms_fun (E := E) g) x (fun _ ↦ v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x v := by
  rw [b3Forms_d_fun, mfderiv_eq_fderiv_comp_chartAt_symm
    (hg.mdifferentiable (by simp) x)]
  rfl
/-- RiemannRochAna: the real part of the Dolbeault differential is half an exact plus a coexact form. -/
theorem RiemannRochAna_dbar_re (u : b4c_SmoothFun E C) (x : C) (v : E) :
    (b4c_dbar E C u ⟨x, v⟩).re =
      (1 / 2 : ℝ) * (b3Forms_d (b3Forms_fun (E := E) (fun x ↦ ((u : C → ℂ) x).re)) x (fun _ ↦ v) +
        b3Forms_star (b3Forms_d (b3Forms_fun (E := E) (fun x ↦ ((u : C → ℂ) x).im))) x (fun _ ↦ v)) := by
  have hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x ↦ ((u : C → ℂ) x).re) := Complex.reCLM.contMDiff.comp u.property
  have hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x ↦ ((u : C → ℂ) x).im) := Complex.imCLM.contMDiff.comp u.property
  rw [RiemannRochAna_d_fun_apply _ hr, b3Forms_star, b3Forms_starPt_apply,
    RiemannRochAna_d_fun_apply _ hi]
  have hdu := u.property.mdifferentiable (by simp)
  have hre := mfderiv_comp x Complex.reCLM.mdifferentiableAt (hdu x)
  have him := mfderiv_comp x Complex.imCLM.mdifferentiableAt (hdu x)
  rw [ContinuousLinearMap.mfderiv_eq] at hre him
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x ↦ ((u : C → ℂ) x).re) x = _ at hre
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x ↦ ((u : C → ℂ) x).im) x = _ at him
  rw [hre, him]
  let du : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (u : C → ℂ) x
  change ((du v + Complex.I * du (Complex.I • v)) / 2).re =
    (1 / 2 : ℝ) * ((du v).re + -(du (Complex.I • v)).im)
  simp [Complex.mul_re]
  ring
section
variable [FiniteDimensional ℂ E] [T2Space C] [CompactSpace C]
  [MeasurableSpace E] [BorelSpace E] [hE1 : Fact (Module.finrank ℂ E = 1)]
/-- RiemannRochAna: a conjugate holomorphic form in the Dolbeault image vanishes. -/
theorem RiemannRochAna_conj_hol_dbar_eq_zero (θ : b3_HolForm E C)
    (u : b4c_SmoothFun E C) (hu : b4c_dbar E C u = fun p ↦ star (θ.1 p)) : θ = 0 := by
  have hr : b3Forms_IsSmooth (b3Forms_fun (E := E) (fun x ↦ ((u : C → ℂ) x).re)) := b3Forms_isSmooth_fun (Complex.reCLM.contMDiff.comp u.property)
  have hi : b3Forms_IsSmooth (b3Forms_fun (E := E) (fun x ↦ ((u : C → ℂ) x).im)) := b3Forms_isSmooth_fun (Complex.imCLM.contMDiff.comp u.property)
  let a : b3Rest_SF E C := b3Rest_SF.mk (b3Forms_reForm θ) (b3Forms_isSmooth_reForm θ)
  have ha : a = (1 / 2 : ℝ) • (b3Rest_dSF hr + b3Rest_sdSF hi) := by
    apply b3Rest_SF.ext
    ext x v
    have hv : v = fun _ ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hv]
    change b3Forms_reForm θ x (fun _ ↦ v 0) = _
    rw [b3Forms_reForm_apply]
    have h := RiemannRochAna_dbar_re u x (v 0)
    rw [hu] at h
    simpa only [Complex.star_def, Complex.conj_re, b3Rest_SF.form_smul,
      b3Rest_SF.form_add, b3Rest_dSF, b3Rest_sdSF, b3Rest_SF.form_mk,
      Pi.smul_apply, Pi.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply, smul_eq_mul, Complex.reCLM_apply,
      Complex.imCLM_apply, Function.comp_apply] using h
  have hd : ((b3Rest_dSF hr : b3Rest_SF E C) : b3Rest_L2 E C) ∈ b3Rest_Ex E C :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨_, hr⟩, rfl⟩)
  have hs : ((b3Rest_sdSF hi : b3Rest_SF E C) : b3Rest_L2 E C) ∈ b3Rest_Co E C :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨_, hi⟩, rfl⟩)
  have hamem : RiemannRochAna_holRealL2 θ ∈ b3Rest_Ex E C ⊔ b3Rest_Co E C := by
    change (a : b3Rest_L2 E C) ∈ _
    rw [ha, UniformSpace.Completion.coe_smul, UniformSpace.Completion.coe_add]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.mem_sup_left hd) (Submodule.mem_sup_right hs))
  apply RiemannRochAna_hilbert_quotient_injective
  rw [_root_.map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hamem
end
/-- RiemannRochAna: conjugation sends holomorphic forms to smooth forms of type `(0,1)`. -/
theorem RiemannRochAna_conj_hol_mem (θ : b3_HolForm E C) :
    (fun p ↦ star (θ.1 p)) ∈ b4c_Smooth01 E C := by
  let : ChartedSpace (E × E) (TangentBundle 𝓘(ℂ, E) C) :=
    inferInstanceAs (ChartedSpace (ModelProd E E) (TangentBundle 𝓘(ℂ, E) C))
  constructor
  · have hθ : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, ℂ) ∞ θ.1 := by
      intro p
      have h := θ.2.1 p
      simp only [ModelWithCorners.tangent, ← modelWithCornersSelf_prod] at h ⊢
      exact (b3A_contMDiffWithinAt_real h).of_le (by simp)
    exact Complex.conjCLE.contDiff.contMDiff.comp hθ
  · intro x a v w
    simpa only [star_add, star_mul, mul_comm] using congrArg star (θ.2.2 x a v w)
/-- RiemannRochAna: conjugating holomorphic forms gives a real linear map to smooth `(0,1)` forms. -/
def RiemannRochAna_conjHol : b3_HolForm E C →ₗ[ℝ] b4c_Smooth01 E C where
  toFun θ := ⟨fun p ↦ star (θ.1 p), RiemannRochAna_conj_hol_mem θ⟩
  map_add' θ η := by
    apply Subtype.ext
    funext p
    exact star_add _ _
  map_smul' r θ := by
    apply Subtype.ext
    funext p
    change star (r • θ.1 p) = r • star (θ.1 p)
    exact star_smul r (θ.1 p)
/-- RiemannRochAna: the real linear map from conjugate holomorphic forms to Dolbeault classes. -/
def RiemannRochAna_holDolbeault : b3_HolForm E C →ₗ[ℝ] b4c_Dolbeault01 E C :=
  (((Submodule.span ℂ (b4c_dbar E C '' (b4c_SmoothFun E C : Set (C → ℂ)))).comap
    (b4c_Smooth01 E C).subtype).mkQ.restrictScalars ℝ).comp RiemannRochAna_conjHol

/-- RiemannRochAna: distinct holomorphic forms give distinct Dolbeault classes after conjugation. -/
theorem RiemannRochAna_holDolbeault_injective [T2Space C] [CompactSpace C]
    (hE : Module.finrank ℂ E = 1) :
    Function.Injective (RiemannRochAna_holDolbeault (E := E) (C := C)) := by
  letI : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : Fact (Module.finrank ℂ E = 1) := ⟨hE⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro θ hθ
  have hm := (Submodule.Quotient.mk_eq_zero _).mp hθ
  change (fun p ↦ star (θ.1 p)) ∈ Submodule.span ℂ
    (b4c_dbar E C '' (b4c_SmoothFun E C : Set (C → ℂ))) at hm
  rw [← SetLike.mem_coe, b4c_dbar_image_eq_aux hE] at hm
  obtain ⟨u, hu, he⟩ := hm
  exact RiemannRochAna_conj_hol_dbar_eq_zero θ ⟨u, hu⟩ he
section
variable [FiniteDimensional ℂ E]
/-- RiemannRochAna: evaluation at zero in a fibre of a `(0,1)` form vanishes. -/
theorem RiemannRochAna_zero_fibre (β : b4c_Smooth01 E C) (x : C) : β.1 ⟨x, 0⟩ = 0 := by
  have h := β.2.2 x 1 0 0
  simp only [one_smul, add_zero, star_one, one_mul] at h
  linear_combination -h
/-- RiemannRochAna: the real part of a `(0,1)` form is a real continuous linear functional on each fibre. -/
def RiemannRochAna_re01CLM (β : b4c_Smooth01 E C) (x : C) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (β.1 ⟨x, v⟩).re
      map_add' := fun v w ↦ by
        have h := β.2.2 x 1 v w
        simp only [one_smul, star_one, one_mul] at h
        exact congrArg Complex.re h |>.trans (Complex.add_re _ _)
      map_smul' := fun r v ↦ by
        have h := β.2.2 x (r : ℂ) v 0
        simp only [add_zero, RiemannRochAna_zero_fibre, Complex.star_def,
          Complex.conj_ofReal] at h
        have h' := congrArg Complex.re h
        simpa using h' }
/-- RiemannRochAna: the real differential form underlying a smooth `(0,1)` form. -/
def RiemannRochAna_re01 (β : b4c_Smooth01 E C) : C → E [⋀^Fin 1]→L[ℝ] ℝ :=
  fun x ↦ ofSubsingleton ℝ E ℝ (0 : Fin 1) (RiemannRochAna_re01CLM β x)
/-- RiemannRochAna: the real part in local coordinates evaluates the tangent-bundle function. -/
theorem RiemannRochAna_loc_re01 (β : b4c_Smooth01 E C) {x : C} {u : E}
    (hu : u ∈ (chartAt E x).target) (v : E) :
    b3Forms_loc (RiemannRochAna_re01 β) x u (fun _ ↦ v) =
      (β.1 (b3Forms_chartVec x v u)).re := by
  simp only [b3Forms_loc, compContinuousLinearMap_apply]
  rw [b3Forms_fderiv_tr_real (b3Forms_mem_trDom_self hu)]
  rfl
/-- RiemannRochAna: taking the real part of a `(0,1)` form preserves smoothness. -/
theorem RiemannRochAna_re01_smooth (β : b4c_Smooth01 E C) :
    b3Forms_IsSmooth (RiemannRochAna_re01 β) := by
  let : ChartedSpace (E × E) (TangentBundle 𝓘(ℂ, E) C) :=
    inferInstanceAs (ChartedSpace (ModelProd E E) (TangentBundle 𝓘(ℂ, E) C))
  intro x
  refine b3Forms_contDiffOn_of_apply fun v ↦ ?_
  have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (b3Forms_chartVec x v) (chartAt E x).target := by
    intro u hu
    have h := b3Forms_contMDiffOn_chartVec x v u hu
    simp only [ModelWithCorners.tangent, ← modelWithCornersSelf_prod] at h ⊢
    exact (b3A_contMDiffWithinAt_real h).of_le (by simp)
  have h := β.2.1.comp_contMDiffOn hc
  have hr := Complex.reCLM.contDiff.comp_contDiffOn h.contDiffOn
  exact hr.congr fun u hu ↦ RiemannRochAna_loc_re01 β hu v
end

section
variable [FiniteDimensional ℂ E] [T2Space C] [CompactSpace C]
  [MeasurableSpace E] [BorelSpace E] [hE1 : Fact (Module.finrank ℂ E = 1)]
/-- RiemannRochAna: taking real parts as a linear map into the Hilbert space. -/
def RiemannRochAna_re01L2 : b4c_Smooth01 E C →ₗ[ℝ] b3Rest_L2 E C where
  toFun β := (b3Rest_SF.mk (RiemannRochAna_re01 β) (RiemannRochAna_re01_smooth β) : b3Rest_L2 E C)
  map_add' β γ := by
    rw [← UniformSpace.Completion.coe_add]
    apply congrArg (fun a : b3Rest_SF E C ↦ (a : b3Rest_L2 E C))
    apply b3Rest_SF.ext
    ext x v
    exact Complex.add_re _ _
  map_smul' r β := by
    rw [← UniformSpace.Completion.coe_smul]
    apply congrArg (fun a : b3Rest_SF E C ↦ (a : b3Rest_L2 E C))
    apply b3Rest_SF.ext
    ext x v
    change (r • β.1 ⟨x, v 0⟩).re = r * (β.1 ⟨x, v 0⟩).re
    simp
/-- RiemannRochAna: the real part of a Dolbeault boundary is a sum of exact and coexact forms. -/
theorem RiemannRochAna_re01_dbar_mem (u : b4c_SmoothFun E C) :
    RiemannRochAna_re01L2 ⟨b4c_dbar E C u, b4c_dbar_mem_aux u⟩ ∈
      b3Rest_Ex E C ⊔ b3Rest_Co E C := by
  have hr : b3Forms_IsSmooth (b3Forms_fun (E := E) (fun x ↦ ((u : C → ℂ) x).re)) :=
    b3Forms_isSmooth_fun (Complex.reCLM.contMDiff.comp u.property)
  have hi : b3Forms_IsSmooth (b3Forms_fun (E := E) (fun x ↦ ((u : C → ℂ) x).im)) :=
    b3Forms_isSmooth_fun (Complex.imCLM.contMDiff.comp u.property)
  let a : b3Rest_SF E C := b3Rest_SF.mk
    (RiemannRochAna_re01 ⟨b4c_dbar E C u, b4c_dbar_mem_aux u⟩)
    (RiemannRochAna_re01_smooth _)
  have ha : a = (1 / 2 : ℝ) • (b3Rest_dSF hr + b3Rest_sdSF hi) := by
    apply b3Rest_SF.ext
    ext x v
    have hv : v = fun _ ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hv]
    exact RiemannRochAna_dbar_re u x (v 0)
  change (a : b3Rest_L2 E C) ∈ _
  rw [ha, UniformSpace.Completion.coe_smul, UniformSpace.Completion.coe_add]
  apply Submodule.smul_mem
  apply Submodule.add_mem
  · apply Submodule.mem_sup_left
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨_, hr⟩, rfl⟩)
  · apply Submodule.mem_sup_right
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨_, hi⟩, rfl⟩)
/-- RiemannRochAna: the Hilbert class of the real part annihilates Dolbeault boundaries. -/
theorem RiemannRochAna_dolbeault_le_ker :
    ((Submodule.span ℂ (b4c_dbar E C '' (b4c_SmoothFun E C : Set (C → ℂ)))).comap
      (b4c_Smooth01 E C).subtype).restrictScalars ℝ ≤
      LinearMap.ker (((b3Rest_Ex E C ⊔ b3Rest_Co E C).mkQ).comp
        (RiemannRochAna_re01L2 (E := E) (C := C))) := by
  intro β hβ
  change β.1 ∈ Submodule.span ℂ
    (b4c_dbar E C '' (b4c_SmoothFun E C : Set (C → ℂ))) at hβ
  rw [← SetLike.mem_coe, b4c_dbar_image_eq_aux hE1.out] at hβ
  obtain ⟨u, hu, he⟩ := hβ
  have hb : β = ⟨b4c_dbar E C u, b4c_dbar_mem_aux ⟨u, hu⟩⟩ := Subtype.ext he.symm
  rw [hb]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (RiemannRochAna_re01_dbar_mem ⟨u, hu⟩)
/-- RiemannRochAna: the comparison from smooth Dolbeault classes to the Hilbert quotient. -/
def RiemannRochAna_dolbeaultToHilbert : b4c_Dolbeault01 E C →ₗ[ℝ]
    b3Rest_L2 E C ⧸ (b3Rest_Ex E C ⊔ b3Rest_Co E C) :=
  let P := (Submodule.span ℂ
    (b4c_dbar E C '' (b4c_SmoothFun E C : Set (C → ℂ)))).comap (b4c_Smooth01 E C).subtype
  ((P.restrictScalars ℝ).liftQ
    (((b3Rest_Ex E C ⊔ b3Rest_Co E C).mkQ).comp RiemannRochAna_re01L2)
    RiemannRochAna_dolbeault_le_ker).comp
      (Submodule.Quotient.restrictScalarsEquiv ℝ P).symm.toLinearMap
/-- RiemannRochAna: the Hilbert comparison takes conjugate holomorphic forms to their real parts. -/
theorem RiemannRochAna_dolbeaultToHilbert_hol (θ : b3_HolForm E C) :
    RiemannRochAna_dolbeaultToHilbert (RiemannRochAna_holDolbeault θ) =
      (b3Rest_Ex E C ⊔ b3Rest_Co E C).mkQ (RiemannRochAna_holRealL2 θ) := by
  change (b3Rest_Ex E C ⊔ b3Rest_Co E C).mkQ
    (RiemannRochAna_re01L2 (RiemannRochAna_conjHol θ)) = _
  congr 1
/-- RiemannRochAna: every Hilbert quotient class comes from a smooth Dolbeault class. -/
theorem RiemannRochAna_dolbeaultToHilbert_surjective :
    Function.Surjective (RiemannRochAna_dolbeaultToHilbert (E := E) (C := C)) := by
  intro q
  obtain ⟨θ, hθ⟩ := RiemannRochAna_hilbert_quotient_surjective q
  exact ⟨RiemannRochAna_holDolbeault θ, (RiemannRochAna_dolbeaultToHilbert_hol θ).trans hθ⟩

end

/-- RiemannRochAna: a smooth function annihilated by the Dolbeault operator is complex differentiable. -/
theorem RiemannRochAna_mdifferentiable_of_dbar_eq_zero (u : b4c_SmoothFun E C)
    (hu : b4c_dbar E C u = 0) : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (u : C → ℂ) := by
  intro x
  let g : E → ℂ := (u : C → ℂ) ∘ (chartAt E x).symm
  have hd : DifferentiableAt ℝ g (chartAt E x x) :=
    differentiableAt_comp_chartAt_symm (by simp) (u.property x)
  have hm := mfderiv_eq_fderiv_comp_chartAt_symm
    (u.property.mdifferentiable (by simp) x)
  have ha : antiLinearPart (fderiv ℝ g (chartAt E x x)) = 0 := by
    ext v
    have h := congrFun hu ⟨x, v⟩
    let du : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (u : C → ℂ) x
    change (du v + Complex.I * du (Complex.I • v)) / 2 = 0 at h
    dsimp only [du] at h
    rw [hm] at h
    simpa only [antiLinearPart_apply, _root_.zero_apply, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_one, Complex.ofReal_ofNat, div_eq_mul_inv, mul_comm, g] using h
  obtain ⟨L, hL⟩ := exists_restrictScalars_eq_of_antiLinearPart_eq_zero _ ha
  have hc := (hasFDerivAt_of_restrictScalars ℝ hd.hasFDerivAt hL).differentiableAt
  rw [mdifferentiableAt_iff]
  refine ⟨u.property.continuous.continuousAt, ?_⟩
  simpa only [mfld_simps] using hc.differentiableWithinAt (s := Set.univ)

/-- RiemannRochAna: a smooth function annihilated by the Dolbeault operator is holomorphic. -/
theorem RiemannRochAna_holomorphic_of_dbar_eq_zero (hE : Module.finrank ℂ E = 1)
    (u : b4c_SmoothFun E C) (hu : b4c_dbar E C u = 0) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (u : C → ℂ) := by
  have hd := RiemannRochAna_mdifferentiable_of_dbar_eq_zero u hu
  intro x
  let e := chartAt E x
  let φ := b4cov_lineEquiv hE
  have hg : DifferentiableOn ℂ ((u : C → ℂ) ∘ e.symm) e.target :=
    (hd.comp_mdifferentiableOn ((contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (n := ω) (x := x)).mdifferentiableOn (by simp))).differentiableOn
  have hg' : DifferentiableOn ℂ (((u : C → ℂ) ∘ e.symm) ∘ φ) (φ ⁻¹' e.target) :=
    hg.comp φ.differentiableOn (fun _ hz ↦ hz)
  have hn : φ ⁻¹' e.target ∈ 𝓝 (φ.symm (e x)) :=
    (e.open_target.preimage φ.continuous).mem_nhds (by simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using mem_chart_target E x)
  have ha := (hg'.analyticAt hn).comp (φ.symm.toContinuousLinearMap.analyticAt (e x))
  have he : (((u : C → ℂ) ∘ e.symm) ∘ φ) ∘ φ.symm = (u : C → ℂ) ∘ e.symm := by
    funext z
    simp
  rw [he] at ha
  rw [contMDiffAt_iff]
  refine ⟨u.property.continuous.continuousAt, ?_⟩
  simpa only [mfld_simps] using ha.contDiffAt.contDiffWithinAt (s := Set.univ)

/-- RiemannRochAna: the smooth kernel of the Dolbeault operator consists of constant functions on a compact connected surface. -/
theorem RiemannRochAna_dbar_eq_zero_iff_const [CompactSpace C] [ConnectedSpace C]
    (u : b4c_SmoothFun E C) :
    b4c_dbar E C u = 0 ↔ ∃ a : ℂ, (u : C → ℂ) = Function.const C a := by
  constructor
  · intro hu
    exact (RiemannRochAna_mdifferentiable_of_dbar_eq_zero u hu).exists_eq_const_of_compactSpace
  · rintro ⟨a, ha⟩
    rw [ha]
    exact b4c_dbar_holomorphic_aux _ contMDiff_const

section
variable [FiniteDimensional ℂ E]
/-- RiemannRochAna: the real part of a conjugate-linear form determines its imaginary part. -/
theorem RiemannRochAna_re01_I (β : b4c_Smooth01 E C) (x : C) (v : E) :
    RiemannRochAna_re01 β x (fun _ ↦ Complex.I • v) = (β.1 ⟨x, v⟩).im := by
  have h := β.2.2 x Complex.I v 0
  simp only [add_zero, RiemannRochAna_zero_fibre, Complex.star_def, Complex.conj_I] at h
  have hh := congrArg Complex.re h
  change (β.1 ⟨x, Complex.I • v⟩).re = _
  simpa using hh
/-- RiemannRochAna: the real-part map on smooth `(0,1)` forms is injective. -/
theorem RiemannRochAna_re01_injective :
    Function.Injective (RiemannRochAna_re01 (E := E) (C := C)) := by
  intro β γ h
  apply Subtype.ext
  funext p
  apply Complex.ext
  · exact congrArg (fun a : C → E [⋀^Fin 1]→L[ℝ] ℝ ↦ a p.1 (fun _ ↦ p.2)) h
  · rw [← RiemannRochAna_re01_I β p.1 p.2, ← RiemannRochAna_re01_I γ p.1 p.2, h]
/-- RiemannRochAna: a smooth real zero-form is a smooth real-valued function. -/
theorem RiemannRochAna_contMDiff_of_smooth_fun {g : C → ℝ}
    (hg : b3Forms_IsSmooth (b3Forms_fun (E := E) g)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g := by
  intro x
  rw [contMDiffAt_iff_source_of_mem_source (mem_chart_source E x)]
  have h := ((b3Forms_isSmooth_fun_iff g).mp hg x).contDiffAt
    ((chartAt E x).open_target.mem_nhds (mem_chart_target E x))
  simpa only [mfld_simps] using h.contMDiffAt.contMDiffWithinAt (s := Set.univ)

variable [T2Space C] [CompactSpace C] [ConnectedSpace C]
  [MeasurableSpace E] [BorelSpace E] [hE1 : Fact (Module.finrank ℂ E = 1)]
/-- RiemannRochAna: a smooth real form in the exact Hilbert subspace with vanishing exterior differential has a smooth primitive. -/
theorem RiemannRochAna_primitive_of_exact (a : b3Rest_SF E C)
    (hd : b3Forms_d a.form = 0) (ha : (a : b3Rest_L2 E C) ∈ b3Rest_Ex E C) :
    ∃ g : C → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g ∧
      b3Forms_d (b3Forms_fun (E := E) g) = a.form := by
  obtain ⟨g, hg, he⟩ := b3Forms_exists_primitive a.isSmooth hd
    (b3Rest_periodsVanish_of_mem_Ex hd ha)
  exact ⟨g, RiemannRochAna_contMDiff_of_smooth_fun hg, he⟩
/-- RiemannRochAna: for a smooth real form with zero exterior differential, membership in the exact-plus-coexact Hilbert subspace implies membership in the exact subspace. -/
theorem RiemannRochAna_exact_of_sum (a : b3Rest_SF E C)
    (hd : b3Forms_d a.form = 0)
    (ha : (a : b3Rest_L2 E C) ∈ b3Rest_Ex E C ⊔ b3Rest_Co E C) :
    (a : b3Rest_L2 E C) ∈ b3Rest_Ex E C := by
  obtain ⟨e, he, c, hc, hec⟩ := Submodule.mem_sup.mp ha
  have hac : inner ℝ (a : b3Rest_L2 E C) c = 0 := b3Rest_closed_inner_Co hd hc
  have hec0 : inner ℝ e c = 0 := b3Rest_Ex_inner_Co he hc
  rw [← hec, inner_add_left, hec0, zero_add, inner_self_eq_zero] at hac
  have hec' : e = (a : b3Rest_L2 E C) := by simpa only [hac, add_zero] using hec
  exact hec' ▸ he
/-- RiemannRochAna: the real part of the Dolbeault differential of a real-valued function is half its real differential. -/
theorem RiemannRochAna_dbar_ofReal_re (g : C → ℝ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g) (x : C) (v : E) :
    (b4c_dbar E C (fun x ↦ (g x : ℂ)) ⟨x, v⟩).re =
      (1 / 2 : ℝ) * b3Forms_d (b3Forms_fun (E := E) g) x (fun _ ↦ v) := by
  let u : b4c_SmoothFun E C := ⟨fun x ↦ (g x : ℂ), Complex.ofRealCLM.contMDiff.comp hg⟩
  have h := RiemannRochAna_dbar_re u x v
  change (b4c_dbar E C (fun x ↦ (g x : ℂ)) ⟨x, v⟩).re =
    (1 / 2 : ℝ) * (b3Forms_d (b3Forms_fun (E := E) g) x (fun _ ↦ v) +
      b3Forms_star (b3Forms_d (b3Forms_fun (E := E) (fun _ : C ↦ (0 : ℝ)))) x (fun _ ↦ v)) at h
  rw [b3Forms_star, b3Forms_starPt_apply,
    RiemannRochAna_d_fun_apply _ contMDiff_const, mfderiv_const] at h
  simpa using h
/-- RiemannRochAna: a smooth Dolbeault form with zero real exterior differential and zero Hilbert class has a smooth potential. -/
theorem RiemannRochAna_potential_of_real_closed (β : b4c_Smooth01 E C)
    (hd : b3Forms_d (RiemannRochAna_re01 β) = 0)
    (hβ : RiemannRochAna_re01L2 β ∈ b3Rest_Ex E C ⊔ b3Rest_Co E C) :
    ∃ u : b4c_SmoothFun E C, b4c_dbar E C u = β.1 := by
  let a : b3Rest_SF E C := b3Rest_SF.mk (RiemannRochAna_re01 β) (RiemannRochAna_re01_smooth β)
  obtain ⟨g, hg, he⟩ := RiemannRochAna_primitive_of_exact a hd
    (RiemannRochAna_exact_of_sum a hd hβ)
  let u : b4c_SmoothFun E C := ⟨fun x ↦ (g x : ℂ), Complex.ofRealCLM.contMDiff.comp hg⟩
  refine ⟨(2 : ℂ) • u, ?_⟩
  have heq : (⟨b4c_dbar E C ((2 : ℂ) • u), b4c_dbar_mem_aux ((2 : ℂ) • u)⟩ : b4c_Smooth01 E C) = β := by
    apply RiemannRochAna_re01_injective
    ext x v
    have hv : v = fun _ ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hv]
    change (b4c_dbar E C ((2 : ℂ) • u) ⟨x, v 0⟩).re = _
    rw [RiemannRochAna_dbar_smul]
    change ((2 : ℂ) * b4c_dbar E C (fun x ↦ (g x : ℂ)) ⟨x, v 0⟩).re = _
    rw [Complex.mul_re, show (2 : ℂ).re = 2 from rfl, show (2 : ℂ).im = 0 from rfl, zero_mul, sub_zero,
      RiemannRochAna_dbar_ofReal_re g hg, he]
    change 2 * (1 / 2 * RiemannRochAna_re01 β x (fun _ ↦ v 0)) = _
    ring
  exact congrArg Subtype.val heq
/-- RiemannRochAna: a smooth `(0,1)` form with zero real exterior differential is a conjugate holomorphic form plus a Dolbeault differential. -/
theorem RiemannRochAna_decomposition_of_real_closed (β : b4c_Smooth01 E C)
    (hd : b3Forms_d (RiemannRochAna_re01 β) = 0) :
    ∃ θ : b3_HolForm E C, ∃ u : b4c_SmoothFun E C,
      β.1 = (fun p ↦ star (θ.1 p)) + b4c_dbar E C u := by
  obtain ⟨θ, g, hg, he⟩ := b3Rest_hodge (RiemannRochAna_re01_smooth β) hd
  have hg' := RiemannRochAna_contMDiff_of_smooth_fun hg
  let u : b4c_SmoothFun E C := ⟨fun x ↦ (g x : ℂ), Complex.ofRealCLM.contMDiff.comp hg'⟩
  refine ⟨θ, (2 : ℂ) • u, ?_⟩
  have hh : β = RiemannRochAna_conjHol θ +
      (⟨b4c_dbar E C ((2 : ℂ) • u), b4c_dbar_mem_aux ((2 : ℂ) • u)⟩ : b4c_Smooth01 E C) := by
    apply RiemannRochAna_re01_injective
    ext x v
    have hv : v = fun _ ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hv]
    change (β.1 ⟨x, v 0⟩).re = (star (θ.1 ⟨x, v 0⟩) + b4c_dbar E C ((2 : ℂ) • u) ⟨x, v 0⟩).re
    rw [Complex.add_re, RiemannRochAna_dbar_smul]
    change (β.1 ⟨x, v 0⟩).re = (θ.1 ⟨x, v 0⟩).re +
      ((2 : ℂ) * b4c_dbar E C (fun x ↦ (g x : ℂ)) ⟨x, v 0⟩).re
    rw [Complex.mul_re, show (2 : ℂ).re = 2 from rfl,
      show (2 : ℂ).im = 0 from rfl, zero_mul, sub_zero,
      RiemannRochAna_dbar_ofReal_re g hg']
    have hh := congrArg (fun a : C → E [⋀^Fin 1]→L[ℝ] ℝ ↦ a x (fun _ ↦ v 0)) he
    change (β.1 ⟨x, v 0⟩).re = (θ.1 ⟨x, v 0⟩).re +
      b3Forms_d (b3Forms_fun (E := E) g) x (fun _ ↦ v 0) at hh
    rw [hh]
    ring
  exact congrArg Subtype.val hh

end

end RiemannRochAnaDolbeault

end HodgeLean.Foundations.Program
