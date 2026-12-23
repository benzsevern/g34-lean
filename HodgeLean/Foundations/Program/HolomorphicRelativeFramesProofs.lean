module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesDefs
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

public section

noncomputable section

open scoped Manifold ContDiff Topology
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

namespace HodgeLean.Foundations.Program.HolomorphicRelativeFramesProofs

open HodgeLean.Foundations.Program.HolomorphicRelativeFrames

/-- **Finitely many evaluation points detect independence.** For linearly independent functions
`f k : T → ℂ`, `k < n`, there is a finite set `S` of points such that a coefficient vector `l`
whose combination `∑ l k * f k` vanishes on `S` is zero. Proof: among the subspaces
`K S = {l | ∑ l k * f k = 0 on S}` take one of least dimension; adding any point keeps the
dimension, so `K S` lies in every evaluation kernel, which meet in `0`.
Source: Mathlib `Submodule.eq_of_le_of_finrank_eq`, `Fintype.linearIndependent_iff`. -/
theorem exists_finset_sum_eval_eq_zero {T : Type*} {n : ℕ} (f : Fin n → T → ℂ)
    (hf : LinearIndependent ℂ f) :
    ∃ S : Finset T, ∀ l : Fin n → ℂ, (∀ t ∈ S, ∑ k, l k * f k t = 0) → l = 0 := by
  classical
  let K : Finset T → Submodule ℂ (Fin n → ℂ) := fun S ↦
    { carrier := {l | ∀ t ∈ S, ∑ k, l k * f k t = 0}
      add_mem' := by
        intro l m hl hm t ht
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hl t ht, hm t ht, add_zero]
      zero_mem' := by
        intro t _
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      smul_mem' := by
        intro r l hl t ht
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hl t ht, mul_zero] }
  have hmono : ∀ S S' : Finset T, S ⊆ S' → K S' ≤ K S :=
    fun S S' h l hl t ht ↦ hl t (h ht)
  have hex : ∃ m, ∃ S : Finset T, Module.finrank ℂ (K S) = m := ⟨_, ∅, rfl⟩
  obtain ⟨S, hS⟩ := Nat.find_spec hex
  refine ⟨S, fun l hl ↦ ?_⟩
  have hl0 : l ∈ K S := hl
  have hall : ∀ t, ∑ k, l k * f k t = 0 := by
    intro t
    have hle := hmono S (insert t S) (Finset.subset_insert t S)
    have heq : K (insert t S) = K S := Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle)
        (hS.trans_le (Nat.find_min' hex ⟨insert t S, rfl⟩)))
    have hl' : l ∈ K (insert t S) := heq ▸ hl0
    exact hl' t (Finset.mem_insert_self t S)
  have hsum : ∑ k, l k • f k = 0 := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hall t
  funext k
  exact Fintype.linearIndependent_iff.mp hf l hsum k

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}}

/-- The fibre value of a relative form, as a function on the tangent bundle.
Source: `relFormAt`. -/
theorem relFormAt_coe {A : HolomorphicFamilyAtlas E β π C e} {U : Set B} (θ : relForm A U)
    (b : B) : ((relFormAt θ b : b3_HolForm ℂ (C b)) : TangentBundle 𝓘(ℂ, ℂ) (C b) → ℂ) =
      θ.val b := rfl

/-- **A fibre point with nonzero derivative of the fibre coordinate.** For a chart `φ` of a
holomorphic family atlas and a fibre `C b` meeting `φ` above an open `V ∋ z₀` of the fibre
coordinate, some `x ∈ C b` in the chart has fibre coordinate in `V` and a nonzero derivative of
the fibre coordinate at `x`. Proof: the fibre coordinate is injective on the fibre part of the
chart (`fibred`, `β` injective); if its derivative vanished on the open set of such `x`, read in
a chart of `C b` it would be locally constant, so a point of `C b` would be isolated.
Source: Forster, *Lectures on Riemann Surfaces*, §1 and §9; Mathlib
`IsOpen.isOpen_inter_preimage_of_fderiv_eq_zero`, `mfderiv_comp`. -/
theorem exists_fibre_point_mfderiv_ne_zero (A : HolomorphicFamilyAtlas E β π C e)
    (hβ : Function.Injective β) (φ : OpenPartialHomeomorph X (E × ℂ))
    (hφ : φ ∈ A.chart.atlas) (b : B) {V : Set ℂ} (hV : IsOpen V) {z₀ : ℂ} (hz₀ : z₀ ∈ V)
    (ht : (β b, z₀) ∈ φ.target) :
    ∃ x : C b, (e b x).val ∈ φ.source ∧ (φ (e b x).val).2 ∈ V ∧
      (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : C b ↦ (φ (e b z).val).2) x
        (show TangentSpace 𝓘(ℂ, ℂ) x from (1 : ℂ))) ≠ 0 := by
  classical
  letI := A.chart
  letI := A.manifold
  have hfib : ∀ z : C b, (e b z).val ∈ φ.source → (φ (e b z).val).1 = β b := fun z hz ↦
    (A.fibred φ hφ _ hz).trans (congrArg β (e b z).property)
  have hy₀ : φ.symm (β b, z₀) ∈ φ.source := φ.map_target ht
  have hφy₀ : φ (φ.symm (β b, z₀)) = (β b, z₀) := φ.right_inv ht
  have hπy₀ : π (φ.symm (β b, z₀)) = b :=
    hβ ((A.fibred φ hφ _ hy₀).symm.trans (congrArg Prod.fst hφy₀))
  let x₀ : C b := (e b).symm ⟨φ.symm (β b, z₀), hπy₀⟩
  have hex₀ : (e b x₀).val = φ.symm (β b, z₀) := by
    change ((e b) ((e b).symm ⟨φ.symm (β b, z₀), hπy₀⟩)).val = _
    rw [Homeomorph.apply_symm_apply]
  let g : C b → X := fun z ↦ (e b z).val
  have hg : Continuous g := continuous_subtype_val.comp (e b).continuous
  let f : C b → ℂ := fun z ↦ (φ (e b z).val).2
  have hfx₀ : f x₀ = z₀ := by
    change (φ (e b x₀).val).2 = z₀
    rw [hex₀, hφy₀]
  let O : Set (C b) := g ⁻¹' φ.source ∩ f ⁻¹' V
  have hfc : ContinuousOn f (g ⁻¹' φ.source) :=
    continuous_snd.comp_continuousOn (φ.continuousOn.comp hg.continuousOn fun _ hz ↦ hz)
  have hO : IsOpen O := hfc.isOpen_inter_preimage (φ.open_source.preimage hg) hV
  have hx₀O : x₀ ∈ O := by
    refine ⟨?_, ?_⟩
    · change (e b x₀).val ∈ φ.source
      rw [hex₀]
      exact hy₀
    · change f x₀ ∈ V
      rw [hfx₀]
      exact hz₀
  have hinj : ∀ z ∈ O, ∀ z' ∈ O, f z = f z' → z = z' := by
    intro z hz z' hz' h
    have h1 : φ (e b z).val = φ (e b z').val :=
      Prod.ext ((hfib z hz.1).trans (hfib z' hz'.1).symm) h
    exact (e b).injective (Subtype.ext (φ.injOn hz.1 hz'.1 h1))
  have hfm : ∀ z, g z ∈ φ.source → MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z := by
    intro z hz
    have hφs : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ω φ (g z) :=
      (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ, E × ℂ)) (n := ω) hφ)).contMDiffAt
        (φ.open_source.mem_nhds hz)
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f z :=
      (contDiff_snd.contMDiff.contMDiffAt).comp z (hφs.comp z (A.holomorphic_fibre b z))
    exact h2.mdifferentiableAt (by simp)
  by_contra hne
  push_neg at hne
  have hf0 : ∀ z ∈ O, mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z = 0 := by
    intro z hz
    refine ContinuousLinearMap.ext_ring ?_
    exact hne z hz.1 hz.2
  let ψ := chartAt ℂ x₀
  have hψx₀ : ψ x₀ ∈ ψ.target := ψ.map_source (mem_chart_source ℂ x₀)
  let Ω : Set ℂ := ψ.target ∩ ψ.symm ⁻¹' O
  have hΩ : IsOpen Ω := ψ.isOpen_inter_preimage_symm hO
  have hψm : ∀ w ∈ ψ.target, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ.symm w := fun w hw ↦
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x₀)).contMDiffAt
      (ψ.open_target.mem_nhds hw)).mdifferentiableAt (by simp)
  have hGd : ∀ w ∈ Ω, HasFDerivAt (f ∘ ψ.symm) (0 : ℂ →L[ℂ] ℂ) w := by
    intro w hw
    have hfw := hfm (ψ.symm w) hw.2.1
    have hG := (hfw.comp w (hψm w hw.1)).hasMFDerivAt
    rw [mfderiv_comp w hfw (hψm w hw.1), hf0 _ hw.2, ContinuousLinearMap.zero_comp] at hG
    exact hG.hasFDerivAt
  have hopen := hΩ.isOpen_inter_preimage_of_fderiv_eq_zero
    (fun w hw ↦ (hGd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hGd w hw).fderiv) {(f ∘ ψ.symm) (ψ x₀)}
  have hx₀Ω : ψ x₀ ∈ Ω := by
    refine ⟨hψx₀, ?_⟩
    change ψ.symm (ψ x₀) ∈ O
    rw [ψ.left_inv (mem_chart_source ℂ x₀)]
    exact hx₀O
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (ψ x₀) ⟨hx₀Ω, Set.mem_singleton _⟩
  have hw₁ : ψ x₀ + ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (ψ x₀) r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  obtain ⟨⟨hw₁t, hw₁O⟩, hw₁G⟩ := hball hw₁
  have heq : ψ.symm (ψ x₀ + ((r / 2 : ℝ) : ℂ)) = x₀ := by
    refine hinj _ hw₁O _ hx₀O ?_
    have h1 : f (ψ.symm (ψ x₀ + ((r / 2 : ℝ) : ℂ))) = f (ψ.symm (ψ x₀)) := hw₁G
    rwa [ψ.left_inv (mem_chart_source ℂ x₀)] at h1
  have h2 : ψ x₀ + ((r / 2 : ℝ) : ℂ) = ψ x₀ := by
    rw [← ψ.right_inv hw₁t, heq]
  have h3 := congrArg (· - ψ x₀) h2
  simp only [add_sub_cancel_left, sub_self] at h3
  exact (half_pos hr).ne' (Complex.ofReal_eq_zero.mp h3)

end HodgeLean.Foundations.Program.HolomorphicRelativeFramesProofs

namespace HodgeLean.Foundations.Program.HolomorphicRelativeFrames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}}

theorem relForm_linearIndependent_eventually_aux [TopologicalSpace B]
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β) {U : Set B}
    (hU : IsOpen U) {c : B} (hc : c ∈ U) {n : ℕ} (θ : Fin n → relForm A U)
    (hθ : LinearIndependent ℂ fun k ↦ relFormAt (θ k) c) :
    ∀ᶠ b in 𝓝 c, LinearIndependent ℂ fun k ↦ relFormAt (θ k) b := by
  classical
  letI := A.chart
  -- finitely many evaluation points on the fibre over `c`
  have hf : LinearIndependent ℂ fun k ↦ (θ k).val c :=
    hθ.map' (b3_HolForm ℂ (C c)).subtype (Submodule.ker_subtype _)
  obtain ⟨S, hS⟩ := HolomorphicRelativeFramesProofs.exists_finset_sum_eval_eq_zero _ hf
  -- a fibred chart at each point, and the coefficients of the forms in it
  let φ : S → OpenPartialHomeomorph X (E × ℂ) := fun s ↦ chartAt (E × ℂ) (e c s.val.proj).val
  have hφ : ∀ s, φ s ∈ A.chart.atlas := fun s ↦ chart_mem_atlas (E × ℂ) _
  have hcoef := fun k s ↦ (θ k).property.2 (φ s) (hφ s)
  choose a ha haθ using hcoef
  let z : S → ℂ := fun s ↦ (φ s (e c s.val.proj).val).2
  have hsrc : ∀ s, (e c s.val.proj).val ∈ (φ s).source := fun s ↦ mem_chart_source (E × ℂ) _
  have hpt : ∀ s, φ s (e c s.val.proj).val = (β c, z s) := fun s ↦
    Prod.ext ((A.fibred (φ s) (hφ s) _ (hsrc s)).trans (congrArg β (e c s.val.proj).property))
      rfl
  have htgt : ∀ s, (β c, z s) ∈ (φ s).target := fun s ↦ by
    rw [← hpt s]
    exact (φ s).map_source (hsrc s)
  have hβU : IsOpen (β '' U) := hβ.isOpenMap U hU
  have hnhd : ∀ s, (φ s).target ∩ Prod.fst ⁻¹' (β '' U) ∈ 𝓝 (β c, z s) := fun s ↦
    ((φ s).open_target.inter (hβU.preimage continuous_fst)).mem_nhds
      ⟨htgt s, Set.mem_image_of_mem β hc⟩
  -- the coefficient vectors at `(β b, ζ s)`, continuous in `(b, ζ)`
  let w : B × (S → ℂ) → Fin n → S → ℂ := fun q k s ↦ a k s (β q.1, q.2 s)
  have hwc : ContinuousAt w (c, z) := by
    refine continuousAt_pi.2 fun k ↦ continuousAt_pi.2 fun s ↦ ?_
    have h1 : ContinuousAt (fun q : B × (S → ℂ) ↦ ((β q.1, q.2 s) : E × ℂ)) (c, z) :=
      ((hβ.continuous.comp continuous_fst).prodMk
        ((continuous_apply s).comp continuous_snd)).continuousAt
    exact ContinuousAt.comp (g := a k s) (x := (c, z))
      ((ha k s).continuousOn.continuousAt (hnhd s)) h1
  have hw0 : LinearIndependent ℂ (w (c, z)) := by
    rw [Fintype.linearIndependent_iff]
    intro l hl
    have hl' : ∀ s : S, ∑ k, l k * a k s (β c, z s) = 0 := fun s ↦ by
      have h1 := congrFun hl s
      simpa only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h1
    have h0 := hS l (fun t ht ↦ by
      obtain ⟨d, hd⟩ : ∃ d : ℂ, ∀ k, (θ k).val c t = a k ⟨t, ht⟩ (β c, z ⟨t, ht⟩) * d :=
        ⟨_, fun k ↦ (haθ k ⟨t, ht⟩ c hc t.proj (hsrc ⟨t, ht⟩) t.2).trans
          (congrArg (fun p ↦ a k ⟨t, ht⟩ p * _) (hpt ⟨t, ht⟩))⟩
      simp only [hd, ← mul_assoc, ← Finset.sum_mul, hl' ⟨t, ht⟩, zero_mul])
    exact congrFun h0
  have hev : ∀ᶠ q in 𝓝 (c, z), LinearIndependent ℂ (w q) := hwc hw0.eventually
  rw [nhds_prod_eq] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.mp hev
  obtain ⟨ε, hε, hεQ⟩ := Metric.eventually_nhds_iff.mp hQ
  have htgt' : ∀ᶠ b in 𝓝 c, ∀ s, (β b, z s) ∈ (φ s).target := by
    rw [Filter.eventually_all]
    intro s
    exact ((hβ.continuous.prodMk continuous_const).continuousAt (x := c)).preimage_mem_nhds
      ((φ s).open_target.mem_nhds (htgt s))
  filter_upwards [hP, htgt', hU.mem_nhds hc] with b hb hbt hbU
  -- points of the fibre over `b` near the evaluation points, with nonzero derivative
  have hpts : ∀ s : S, ∃ x : C b, (e b x).val ∈ (φ s).source ∧
      (φ s (e b x).val).2 ∈ Metric.ball (z s) ε ∧
      (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : C b ↦ (φ s (e b y).val).2) x
        (show TangentSpace 𝓘(ℂ, ℂ) x from (1 : ℂ))) ≠ 0 := fun s ↦
    HolomorphicRelativeFramesProofs.exists_fibre_point_mfderiv_ne_zero A hβ.injective (φ s)
      (hφ s) b Metric.isOpen_ball (Metric.mem_ball_self hε) (hbt s)
  choose x hxs hxV hxd using hpts
  let ζ : S → ℂ := fun s ↦ (φ s (e b (x s)).val).2
  have hζ : LinearIndependent ℂ (w (b, ζ)) :=
    hPQ hb (hεQ ((dist_pi_lt_iff (f := ζ) (g := z) hε).2 fun s ↦ hxV s))
  rw [Fintype.linearIndependent_iff] at hζ ⊢
  intro l hl
  apply hζ l
  funext s
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℂ, d ≠ 0 ∧ ∀ k, (θ k).val b
      ⟨x s, (show TangentSpace 𝓘(ℂ, ℂ) (x s) from (1 : ℂ))⟩ = a k s (β b, ζ s) * d :=
    ⟨_, hxd s, fun k ↦ (haθ k s b hbU (x s) (hxs s) _).trans
      (congrArg (fun p ↦ a k s p * _) (Prod.ext ((A.fibred (φ s) (hφ s) _ (hxs s)).trans
        (congrArg β (e b (x s)).property)) rfl))⟩
  have hval := congrArg (fun η : b3_HolForm ℂ (C b) ↦ (η : TangentBundle 𝓘(ℂ, ℂ) (C b) → ℂ)
    ⟨x s, (show TangentSpace 𝓘(ℂ, ℂ) (x s) from (1 : ℂ))⟩) hl
  have h1 : ∑ k, l k * (θ k).val b
      ⟨x s, (show TangentSpace 𝓘(ℂ, ℂ) (x s) from (1 : ℂ))⟩ = 0 := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply,
      HolomorphicRelativeFramesProofs.relFormAt_coe] using hval
  have hsum : (∑ k, l k * a k s (β b, ζ s)) * d = 0 := by
    simpa only [hd, ← mul_assoc, ← Finset.sum_mul] using h1
  have h2 := (mul_eq_zero.mp hsum).resolve_right hd0
  simpa only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h2

end HodgeLean.Foundations.Program.HolomorphicRelativeFrames
