module

public import HodgeLean.Foundations.Program.LimitMixedHodgeDefs
public import HodgeLean.Foundations.Program.LimitMixedHodgeBorHolomorphic

@[expose] public section

/-!
# The lifted period map over `ℍ` is a holomorphic family

Track E1, stage BOR. For a polarized variation `V` over `Δ*`, each step of the
lifted period map `z ↦ Φ(z)^p = e1_periodMap V z₀ z p` is a holomorphic family of subspaces of
the reference fibre over `ℍ`, in D1's sense (`e1bor_periodMap_holomorphicFamily`).

Near `z₁ ∈ ℍ`, D1's `holomorphic` field gives holomorphic sections spanning `F^p` over a simply
connected open `U ∋ e(z₁)`. For `z` in a small Euclidean disc around `z₁` the segment from `z` to
`z₁` lies over `U`, so the transport along a path `z → z₀` in `ℍ` factors through the transport
inside `U` (`e1bor_liftTransport_eq`), and the frames transport to holomorphic frames of `Φ(z)^p`.
-/

noncomputable section

open CategoryTheory Manifold Filter Topology Set
open scoped TensorProduct ContDiff UpperHalfPlane

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section Transport

variable {B : Type*} [TopologicalSpace B] (Ls : d1_LocalSystem B)

/-- Transport along a composite class is the composite of the transports. -/
theorem e1bor_transport_trans {a b c : B} (γ₁ : Path.Homotopic.Quotient a b)
    (γ₂ : Path.Homotopic.Quotient b c) (x : Ls.fiber a) :
    Ls.transport (γ₁.trans γ₂) x = Ls.transport γ₂ (Ls.transport γ₁ x) := by
  change (Ls.functor.map ((show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b from γ₁) ≫
    (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk c from γ₂))) x = _
  rw [Functor.map_comp]
  rfl

/-- A path inside a simply connected subset `U` represents `classIn U`. -/
theorem e1bor_mk_eq_classIn (U : Set B) (hU : IsSimplyConnected U) {a b : B} (ha : a ∈ U)
    (hb : b ∈ U) (γ : Path a b) (hγ : ∀ t, γ t ∈ U) :
    Path.Homotopic.Quotient.mk γ = d1_LocalSystem.classIn U hU ⟨a, ha⟩ ⟨b, hb⟩ := by
  have := hU.simplyConnectedSpace
  let γ' : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ :=
    { toFun := fun t ↦ ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have h1 : γ = γ'.map continuous_subtype_val := by ext t; rfl
  rw [h1, d1_LocalSystem.classIn]
  exact Quotient.sound ((SimplyConnectedSpace.paths_homotopic γ' _).map
    ⟨Subtype.val, continuous_subtype_val⟩)

end Transport

/-- The covering map `ℍ → Δ*` is holomorphic.
Source: `e^{2πiz}` is entire; Mathlib `UpperHalfPlane.contMDiff_coe`. -/
theorem e1bor_contMDiff_cover : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e1_cover := by
  intro z
  have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val ∘ e1_cover) z := by
    have h1 : ContDiff ℂ ω (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * w / (1 : ℝ))) := by
      fun_prop
    exact h1.contMDiff.contMDiffAt.comp z (UpperHalfPlane.contMDiff_coe z)
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := e1_punctured) e1_cover _ _).mp h

example : Continuous e1_cover := e1_cover.continuous

section Lift

variable (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)

/-- Transport from `e(z)` factors through transport inside `U` when a path from `z` to `z₁` in `ℍ`
lies over `U`. -/
theorem e1bor_liftTransport_eq {z z₁ : ℍ} (U : Set e1_punctured) (hU : IsSimplyConnected U)
    (hz : e1_cover z ∈ U) (h₁ : e1_cover z₁ ∈ U) (γ : Path z z₁) (hγ : ∀ t, e1_cover (γ t) ∈ U)
    (x : V.L.fiber (e1_cover z)) :
    e1_liftTransport V z₀ z x =
      e1_liftTransport V z₀ z₁ (V.L.transport (d1_LocalSystem.classIn U hU ⟨_, hz⟩ ⟨_, h₁⟩) x) := by
  unfold e1_liftTransport
  have hhom : (PathConnectedSpace.somePath z z₀).Homotopic
      (γ.trans (PathConnectedSpace.somePath z₁ z₀)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  rw [show Path.Homotopic.Quotient.mk ((PathConnectedSpace.somePath z z₀).map e1_cover.continuous)
      = Path.Homotopic.Quotient.mk ((γ.trans (PathConnectedSpace.somePath z₁ z₀)).map
        e1_cover.continuous) from Quotient.sound (hhom.map e1_cover),
    Path.map_trans, Path.Homotopic.Quotient.mk_trans, e1bor_transport_trans,
    e1bor_mk_eq_classIn U hU hz h₁ (γ.map e1_cover.continuous) hγ]

theorem e1bor_baseChange_liftTransport_eq {z z₁ : ℍ} (U : Set e1_punctured)
    (hU : IsSimplyConnected U) (hz : e1_cover z ∈ U) (h₁ : e1_cover z₁ ∈ U) (γ : Path z z₁)
    (hγ : ∀ t, e1_cover (γ t) ∈ U) (y : V.L.cFiber (e1_cover z)) :
    LinearEquiv.baseChange ℚ ℂ _ _ (e1_liftTransport V z₀ z) y =
      LinearEquiv.baseChange ℚ ℂ _ _ (e1_liftTransport V z₀ z₁)
        (V.L.flatTransport U hU ⟨_, hz⟩ ⟨_, h₁⟩ y) := by
  induction y using TensorProduct.inductionOn with
  | tmul c x =>
    simp only [d1_LocalSystem.flatTransport, LinearEquiv.baseChange_tmul]
    rw [e1bor_liftTransport_eq V z₀ U hU hz h₁ γ hγ]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The lifted period map is holomorphic.** Each step `z ↦ Φ(z)^p` of the lifted period map is a
holomorphic family of subspaces of the reference fibre over `ℍ`.
Source: Griffiths, *Periods of integrals on algebraic manifolds I, II*, Amer. J. Math. 90 (1968),
§1 (holomorphy of the period map); Schmid, Invent. Math. 22 (1973), §4 (the lifted period map on
`ℍ`). -/
theorem e1bor_periodMap_holomorphicFamily (p : ℤ) :
    d1_IsHolomorphicFamilyOn ℂ (fun z ↦ e1_periodMap V z₀ z p) Set.univ := by
  intro z₁ _
  obtain ⟨U, hU, h₁, hUo, r, s, hs, hspan⟩ := V.holomorphic p (e1_cover z₁)
  have hpre : IsOpen (e1_cover ⁻¹' U) := hUo.preimage e1_cover.continuous
  have hS : IsOpen (((↑) : ℍ → ℂ) '' (e1_cover ⁻¹' U)) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hpre
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS z₁ ⟨z₁, h₁, rfl⟩
  set Wo : Set ℍ := ((↑) : ℍ → ℂ) ⁻¹' Metric.ball (z₁ : ℂ) ε with hWo_def
  have hWo : IsOpen Wo := Metric.isOpen_ball.preimage UpperHalfPlane.continuous_coe
  have hmemU : ∀ w : ℂ, w ∈ Metric.ball (z₁ : ℂ) ε → ∃ y : ℍ, e1_cover y ∈ U ∧ (y : ℂ) = w :=
    fun w hw ↦ hball hw
  have hzU : ∀ z ∈ Wo, e1_cover z ∈ U := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hmemU z hz
    rwa [← UpperHalfPlane.ext hyz]
  -- a path from `z` to `z₁` over `U`
  have hpath : ∀ z ∈ Wo, ∃ γ : Path z z₁, ∀ t, e1_cover (γ t) ∈ U := by
    intro z hz
    have hJ := ((convex_ball (z₁ : ℂ) ε).isPathConnected (Metric.nonempty_ball.mpr hε)).joinedIn
      _ hz _ (Metric.mem_ball_self hε)
    set γc := hJ.somePath
    have him : ∀ t, 0 < (γc t).im := fun t ↦ by
      obtain ⟨y, -, hy⟩ := hmemU _ (hJ.somePath_mem t)
      rw [← hy]; exact y.im_pos
    let γ : Path z z₁ :=
      { toFun := fun t ↦ ⟨γc t, him t⟩
        continuous_toFun :=
          UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr γc.continuous
        source' := UpperHalfPlane.ext γc.source
        target' := UpperHalfPlane.ext γc.target }
    refine ⟨γ, fun t ↦ ?_⟩
    obtain ⟨y, hy, hyz⟩ := hmemU _ (hJ.somePath_mem t)
    have : y = γ t := UpperHalfPlane.ext hyz
    rwa [← this]
  set A := (LinearEquiv.baseChange ℚ ℂ _ _ (e1_liftTransport V z₀ z₁)).toLinearMap
  set b₁ : U := ⟨e1_cover z₁, h₁⟩
  refine ⟨Wo, hWo, by simp [Wo, hε], Set.subset_univ _, r,
    fun i z ↦ A (V.L.flatCoord U hU b₁ (s i) (e1_cover z)), fun i ↦ ?_, fun z hz ↦ ?_⟩
  · -- holomorphy
    set Lc : (Fin (Module.finrank ℂ (V.L.cFiber (e1_cover z₁))) → ℂ) →ₗ[ℂ]
        (Fin (Module.finrank ℂ (V.L.cFiber (e1_cover z₀))) → ℂ) :=
      (d1_coord _).toLinearMap ∘ₗ A ∘ₗ (d1_coord _).symm.toLinearMap
    have h1 := (hs i).comp e1bor_contMDiff_cover.contMDiffOn (fun z hz ↦ hzU z hz)
    have h2 := (LinearMap.toContinuousLinearMap Lc).contMDiff.comp_contMDiffOn h1
    refine h2.congr fun z _ ↦ ?_
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', Lc,
      LinearMap.coe_comp, LinearEquiv.coe_coe]
    exact congrArg _ (congrArg A ((d1_coord (V.L.cFiber (e1_cover z₁))).symm_apply_apply _).symm)
  · -- the frame
    obtain ⟨γ, hγ⟩ := hpath z hz
    have hfr : ∀ i, A (V.L.flatCoord U hU b₁ (s i) (e1_cover z)) =
        LinearEquiv.baseChange ℚ ℂ _ _ (e1_liftTransport V z₀ z) (s i (e1_cover z)) := by
      intro i
      rw [e1bor_baseChange_liftTransport_eq V z₀ U hU (hzU z hz) h₁ γ hγ]
      simp only [A, d1_LocalSystem.flatCoord, hzU z hz, ↓reduceDIte]
      rfl
    simp only [hfr]
    obtain ⟨hli, hsp⟩ := hspan _ (hzU z hz)
    refine ⟨hli.map' _ (LinearEquiv.ker _), ?_⟩
    rw [e1_periodMap, ← hsp, Submodule.map_span, ← Set.range_comp]
    rfl

/-- Equal fibres and heterogeneously equal classes give the same transported filtration. -/
theorem e1bor_map_transport_heq (p : ℤ) {b b' a : e1_punctured} (h : b' = b)
    (c' : Path.Homotopic.Quotient b' a) (c : Path.Homotopic.Quotient b a) (hc : HEq c' c) :
    (V.F p b').map (LinearEquiv.baseChange ℚ ℂ _ _ (V.L.transport c')).toLinearMap =
      (V.F p b).map (LinearEquiv.baseChange ℚ ℂ _ _ (V.L.transport c)).toLinearMap := by
  subst h
  cases eq_of_heq hc
  rfl

/-- The translate `w ↦ 1 + w` of a path in `ℍ`. -/
def e1bor_pathVadd {x y : ℍ} (γ : Path x y) : Path ((1 : ℝ) +ᵥ x) ((1 : ℝ) +ᵥ y) where
  toFun t := (1 : ℝ) +ᵥ γ t
  continuous_toFun := UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr (by
    simp only [Function.comp_def, UpperHalfPlane.coe_vadd]
    exact continuous_const.add (UpperHalfPlane.continuous_coe.comp γ.continuous))
  source' := by simp
  target' := by simp

example {x y : ℍ} (γ : Path x y) (t : unitInterval) :
    e1bor_pathVadd γ t = (1 : ℝ) +ᵥ γ t := rfl

/-- **Equivariance of the lifted period map**, `Φ(z + 1) = T⁻¹ Φ(z)`, as follows: a
path `z + 1 → z₀` followed by the generator is homotopic in `ℍ` to the translate of a path
`z → z₀`, whose image in `Δ*` is the image of the path `z → z₀`.
Source: Schmid, Invent. Math. 22 (1973), §4; Griffiths, Bull. AMS 76 (1970), §10. -/
theorem e1bor_periodMap_vadd (z : ℍ) (p : ℤ) :
    e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) p =
      (e1_periodMap V z₀ z p).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ) := by
  set γ := PathConnectedSpace.somePath ((1 : ℝ) +ᵥ z) z₀
  set ρ := PathConnectedSpace.somePath z z₀
  set κ := PathConnectedSpace.somePath z₀ ((1 : ℝ) +ᵥ z₀)
  set c₁ := (Path.Homotopic.Quotient.mk (γ.map e1_cover.continuous)).trans
    (Path.Homotopic.Quotient.mk (e1_loop z₀))
  set c₂ := Path.Homotopic.Quotient.mk (ρ.map e1_cover.continuous)
  have hheq : HEq c₁ c₂ := by
    have h1 : HEq c₁ (Path.Homotopic.Quotient.mk ((γ.trans κ).map e1_cover.continuous)) := by
      rw [show c₁ = Path.Homotopic.Quotient.mk ((γ.map e1_cover.continuous).trans (e1_loop z₀))
        from (Path.Homotopic.Quotient.mk_trans _ _).symm]
      refine Path.Homotopic.hpath_hext fun t ↦ ?_
      simp only [Path.trans_apply, Path.map_coe, Function.comp_apply, e1_loop, Path.cast_coe]
      split_ifs <;> rfl
    have h2 : Path.Homotopic.Quotient.mk ((γ.trans κ).map e1_cover.continuous) =
        Path.Homotopic.Quotient.mk ((e1bor_pathVadd ρ).map e1_cover.continuous) :=
      Quotient.sound ((SimplyConnectedSpace.paths_homotopic _ _).map e1_cover)
    have h3 : HEq (Path.Homotopic.Quotient.mk ((e1bor_pathVadd ρ).map e1_cover.continuous)) c₂ :=
      Path.Homotopic.hpath_hext fun t ↦ by
        simp only [Path.map_coe, Function.comp_apply]
        exact e1_cover_vadd (ρ t)
    exact h1.trans (h2 ▸ h3)
  have hmain : (e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) p).map
      ((e1_monodromy V z₀).toLinearMap.baseChange ℂ) = e1_periodMap V z₀ z p := by
    have hc : ∀ x, V.L.transport c₁ x = e1_monodromy V z₀ (e1_liftTransport V z₀ _ x) :=
      fun x ↦ e1bor_transport_trans V.L _ _ x
    rw [e1_periodMap, ← Submodule.map_comp]
    have hcomp : (e1_monodromy V z₀).toLinearMap.baseChange ℂ ∘ₗ
        (LinearEquiv.baseChange ℚ ℂ _ _ (e1_liftTransport V z₀ ((1 : ℝ) +ᵥ z))).toLinearMap =
        (LinearEquiv.baseChange ℚ ℂ _ _ (V.L.transport c₁)).toLinearMap := by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a u => simp [hc]
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [hcomp, e1bor_map_transport_heq V p (e1_cover_vadd z) c₁ c₂ hheq]
    rfl
  rw [← hmain, ← Submodule.map_comp]
  have hid : (e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ ∘ₗ
      (e1_monodromy V z₀).toLinearMap.baseChange ℂ = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    simp
  rw [hid, Submodule.map_id]

end Lift

end HodgeLean.Foundations.Program
