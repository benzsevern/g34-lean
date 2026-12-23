module

public import HodgeLean.Foundations.Library.LocalSystem.VHSTransferDefs

@[expose] public section

noncomputable section

open CategoryTheory Manifold
open scoped TensorProduct ContDiff

namespace HodgeLean.Foundations.Program

open HodgeBlocks

namespace VHSTransferProofs

section LocalSystem

variable {B : Type*} [TopologicalSpace B]

/-- `Φ ⊗ ℂ` on a pure tensor. -/
theorem cEquiv_tmul {L' L : d1_LocalSystem B} (Φ : L'.FlatIso L) (b : B) (c : ℂ)
    (x : L'.fiber b) : Φ.cEquiv b (c ⊗ₜ[ℚ] x) = c ⊗ₜ[ℚ] Φ.equiv b x :=
  rfl

/-- `FlatIso.refl` complexifies to the identity. -/
theorem refl_cEquiv_apply (L : d1_LocalSystem B) (b : B) (x : L.cFiber b) :
    (d1_LocalSystem.FlatIso.refl L).cEquiv b x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul c y => rfl
  | add x y hx hy => rw [map_add, hx, hy]

/-- Complexified flat transport commutes with a flat isomorphism. -/
theorem flatTransport_cEquiv {L' L : d1_LocalSystem B} (Φ : L'.FlatIso L) (U : Set B)
    (hU : IsSimplyConnected U) (b b₀ : U) (z : L'.cFiber b) :
    L.flatTransport U hU b b₀ (Φ.cEquiv b z) = Φ.cEquiv b₀ (L'.flatTransport U hU b b₀ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c x =>
    show c ⊗ₜ[ℚ] L.transport _ (Φ.equiv b x) = c ⊗ₜ[ℚ] Φ.equiv b₀ (L'.transport _ x)
    rw [Φ.flat]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The inverse of complexified flat transport commutes with a flat isomorphism. -/
theorem flatTransport_symm_cEquiv {L' L : d1_LocalSystem B} (Φ : L'.FlatIso L) (U : Set B)
    (hU : IsSimplyConnected U) (b b₀ : U) (w : L'.cFiber b₀) :
    (L.flatTransport U hU b b₀).symm (Φ.cEquiv b₀ w) =
      Φ.cEquiv b ((L'.flatTransport U hU b b₀).symm w) := by
  apply (L.flatTransport U hU b b₀).injective
  rw [LinearEquiv.apply_symm_apply, flatTransport_cEquiv, LinearEquiv.apply_symm_apply]

/-- Flat coordinates of `Φ ⊗ ℂ` applied to a section. -/
theorem flatCoord_cEquiv {L' L : d1_LocalSystem B} (Φ : L'.FlatIso L) (U : Set B)
    (hU : IsSimplyConnected U) (b₀ : U) (s : ∀ b, L'.cFiber b) :
    L.flatCoord U hU b₀ (fun b ↦ Φ.cEquiv b (s b)) =
      fun b ↦ Φ.cEquiv b₀ (L'.flatCoord U hU b₀ s b) := by
  funext b
  by_cases h : b ∈ U
  · simp only [d1_LocalSystem.flatCoord, dif_pos h]
    exact flatTransport_cEquiv Φ U hU ⟨b, h⟩ b₀ (s b)
  · simp only [d1_LocalSystem.flatCoord, dif_neg h, map_zero]

/-- Flat coordinates of `(Φ ⊗ ℂ)⁻¹` applied to a section. -/
theorem flatCoord_cEquiv_symm {L' L : d1_LocalSystem B} (Φ : L'.FlatIso L) (U : Set B)
    (hU : IsSimplyConnected U) (b₀ : U) (s : ∀ b, L.cFiber b) :
    L'.flatCoord U hU b₀ (fun b ↦ (Φ.cEquiv b).symm (s b)) =
      fun b ↦ (Φ.cEquiv b₀).symm (L.flatCoord U hU b₀ s b) := by
  have h := flatCoord_cEquiv Φ U hU b₀ (fun b ↦ (Φ.cEquiv b).symm (s b))
  simp only [LinearEquiv.apply_symm_apply] at h
  funext b
  rw [h]
  exact ((Φ.cEquiv b₀).symm_apply_apply _).symm

end LocalSystem

section Holomorphic

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
variable {H H' : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
  [AddCommGroup H'] [Module ℂ H'] [Module.Finite ℂ H']

/-- Post-composition with a linear map keeps a map holomorphic.
Duplicate of `d1per_isHolomorphicOn_linear` (`VariationHodgePeriod.lean`), kept so that this
unit's proofs stay as built; a later cleanup can route its uses through that lemma. -/
theorem isHolomorphicOn_linear (A : H →ₗ[ℂ] H') {f : B → H} {U : Set B}
    (hf : d1_IsHolomorphicOn E f U) : d1_IsHolomorphicOn E (fun b ↦ A (f b)) U := by
  let M : (Fin (Module.finrank ℂ H) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ H') → ℂ) :=
    LinearMap.toContinuousLinearMap
      ((d1_coord H').toLinearMap ∘ₗ A ∘ₗ (d1_coord H).symm.toLinearMap)
  have heq : d1_coord H' ∘ (fun b ↦ A (f b)) = M ∘ (d1_coord H ∘ f) := by
    funext b
    simp [M]
  unfold d1_IsHolomorphicOn
  rw [heq]
  exact M.contMDiff.comp_contMDiffOn hf

/-- The coordinate derivative commutes with a linear equivalence at a point of
differentiability.
Near-duplicate of `d1per_flatDeriv_linear` (`VariationHodgePeriod.lean`), which takes a linear map
and holomorphy on an open set; this one takes a linear equivalence and differentiability at the
point. Kept so that this unit's proofs stay as built. -/
theorem flatDeriv_linearEquiv (A : H ≃ₗ[ℂ] H') {f : B → H} {b : B}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, Fin (Module.finrank ℂ H) → ℂ) (d1_coord H ∘ f) b)
    (v : E) : d1_flatDeriv E (fun x ↦ A (f x)) b v = A (d1_flatDeriv E f b v) := by
  let M : (Fin (Module.finrank ℂ H) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ H') → ℂ) :=
    LinearMap.toContinuousLinearMap
      ((d1_coord H').toLinearMap ∘ₗ A.toLinearMap ∘ₗ (d1_coord H).symm.toLinearMap)
  have heq : d1_coord H' ∘ (fun x ↦ A (f x)) = M ∘ (d1_coord H ∘ f) := by
    funext x
    simp [M]
  unfold d1_flatDeriv
  rw [heq, mfderiv_comp b M.mdifferentiableAt hf, M.mfderiv_eq]
  show (d1_coord H').symm ((d1_coord H') (A ((d1_coord H).symm _))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end Holomorphic

section Polarized

variable {V' W : Type*} [AddCommGroup V'] [Module ℚ V'] [Module.Finite ℚ V']
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

/-- Rational conjugation commutes with the complexification of a rational equivalence. -/
theorem sigmaQ_baseChange_equiv (e : V' ≃ₗ[ℚ] W) (x : ℂ ⊗[ℚ] V') :
    sigmaQ W (LinearEquiv.baseChange ℚ ℂ V' W e x) =
      LinearEquiv.baseChange ℚ ℂ V' W e (sigmaQ V' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The complexified pulled-back form is the complexified form read through `e ⊗ ℂ`. -/
theorem baseChange_comp_equiv (e : V' ≃ₗ[ℚ] W) (Q : LinearMap.BilinForm ℚ W)
    (x y : ℂ ⊗[ℚ] V') :
    (Q.comp e.toLinearMap e.toLinearMap).baseChange ℂ x y =
      Q.baseChange ℂ (LinearEquiv.baseChange ℚ ℂ V' W e x)
        (LinearEquiv.baseChange ℚ ℂ V' W e y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul c w => rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']

/-- A polarized Hodge filtration pulled back along a rational linear equivalence is polarized. -/
theorem polarized_comap (e : V' ≃ₗ[ℚ] W) {n : ℤ} {Q : LinearMap.BilinForm ℚ W}
    {G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] W)} (h : d1_IsPolarizedFiltration n Q G) :
    d1_IsPolarizedFiltration n (Q.comp e.toLinearMap e.toLinearMap)
      (fun p ↦ (G p).comap (LinearEquiv.baseChange ℚ ℂ V' W e).toLinearMap) := by
  set eC := LinearEquiv.baseChange ℚ ℂ V' W e with heC
  have hσ : ∀ x, eC (sigmaQ V' x) = sigmaQ W (eC x) := fun x ↦
    (sigmaQ_baseChange_equiv e x).symm
  have hmapσ : ∀ K : Submodule ℂ (ℂ ⊗[ℚ] W),
      (K.comap eC.toLinearMap).map (sigmaQ V') = (K.map (sigmaQ W)).comap eC.toLinearMap := by
    intro K
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨eC y, hy, (hσ y).symm⟩
    · rintro ⟨z, hz, hzx⟩
      refine ⟨eC.symm z, ?_, ?_⟩
      · show eC (eC.symm z) ∈ K
        rw [LinearEquiv.apply_symm_apply]
        exact hz
      · apply eC.injective
        rw [hσ, LinearEquiv.apply_symm_apply]
        exact hzx
  have hcomap : ∀ K : Submodule ℂ (ℂ ⊗[ℚ] W),
      K.comap eC.toLinearMap = (Submodule.orderIsoMapComap eC).symm K := fun _ ↦ rfl
  obtain ⟨⟨hanti, ⟨a, ha⟩, ⟨c, hc⟩, hcompl⟩, hnd, hsymm, hr1, hr2⟩ := h
  refine ⟨⟨fun p q hpq ↦ Submodule.comap_mono (hanti hpq), ⟨a, ?_⟩, ⟨c, ?_⟩, fun p ↦ ?_⟩,
    ?_, fun x y ↦ hsymm _ _, fun p x hx y hy ↦ ?_, fun p q hpq x hx hx0 ↦ ?_⟩
  · show (G a).comap eC.toLinearMap = ⊤
    rw [ha, Submodule.comap_top]
  · show (G c).comap eC.toLinearMap = ⊥
    rw [hc, Submodule.comap_bot]
    exact LinearEquiv.ker eC
  · show IsCompl ((G p).comap eC.toLinearMap) (((G (n - p + 1)).comap eC.toLinearMap).map _)
    rw [hmapσ, hcomap, hcomap]
    exact (Submodule.orderIsoMapComap eC).symm.isCompl (hcompl p)
  · have h' := hnd.congr e.symm
    convert h' using 1
    ext x y
    simp [LinearMap.BilinForm.congr_apply]
  · rw [baseChange_comp_equiv]
    exact hr1 p _ hx _ hy
  · have hpiece : eC x ∈ d1_hodgePiece n G (p, q) := by
      simp only [d1_hodgePiece, hpq, if_true] at hx ⊢
      rw [hmapσ, ← Submodule.comap_inf] at hx
      exact hx
    rw [baseChange_comp_equiv, ← heC, hσ]
    exact hr2 p q hpq (eC x) hpiece ((LinearEquiv.map_ne_zero_iff eC).mpr hx0)

end Polarized

end VHSTransferProofs

namespace d1_PolarizedVHS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]

theorem transfer_holomorphic_aux (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B}
    (Φ : L'.FlatIso V.L) (p : ℤ) :
    L'.IsHolomorphicSubbundle E (V.transferF Φ p) := by
  intro b₁
  obtain ⟨U, hU, h₁, hUo, r, s, hs, hfr⟩ := V.holomorphic p b₁
  refine ⟨U, hU, h₁, hUo, r, fun i b ↦ (Φ.cEquiv b).symm (s i b), fun i ↦ ?_, fun b hb ↦ ?_⟩
  · have h := hs i
    unfold d1_LocalSystem.IsHolomorphicSectionOn at h ⊢
    rw [VHSTransferProofs.flatCoord_cEquiv_symm Φ U hU ⟨b₁, h₁⟩ (s i)]
    exact VHSTransferProofs.isHolomorphicOn_linear E
      (Φ.cEquiv (⟨b₁, h₁⟩ : U)).symm.toLinearMap h
  · obtain ⟨hli, hspan⟩ := hfr b hb
    refine ⟨hli.map' (Φ.cEquiv b).symm.toLinearMap (LinearEquiv.ker _), ?_⟩
    have himg : (Set.range fun i ↦ (Φ.cEquiv b).symm (s i b)) =
        ((Φ.cEquiv b).symm.toLinearMap) '' Set.range (fun i ↦ s i b) := by
      rw [← Set.range_comp]
      rfl
    rw [himg, Submodule.span_image, hspan]
    ext x
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm]
    exact Iff.rfl

theorem transfer_transversal_aux (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B}
    (Φ : L'.FlatIso V.L) :
    L'.IsTransversal E (V.transferF Φ) := by
  intro U hU hUo b₀ p s' hs' hsF b v
  have hhol : V.L.IsHolomorphicSectionOn E U hU b₀ (fun x ↦ Φ.cEquiv x (s' x)) := by
    have h := hs'
    unfold d1_LocalSystem.IsHolomorphicSectionOn at h ⊢
    rw [VHSTransferProofs.flatCoord_cEquiv Φ U hU b₀ s']
    exact VHSTransferProofs.isHolomorphicOn_linear E (Φ.cEquiv b₀).toLinearMap h
  have key := V.transversal U hU hUo b₀ p _ hhol (fun x ↦ hsF x) b v
  have hc : ContMDiffOn 𝓘(ℂ, E)
      𝓘(ℂ, Fin (Module.finrank ℂ (L'.cFiber b₀)) → ℂ) ω
      (d1_coord (L'.cFiber b₀) ∘ L'.flatCoord U hU b₀ s') U := hs'
  have hdiff := (hc.contMDiffAt (hUo.mem_nhds b.2)).mdifferentiableAt (by simp)
  show Φ.cEquiv b (L'.connection E U hU b₀ s' b v) ∈ V.F (p - 1) b
  convert key using 1
  unfold d1_LocalSystem.connection
  rw [VHSTransferProofs.flatCoord_cEquiv Φ U hU b₀ s',
    VHSTransferProofs.flatDeriv_linearEquiv E (Φ.cEquiv b₀) hdiff v,
    VHSTransferProofs.flatTransport_symm_cEquiv]

theorem transfer_flat_aux (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B}
    (Φ : L'.FlatIso V.L) (b b' : B) (γ : Path.Homotopic.Quotient b b') (x y : L'.fiber b) :
    V.transferQ Φ b' (L'.transport γ x) (L'.transport γ y) = V.transferQ Φ b x y := by
  show V.Q b' (Φ.equiv b' (L'.transport γ x)) (Φ.equiv b' (L'.transport γ y)) =
    V.Q b (Φ.equiv b x) (Φ.equiv b y)
  rw [← Φ.flat γ x, ← Φ.flat γ y]
  exact V.flat b b' γ _ _

theorem transfer_polarized_aux (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B}
    (Φ : L'.FlatIso V.L) (b : B) :
    d1_IsPolarizedFiltration V.weight (V.transferQ Φ b) (fun p ↦ V.transferF Φ p b) :=
  VHSTransferProofs.polarized_comap (Φ.equiv b) (V.polarized b)

theorem transferF_refl_aux (V : d1_PolarizedVHS E B) :
    V.transferF (d1_LocalSystem.FlatIso.refl V.L) = V.F := by
  funext p b
  ext x
  show (d1_LocalSystem.FlatIso.refl V.L).cEquiv b x ∈ V.F p b ↔ x ∈ V.F p b
  rw [VHSTransferProofs.refl_cEquiv_apply]

theorem transferQ_refl_aux (V : d1_PolarizedVHS E B) :
    V.transferQ (d1_LocalSystem.FlatIso.refl V.L) = V.Q := by
  funext b
  exact LinearMap.ext₂ fun _ _ ↦ rfl

end d1_PolarizedVHS

end HodgeLean.Foundations.Program
