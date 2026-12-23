module

public import HodgeLean.Foundations.Program.LimitMixedHodgeDefs
public import HodgeLean.Foundations.Program.MonodromyLinear
public import HodgeLean.Foundations.Program.LimitMixedHodgeTop2
public import HodgeLean.Foundations.Program.LimitMixedHodgeTop3
public import HodgeLean.Foundations.Program.LimitMixedHodgeTateLimit
public import HodgeLean.Foundations.Program.MonodromyLinearProofs
public import HodgeLean.Foundations.Program.LimitMixedHodgeLmhs
public import HodgeLean.Foundations.Program.LimitMixedHodgeBor2Polar

@[expose] public section

/-! # Degenerations over the punctured disc: proof obligations -/

noncomputable section

open CategoryTheory Manifold Filter Topology
open scoped TensorProduct ContDiff UpperHalfPlane

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section Rational

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem e1_level_of_isMixedHodge_aux {N : Module.End ℚ V} (hN : IsNilpotent N) {w a : ℤ} {k : ℕ}
    {F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)} (h : e1_IsMixedHodge (e1_weightFiltration N w) F)
    (ha : F a = ⊤) (hk : F (a + k + 1) = ⊥) :
    N ^ (k + 1) = 0 := by
  exact LimitMixedHodgeTop3.level_of_isMixedHodge hN h ha hk

end Rational

section Limits

variable {X H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]

theorem e1_subspaceTendsto_unique_aux {G : X → Submodule ℂ H} {l : Filter X} [l.NeBot]
    {A B : Submodule ℂ H} (hA : e1_SubspaceTendsto G l A) (hB : e1_SubspaceTendsto G l B) :
    A = B :=
  e1bor_subspaceTendsto_unique hA hB

end Limits

section Tate

theorem e1_tate_isMixedHodge_aux :
    e1_IsMixedHodge (e1_weightFiltration e1_tateN 1) e1_tateFiltration := by
  exact LimitMixedHodgeTop3.tate_isMixedHodge

theorem e1_tate_not_isMixedHodge_aux :
    ¬ e1_IsMixedHodge (e1_weightFiltration e1_tateN 1) e1_tateBadFiltration := by
  exact LimitMixedHodgeTop3.tateBad_not_isMixedHodge

end Tate

section Disc

variable (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)

theorem e1_monodromy_isometry_aux :
    ∀ x y, V.Q (e1_cover z₀) (e1_T V z₀ x) (e1_T V z₀ y) = V.Q (e1_cover z₀) x y := by
  intro x y
  exact V.flat _ _ (Path.Homotopic.Quotient.mk (e1_loop z₀)) x y

theorem e1_periodMap_vadd_aux (z : ℍ) (p : ℤ) :
    e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) p =
      (e1_periodMap V z₀ z p).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ) :=
  e1bor_periodMap_vadd V z₀ z p

theorem e1_untwisted_vadd_aux (z : ℍ) (p : ℤ) :
    e1_untwisted V z₀ ((1 : ℝ) +ᵥ z) p =
      (e1_untwisted V z₀ z p).map
        ((e1_expNil (e1_N V z₀) * (e1_monodromy V z₀).symm.toLinearMap).baseChange ℂ) := by
  rw [e1_untwisted, e1_periodMap_vadd_aux, e1_untwisted]
  have hz : (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    apply Complex.ext <;> simp [add_comm]
  rw [hz, LimitMixedHodgeTop2.twist_vadd _ (e1_monodromyLog_isNilpotent _) (z : ℂ)]
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  have hrat : Commute (e1_N V z₀) (e1_monodromy V z₀).symm.toLinearMap := by
    rw [commute_iff_eq]
    ext x
    apply (e1_monodromy V z₀).injective
    have hc := (LimitMixedHodgeTop2.commute_monodromyLog (e1_T V z₀)).eq
    change (e1_T V z₀) (e1_N V z₀ ((e1_monodromy V z₀).symm x)) =
      (e1_T V z₀) ((e1_monodromy V z₀).symm (e1_N V z₀ x))
    rw [show (e1_T V z₀) (e1_N V z₀ ((e1_monodromy V z₀).symm x)) =
      e1_N V z₀ ((e1_T V z₀) ((e1_monodromy V z₀).symm x)) by
        simpa [Module.End.mul_apply] using
          LinearMap.congr_fun hc ((e1_monodromy V z₀).symm x)]
    simp
  have hbase : Commute ((e1_N V z₀).baseChange ℂ)
      ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ) := by
    rw [commute_iff_eq, ← LinearMap.baseChange_mul, hrat.eq, LinearMap.baseChange_mul]
  have hcomm : Commute (e1_twist (e1_N V z₀) (z : ℂ))
      ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ) :=
    LimitMixedHodgeTop2.commute_expNil (hbase.smul_left (z : ℂ))
  rw [LinearMap.baseChange_mul, LimitMixedHodgeTop2.baseChange_expNil]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, Module.End.mul_apply]
  rw [show e1_twist (e1_N V z₀) (z : ℂ)
      (((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ) x) =
      ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ)
        (e1_twist (e1_N V z₀) (z : ℂ) x) by
    simpa [Module.End.mul_apply] using LinearMap.congr_fun hcomm.eq x]

theorem e1_untwisted_periodic_aux (hT : IsNilpotent (e1_T V z₀ - 1)) (z : ℍ) (p : ℤ) :
    e1_untwisted V z₀ ((1 : ℝ) +ᵥ z) p = e1_untwisted V z₀ z p := by
  rw [e1_untwisted_vadd_aux]
  have hlog : e1_N V z₀ = e1_logUnipotent (e1_T V z₀) := by
    simpa using e1_monodromyLog_eq (K := ℚ) (T := e1_T V z₀) one_pos
      (by simpa using hT)
  have hexp : e1_expNil (e1_N V z₀) = e1_T V z₀ := by
    rw [hlog]
    exact e1_expNil_logUnipotent hT
  have hprod : e1_expNil (e1_N V z₀) * (e1_monodromy V z₀).symm.toLinearMap = 1 := by
    ext x
    simp [hexp]
  rw [hprod]
  have hone : (1 : Module.End ℚ (V.L.fiber (e1_cover z₀))).baseChange ℂ = 1 := by
    ext x
    simp
  rw [hone]
  have hid : (e1_untwisted V z₀ z p).map
      (LinearMap.id : Module.End ℂ (V.L.cFiber (e1_cover z₀))) = e1_untwisted V z₀ z p :=
    Submodule.map_id _
  exact hid

theorem e1_monodromy_eigenvalue_norm_weightOne_aux (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue ((e1_T V z₀).baseChange ℂ) μ → ‖μ‖ = 1 :=
  e1bor_eigenvalue_norm V z₀ hw h0 fun z ↦ e1bor_periodMap_vadd V z₀ z 1

theorem e1_monodromy_quasiUnipotent_weightOne_aux (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    ∃ m : ℕ, 0 < m ∧ (e1_T V z₀ ^ m - 1) ^ 2 = 0 := by
  obtain ⟨m, hm, hnil⟩ := e1_quasiUnipotent_of_lattice hΛ
    (e1_monodromy_eigenvalue_norm_weightOne_aux V z₀ hw h0 hΛ)
  exact ⟨m, hm, e1bor_unipotent_sq V z₀ hw h0 (fun z ↦ e1bor_periodMap_vadd V z₀ z 1) hnil⟩

theorem e1_limitHodge_tendsto_weightOne_aux (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    ∀ p, e1_SubspaceTendsto (fun z ↦ e1_untwisted V z₀ z p) UpperHalfPlane.atImInfty
      (e1_limitHodge V z₀ p) := by
  intro p
  have hex := e1bor_limit_exists V z₀ hw h0 (fun z ↦ e1bor_periodMap_vadd V z₀ z 1)
    (e1_quasiUnipotent_of_lattice hΛ (e1_monodromy_eigenvalue_norm_weightOne_aux V z₀ hw h0 hΛ)) p
  rw [e1_limitHodge, dif_pos hex]
  exact hex.choose_spec

theorem e1_untwisted_approx_weightOne_aux (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    ∃ (m : ℕ) (C : ℝ), 0 < m ∧ e1_SubspaceApprox (fun z ↦ e1_untwisted V z₀ z 1)
      UpperHalfPlane.atImInfty (e1_limitHodge V z₀ 1)
      (fun z ↦ C * Real.exp (-2 * Real.pi * z.im / m)) := by
  obtain ⟨m, C, G, hm, hG⟩ := e1bor_untwisted_approx V z₀ hw h0
    (fun z ↦ e1bor_periodMap_vadd V z₀ z 1)
    (e1_quasiUnipotent_of_lattice hΛ (e1_monodromy_eigenvalue_norm_weightOne_aux V z₀ hw h0 hΛ))
  have hT := e1bor_subspaceTendsto_of_approx hG
    (e1bor_tendsto_exp_atImInfty (by exact_mod_cast hm) C)
  have heq := e1bor_subspaceTendsto_unique (e1_limitHodge_tendsto_weightOne_aux V z₀ hw h0 hΛ 1) hT
  exact ⟨m, C, hm, heq ▸ hG⟩

theorem e1_limitHodge_shape_weightOne_aux (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    (∀ p ≤ 0, e1_limitHodge V z₀ p = ⊤) ∧ (∀ p, 2 ≤ p → e1_limitHodge V z₀ p = ⊥) ∧
      Module.finrank ℂ (e1_limitHodge V z₀ 1) = Module.finrank ℂ (V.F 1 (e1_cover z₀)) :=
  e1bor2_limitHodge_shape V z₀ hw h0 (fun z ↦ e1bor_periodMap_vadd V z₀ z 1)
    (e1_quasiUnipotent_of_lattice hΛ (e1_monodromy_eigenvalue_norm_weightOne_aux V z₀ hw h0 hΛ))

theorem e1_limitHodge_isotropic_weightOne_aux (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    ∀ x ∈ e1_limitHodge V z₀ 1, ∀ y ∈ e1_limitHodge V z₀ 1,
      (V.Q (e1_cover z₀)).baseChange ℂ x y = 0 := by
  obtain ⟨L, -, -, -, -, hiso, -⟩ := e1bor2_limit_polarized V z₀ hw h0
    (fun z ↦ e1bor_periodMap_vadd V z₀ z 1)
    (e1_quasiUnipotent_of_lattice hΛ (e1_monodromy_eigenvalue_norm_weightOne_aux V z₀ hw h0 hΛ))
  exact hiso

theorem e1_limitMHS_weightOne_aux (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    e1_IsMixedHodge (e1_weightFiltration (e1_N V z₀) 1) (e1_limitHodge V z₀) :=
  e1bor2_limitMHS V z₀ hw h0 (fun z ↦ e1bor_periodMap_vadd V z₀ z 1)
    (e1_quasiUnipotent_of_lattice hΛ (e1_monodromy_eigenvalue_norm_weightOne_aux V z₀ hw h0 hΛ))

theorem e1_monodromyLog_sq_weightOne_aux (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    e1_N V z₀ ^ 2 = 0 := by
  obtain ⟨m, hm, hTm⟩ := e1_monodromy_quasiUnipotent_weightOne_aux V z₀ hw h0 hΛ
  have hTnil : IsNilpotent (e1_T V z₀ ^ m - 1) := ⟨2, hTm⟩
  rw [e1_N, e1_monodromyLog_eq_aux hm hTnil, smul_pow,
    LimitMixedHodgeLmhs_logUnipotent_sq_eq_zero hTm, smul_zero]

theorem e1_limitHodge_inf_range_weightOne_aux (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    e1_limitHodge V z₀ 1 ⊓ LinearMap.range ((e1_N V z₀).baseChange ℂ) = ⊥ := by
  let N := e1_N V z₀
  let W := e1_weightFiltration N 1
  let F := e1_limitHodge V z₀
  have hN : N ^ 2 = 0 := e1_monodromyLog_sq_weightOne_aux V z₀ hw h0 hΛ
  have hM := e1_limitMHS_weightOne_aux V z₀ hw h0 hΛ
  have hWm1 : W (-1) = ⊥ := by
    simpa [W] using e1_weightFiltration_weightOne_aux hN (-1)
  have hW0 : W 0 = LinearMap.range N := by
    simpa [W] using e1_weightFiltration_weightOne_aux hN 0
  have hgr0 : e1_grFiltration W F 0 0 = ⊤ := by
    unfold e1_grFiltration
    rw [show F 0 = ⊤ by exact (e1_limitHodge_shape_weightOne_aux V z₀ hw h0 hΛ).1 0 le_rfl]
    rw [Submodule.comap_top, Submodule.map_top, LinearMap.range_eq_top]
    exact LinearMap.baseChange_surjective _ (Submodule.mkQ_surjective _)
  have hgr1 : e1_grFiltration W F 0 1 = ⊥ := by
    have hc := (hM.graded 0).isCompl 1
    rw [show (0 : ℤ) - 1 + 1 = 0 by omega, hgr0, d1_map_sigmaQ_top] at hc
    simpa [W, F] using hc.inf_eq_bot
  rw [Submodule.eq_bot_iff]
  intro x hx
  rcases hx with ⟨hxF, hxN⟩
  rcases hxN with ⟨y, rfl⟩
  let Nr : V.L.fiber (e1_cover z₀) →ₗ[ℚ] W 0 :=
    { toFun := fun v ↦ ⟨N v, hW0.symm ▸ ⟨v, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add N _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul N _ _) }
  let z : ℂ ⊗[ℚ] W 0 := (Nr.baseChange ℂ) y
  have hzmap : (W 0).subtype.baseChange ℂ z = N.baseChange ℂ y := by
    clear hxF
    induction y using TensorProduct.inductionOn with
    | tmul c v => simp [z, Nr, LinearMap.baseChange_tmul]
    | add u v hu hv => simpa only [map_add, z] using congrArg₂ (.+.) hu hv
  have hzF : z ∈ (F 1).comap ((W 0).subtype.baseChange ℂ) := by
    change (W 0).subtype.baseChange ℂ z ∈ F 1
    rwa [hzmap]
  let q := (((W (-1)).comap (W 0).subtype).mkQ.baseChange ℂ)
  have hqz : q z ∈ e1_grFiltration W F 0 1 := by
    exact ⟨z, hzF, rfl⟩
  have hqz0 : q z = 0 := by
    rw [hgr1] at hqz
    exact hqz
  have hqinj : Function.Injective q := by
    apply Module.Flat.lTensor_preserves_injective_linearMap
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.ker_mkQ, hWm1, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _)
  have hz0 : z = 0 := hqinj (hqz0.trans (map_zero q).symm)
  rw [← hzmap, hz0, map_zero]

end Disc

section TateVariation

theorem e1_tateVHS_exists_aux :
    ∃ V : d1_PolarizedVHS ℂ e1_punctured, V.weight = 1 ∧ (∀ b, V.F 0 b = ⊤) ∧
      ∀ z₀ : ℍ, ∃ e : V.L.fiber (e1_cover z₀) ≃ₗ[ℚ] (Fin 2 → ℚ), e1_IsTateFrame V z₀ e :=
  LimitMixedHodgeTate.tateVHS_exists

variable (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
  (e : V.L.fiber (e1_cover z₀) ≃ₗ[ℚ] (Fin 2 → ℚ))

theorem e1_tateFrame_monodromyLog_aux (h : e1_IsTateFrame V z₀ e) :
    e.conj (e1_N V z₀) = e1_tateN ∧ e1_N V z₀ ≠ 0 := by
  have conj_mul (A B : Module.End ℚ (V.L.fiber (e1_cover z₀))) :
      e.conj (A * B) = e.conj A * e.conj B := by
    ext x
    simp [LinearEquiv.conj_apply]
  have conj_one : e.conj (1 : Module.End ℚ (V.L.fiber (e1_cover z₀))) = 1 := by
    ext x
    simp [LinearEquiv.conj_apply]
  have htate : (e1_tateT - 1) ^ 2 = 0 := by
    ext x i
    fin_cases i <;> fin_cases x <;>
      simp [e1_tateT, pow_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hTpow : (e1_T V z₀ - 1) ^ 2 = 0 := by
    apply (e.conj).injective
    rw [show e.conj ((e1_T V z₀ - 1) ^ 2) = (e.conj (e1_T V z₀ - 1)) ^ 2 by
      simp only [pow_two, conj_mul]]
    rw [map_sub, h.monodromy, conj_one, htate, map_zero]
  have hT : IsNilpotent (e1_T V z₀ - 1) := ⟨2, hTpow⟩
  have hlog : e1_monodromyLog (e1_T V z₀) = e1_logUnipotent (e1_T V z₀) := by
    simpa using e1_monodromyLog_eq (K := ℚ) (T := e1_T V z₀) one_pos
      (by simpa using hT)
  have hlogTate : e1_monodromyLog e1_tateT = e1_logUnipotent e1_tateT := by
    simpa using e1_monodromyLog_eq (K := ℚ) (T := e1_tateT) one_pos
      (show IsNilpotent (e1_tateT ^ 1 - 1) by
        simpa using (show IsNilpotent (e1_tateT - 1) from ⟨2, htate⟩))
  have hconjLog : e.conj (e1_logUnipotent (e1_T V z₀)) =
      e1_logUnipotent e1_tateT := by
    unfold e1_logUnipotent
    have hdim : Module.finrank ℚ (V.L.fiber (e1_cover z₀)) =
        Module.finrank ℚ (Fin 2 → ℚ) := LinearEquiv.finrank_eq e
    rw [hdim]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul]
    congr 1
    induction j + 1 with
    | zero => simp [conj_one]
    | succ n ih =>
      rw [pow_succ, pow_succ, conj_mul, map_sub, h.monodromy, conj_one, ih]
  have hmain : e.conj (e1_N V z₀) = e1_tateN := by
    change e.conj (e1_monodromyLog (e1_T V z₀)) = e1_tateN
    rw [hlog, hconjLog, ← hlogTate, e1_tate_monodromyLog]
  refine ⟨hmain, ?_⟩
  intro hzero
  rw [hzero, map_zero] at hmain
  have hne : e1_tateN ≠ 0 := by
    intro hz
    have := LinearMap.congr_fun hz (Pi.single 1 1)
    have hcoord := congrFun this 0
    simpa [e1_tateN, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hcoord
  exact hne hmain.symm

theorem e1_tateFrame_lattice_aux (h : e1_IsTateFrame V z₀ e) :
    e1_IsIntegralLattice (e1_T V z₀)
      ((e1_stdLattice 2).comap (e.toLinearMap.restrictScalars ℤ)) := by
  let Λ := (e1_stdLattice 2).comap (e.toLinearMap.restrictScalars ℤ)
  have hmap : Λ.map (e.toLinearMap.restrictScalars ℤ) = e1_stdLattice 2 := by
    rw [Submodule.map_comap_eq_self]
    intro y _
    exact ⟨e.symm y, e.apply_symm_apply y⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← Submodule.fg_map_iff (e.toLinearMap.restrictScalars ℤ) e.injective, hmap]
    exact Submodule.fg_span (Set.finite_range _)
  · have himage : (e : V.L.fiber (e1_cover z₀) → Fin 2 → ℚ) '' (Λ : Set _) =
        (e1_stdLattice 2 : Set _) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨e.symm y, by simpa [Λ], e.apply_symm_apply y⟩
    apply (Submodule.map_injective_of_injective e.injective)
    change (Submodule.span ℚ (Λ : Set _)).map e.toLinearMap =
      (⊤ : Submodule ℚ (V.L.fiber (e1_cover z₀))).map e.toLinearMap
    rw [Submodule.map_span]
    change Submodule.span ℚ ((e : V.L.fiber (e1_cover z₀) → Fin 2 → ℚ) '' (Λ : Set _)) =
      (⊤ : Submodule ℚ (V.L.fiber (e1_cover z₀))).map e.toLinearMap
    rw [himage, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]
    exact (e1_isIntegralLattice_one 2).span_eq
  · intro x hx
    change e (e1_T V z₀ x) ∈ e1_stdLattice 2
    rw [show e (e1_T V z₀ x) = e1_tateT (e x) by
      have := LinearMap.congr_fun h.monodromy (e x)
      simpa [LinearEquiv.conj_apply] using this]
    change e1_tateT (e x) ∈ e1_stdLattice 2
    change e x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℚ (Fin 2))) at hx
    refine Submodule.span_induction (p := fun y _ ↦ e1_tateT y ∈ e1_stdLattice 2)
      ?_ (by simp) ?_ ?_ hx
    · rintro y ⟨i, rfl⟩
      fin_cases i
      · change e1_tateT (Pi.basisFun ℚ (Fin 2) 0) ∈ e1_stdLattice 2
        rw [show e1_tateT (Pi.basisFun ℚ (Fin 2) 0) = Pi.basisFun ℚ (Fin 2) 0 by
          ext j; fin_cases j <;> simp [e1_tateT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
        exact Submodule.subset_span (Set.mem_range_self 0)
      · change e1_tateT (Pi.basisFun ℚ (Fin 2) 1) ∈ e1_stdLattice 2
        rw [show e1_tateT (Pi.basisFun ℚ (Fin 2) 1) =
          Pi.basisFun ℚ (Fin 2) 0 + Pi.basisFun ℚ (Fin 2) 1 by
          ext j; fin_cases j <;> simp [e1_tateT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
        exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self 0))
          (Submodule.subset_span (Set.mem_range_self 1))
    · intro x y _ _ hx hy
      simpa using Submodule.add_mem _ hx hy
    · intro n x _ hx
      change e1_tateT ((n : ℚ) • x) ∈ e1_stdLattice 2
      rw [map_smul]
      exact Submodule.smul_mem (e1_stdLattice 2) n hx

theorem e1_tateFrame_limitHodge_aux (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (h : e1_IsTateFrame V z₀ e) (p : ℤ) :
    (e1_limitHodge V z₀ p).map (LinearEquiv.baseChange ℚ ℂ _ _ e).toLinearMap =
      e1_tateFiltration p :=
  LimitMixedHodgeTate.limitHodge_eq V z₀ e hw h0 h p

end TateVariation

end HodgeLean.Foundations.Program
