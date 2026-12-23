module

public import HodgeLean.Foundations.HSUCandidateHodgeDefs

public import HodgeLean.Foundations.HSUCandidateHodgeProofsPart1

@[expose] public section

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] HodgeLean.Foundations.SchurWeyl.dualAddCommGroup

namespace HodgeLean.Foundations

open WeilPower SchurWeyl
open scoped TensorProduct

section CMHodge

abbrev hsuBu (j : Fin 12) : ℂ ⊗[ℚ] (Fin 12 → ℚ) := (1 : ℂ) ⊗ₜ Pi.single j (1 : ℚ)

theorem hsuB_tmul_eq (c : ℂ) (j : Fin 12) :
    c ⊗ₜ[ℚ] (Pi.single j (1 : ℚ) : Fin 12 → ℚ) = c • hsuBu j := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem hsuB_vec_eq (k : Fin 6) :
    hsuPeriodVec k = (hsuPeriodSign k * root) • hsuBu ⟨2 * k.val, by omega⟩ +
      hsuBu ⟨2 * k.val + 1, by omega⟩ := by
  rw [hsuPeriodVec, hsuB_tmul_eq]

theorem hsuB_vecBar_eq (k : Fin 6) :
    hsuPeriodVecBar k = (-(hsuPeriodSign k * root)) • hsuBu ⟨2 * k.val, by omega⟩ +
      hsuBu ⟨2 * k.val + 1, by omega⟩ := by
  rw [hsuPeriodVecBar, hsuB_tmul_eq]

/-- The `j`-th coordinate of a vector of `ℂ ⊗[ℚ] ℚ¹²`. -/
def hsuBcrd (j : Fin 12) : ℂ ⊗[ℚ] (Fin 12 → ℚ) →ₗ[ℂ] ℂ :=
  (TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ).toLinearMap ∘ₗ
    ((LinearMap.proj j : (Fin 12 → ℚ) →ₗ[ℚ] ℚ).baseChange ℂ)

theorem hsuBcrd_u (j i : Fin 12) : hsuBcrd j (hsuBu i) = if i = j then 1 else 0 := by
  simp [hsuBcrd, Pi.single_apply, eq_comm]

theorem hsuBcrd_vec (i l : Fin 6) :
    hsuBcrd ⟨2 * i.val + 1, by omega⟩ (hsuPeriodVec l) = if l = i then 1 else 0 := by
  rw [hsuB_vec_eq, map_add, map_smul, hsuBcrd_u, hsuBcrd_u]
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem hsuBcrd_vecBar (i l : Fin 6) :
    hsuBcrd ⟨2 * i.val + 1, by omega⟩ (hsuPeriodVecBar l) = if l = i then 1 else 0 := by
  rw [hsuB_vecBar_eq, map_add, map_smul, hsuBcrd_u, hsuBcrd_u]
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem hsuB_linearIndependent_of_crd (v : Fin 6 → ℂ ⊗[ℚ] (Fin 12 → ℚ))
    (hv : ∀ i l, hsuBcrd ⟨2 * i.val + 1, by omega⟩ (v l) = if l = i then 1 else 0) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (hsuBcrd ⟨2 * i.val + 1, by omega⟩) hg
  simpa [map_sum, hv] using h

theorem hsuB_linearIndependent_vec : LinearIndependent ℂ hsuPeriodVec :=
  hsuB_linearIndependent_of_crd _ hsuBcrd_vec

theorem hsuB_linearIndependent_vecBar : LinearIndependent ℂ hsuPeriodVecBar :=
  hsuB_linearIndependent_of_crd _ hsuBcrd_vecBar


theorem hsuB_sign_ne_zero (k : Fin 6) : hsuPeriodSign k ≠ 0 := by
  unfold hsuPeriodSign; split_ifs <;> norm_num

theorem hsuB_u_mem_sup (j : Fin 12) :
    hsuBu j ∈ Submodule.span ℂ (Set.range hsuPeriodVec) ⊔
      Submodule.span ℂ (Set.range hsuPeriodVecBar) := by
  set k : Fin 6 := ⟨j.val / 2, by omega⟩ with hk
  have hf : hsuPeriodVec k ∈ Submodule.span ℂ (Set.range hsuPeriodVec) ⊔
      Submodule.span ℂ (Set.range hsuPeriodVecBar) :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨k, rfl⟩)
  have hfb : hsuPeriodVecBar k ∈ Submodule.span ℂ (Set.range hsuPeriodVec) ⊔
      Submodule.span ℂ (Set.range hsuPeriodVecBar) :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩)
  have hε := hsuB_sign_ne_zero k
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h
  · have hj : j = ⟨2 * k.val, by omega⟩ := Fin.ext (by simp only [hk]; omega)
    have : hsuBu j = (2 * hsuPeriodSign k * root)⁻¹ • (hsuPeriodVec k - hsuPeriodVecBar k) := by
      rw [hj, hsuB_vec_eq, hsuB_vecBar_eq, add_sub_add_right_eq_sub, ← sub_smul, smul_smul,
        show (2 * hsuPeriodSign k * root)⁻¹ * (hsuPeriodSign k * root - -(hsuPeriodSign k * root)) =
          1 by field_simp [root_ne_zero]; ring, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (sub_mem hf hfb)
  · have hj : j = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp only [hk]; omega)
    have : hsuBu j = (2 : ℂ)⁻¹ • (hsuPeriodVec k + hsuPeriodVecBar k) := by
      rw [hj, hsuB_vec_eq, hsuB_vecBar_eq, add_add_add_comm, ← add_smul, add_neg_cancel,
        zero_smul, zero_add, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (add_mem hf hfb)

theorem hsuB_sup_eq_top :
    Submodule.span ℂ (Set.range hsuPeriodVec) ⊔ Submodule.span ℂ (Set.range hsuPeriodVecBar) = ⊤ := by
  rw [eq_top_iff, ← (Algebra.TensorProduct.basis ℂ (Pi.basisFun ℚ (Fin 12))).span_eq,
    Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [Algebra.TensorProduct.basis_apply, Pi.basisFun_apply]
  exact hsuB_u_mem_sup j

theorem hsuB_finrank_total : Module.finrank ℂ (ℂ ⊗[ℚ] (Fin 12 → ℚ)) = 12 := by
  rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem hsuB_isCompl :
    IsCompl (Submodule.span ℂ (Set.range hsuPeriodVec))
      (Submodule.span ℂ (Set.range hsuPeriodVecBar)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ (Set.range hsuPeriodVec))
    (Submodule.span ℂ (Set.range hsuPeriodVecBar))
  rw [hsuB_sup_eq_top, finrank_top, hsuB_finrank_total,
    finrank_span_eq_card hsuB_linearIndependent_vec,
    finrank_span_eq_card hsuB_linearIndependent_vecBar, Fintype.card_fin] at h
  refine ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega)),
    codisjoint_iff.mpr hsuB_sup_eq_top⟩

theorem spec_hsuCMHodge_isInternal_aux : DirectSum.IsInternal hsuCMHodge :=
  isInternal_pair hsuB_isCompl (by simp)

theorem spec_hsuCMHodge_pure_aux : ∀ p q : ℤ, p + q ≠ 1 → hsuCMHodge (p, q) = ⊥ := by
  intro p q h
  have h1 : ((p, q) : ℤ × ℤ) ≠ (1, 0) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have h2 : ((p, q) : ℤ × ℤ) ≠ (0, 1) := by simp only [ne_eq, Prod.mk.injEq]; omega
  simp only [hsuCMHodge, h1, h2, ite_false]

theorem hsuB_sign_conj (k : Fin 6) : starRingEnd ℂ (hsuPeriodSign k) = hsuPeriodSign k := by
  unfold hsuPeriodSign; split_ifs <;> simp

theorem hsuB_conj_vec (k : Fin 6) :
    complexConj (Fin 12 → ℚ) (hsuPeriodVec k) = hsuPeriodVecBar k := by
  rw [hsuPeriodVec, hsuPeriodVecBar, map_add, complexConj_tmul, complexConj_tmul, map_mul,
    hsuB_sign_conj, conj_root, map_one]
  ring_nf

theorem hsuB_conj_vecBar (k : Fin 6) :
    complexConj (Fin 12 → ℚ) (hsuPeriodVecBar k) = hsuPeriodVec k := by
  rw [hsuPeriodVec, hsuPeriodVecBar, map_add, complexConj_tmul, complexConj_tmul, map_neg, map_mul,
    hsuB_sign_conj, conj_root, map_one]
  ring_nf


theorem hsuB_conj_span {v w : Fin 6 → ℂ ⊗[ℚ] (Fin 12 → ℚ)}
    (hvw : ∀ k, complexConj (Fin 12 → ℚ) (v k) = w k) {x : ℂ ⊗[ℚ] (Fin 12 → ℚ)}
    (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    complexConj (Fin 12 → ℚ) x ∈ Submodule.span ℂ (Set.range w) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    rw [hvw]
    exact Submodule.subset_span ⟨k, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [complexConj_smul]; exact Submodule.smul_mem _ _ hy

theorem spec_hsuCMHodge_conj_aux :
    ∀ p q : ℤ, ∀ x ∈ hsuCMHodge (p, q),
      complexConj (Fin 12 → ℚ) x ∈ hsuCMHodge (q, p) := by
  intro p q x hx
  by_cases h1 : ((p, q) : ℤ × ℤ) = (1, 0)
  · simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [hsuCMHodge, ite_true] at hx
    simp only [hsuCMHodge, Prod.mk.injEq, ite_true]
    simpa using hsuB_conj_span hsuB_conj_vec hx
  · by_cases h2 : ((p, q) : ℤ × ℤ) = (0, 1)
    · simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [hsuCMHodge, Prod.mk.injEq, ite_true] at hx
      simpa [hsuCMHodge] using hsuB_conj_span hsuB_conj_vecBar (by simpa using hx)
    · simp only [hsuCMHodge, h1, h2, ite_false, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact Submodule.zero_mem _

theorem hsuB_J_ev (k : Fin 6) :
    hsuJ (Pi.single (⟨2 * k.val, by omega⟩ : Fin 12) (1 : ℚ)) =
      Pi.single (⟨2 * k.val + 1, by omega⟩ : Fin 12) (1 : ℚ) := by
  rw [hsuJ_apply]
  funext i
  fin_cases k <;> fin_cases i <;> simp

theorem hsuB_J_od (k : Fin 6) :
    hsuJ (Pi.single (⟨2 * k.val + 1, by omega⟩ : Fin 12) (1 : ℚ)) =
      (-3 : ℚ) • Pi.single (⟨2 * k.val, by omega⟩ : Fin 12) (1 : ℚ) := by
  rw [hsuJ_apply]
  funext i
  fin_cases k <;> fin_cases i <;> simp

theorem hsuB_qsmul (q : ℚ) (x : ℂ ⊗[ℚ] (Fin 12 → ℚ)) : q • x = (q : ℂ) • x :=
  (Rat.cast_smul_eq_qsmul ℂ q x).symm

theorem hsuB_sign_sq (k : Fin 6) : hsuPeriodSign k * hsuPeriodSign k = 1 := by
  unfold hsuPeriodSign; split_ifs <;> norm_num

theorem hsuB_root_mul_root : root * root = -3 := by rw [← sq, root_sq]

theorem hsuB_JC_ev (k : Fin 6) :
    hsuJ.baseChange ℂ (hsuBu ⟨2 * k.val, by omega⟩) = hsuBu ⟨2 * k.val + 1, by omega⟩ := by
  rw [LinearMap.baseChange_tmul, hsuB_J_ev]

theorem hsuB_JC_od (k : Fin 6) :
    hsuJ.baseChange ℂ (hsuBu ⟨2 * k.val + 1, by omega⟩) =
      (-3 : ℂ) • hsuBu ⟨2 * k.val, by omega⟩ := by
  rw [LinearMap.baseChange_tmul, hsuB_J_od, TensorProduct.tmul_smul, hsuB_qsmul]
  norm_num

theorem hsuB_J_vec (k : Fin 6) :
    hsuJ.baseChange ℂ (hsuPeriodVec k) = (hsuPeriodSign k * root) • hsuPeriodVec k := by
  have h1 := hsuB_sign_sq k
  have h2 := hsuB_root_mul_root
  rw [hsuB_vec_eq, map_add, map_smul, hsuB_JC_ev, hsuB_JC_od, smul_add, smul_smul]
  rw [add_comm]
  congr 1
  congr 1
  linear_combination (-(root * root)) * h1 - h2

theorem hsuB_J_vecBar (k : Fin 6) :
    hsuJ.baseChange ℂ (hsuPeriodVecBar k) = (-(hsuPeriodSign k * root)) • hsuPeriodVecBar k := by
  have h1 := hsuB_sign_sq k
  have h2 := hsuB_root_mul_root
  rw [hsuB_vecBar_eq, map_add, map_smul, hsuB_JC_ev, hsuB_JC_od, smul_add, smul_smul]
  rw [add_comm]
  congr 1
  congr 1
  linear_combination (-(root * root)) * h1 - h2

theorem hsuB_J_span {v : Fin 6 → ℂ ⊗[ℚ] (Fin 12 → ℚ)} (c : Fin 6 → ℂ)
    (hv : ∀ k, hsuJ.baseChange ℂ (v k) = c k • v k) {x : ℂ ⊗[ℚ] (Fin 12 → ℚ)}
    (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    hsuJ.baseChange ℂ x ∈ Submodule.span ℂ (Set.range v) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

theorem spec_hsuCMHodge_J_aux :
    ∀ pq : ℤ × ℤ, ∀ x ∈ hsuCMHodge pq, hsuJ.baseChange ℂ x ∈ hsuCMHodge pq := by
  intro pq x hx
  simp only [hsuCMHodge] at hx ⊢
  split_ifs at hx ⊢
  · exact hsuB_J_span _ hsuB_J_vec hx
  · exact hsuB_J_span _ hsuB_J_vecBar hx
  · rw [(Submodule.mem_bot ℂ).mp hx, map_zero]
    exact Submodule.zero_mem _


theorem hsuB_hodge_one_zero :
    hsuCMHodge (1, 0) = Submodule.span ℂ (Set.range hsuPeriodVec) := by
  simp [hsuCMHodge]

theorem hsuB_inf_eigenspace (μ : ℂ) (S : Finset (Fin 6))
    (hS : ∀ k, k ∈ S ↔ hsuPeriodSign k * root = μ) :
    Submodule.span ℂ (Set.range hsuPeriodVec) ⊓ Module.End.eigenspace (hsuJ.baseChange ℂ) μ =
      Submodule.span ℂ (Set.range fun k : S => hsuPeriodVec k) := by
  apply le_antisymm
  · rintro x ⟨hx, hxμ⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hxμ
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
    have hzero : ∀ k, c k * (hsuPeriodSign k * root - μ) = 0 := by
      have h := hxμ
      simp only [map_sum, map_smul, hsuB_J_vec, smul_smul, Finset.smul_sum] at h
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
      simp only [← sub_smul] at h
      intro k
      have := (Fintype.linearIndependent_iff.mp hsuB_linearIndependent_vec) _ h k
      linear_combination this
    have hc : ∀ k ∉ S, c k = 0 := by
      intro k hk
      have h1 : hsuPeriodSign k * root - μ ≠ 0 := sub_ne_zero.mpr ((hS k).not.mp hk)
      exact (mul_eq_zero.mp (hzero k)).resolve_right h1
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => by rw [hc k hk, zero_smul]),
      ← Finset.sum_coe_sort]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hsuB_J_vec, (hS k).mp k.2]

theorem hsuB_finrank_inf_eigenspace (μ : ℂ) (S : Finset (Fin 6))
    (hS : ∀ k, k ∈ S ↔ hsuPeriodSign k * root = μ) :
    Module.finrank ℂ ↥(Submodule.span ℂ (Set.range hsuPeriodVec) ⊓
      Module.End.eigenspace (hsuJ.baseChange ℂ) μ) = S.card := by
  rw [hsuB_inf_eigenspace μ S hS]
  exact (finrank_span_eq_card (hsuB_linearIndependent_vec.comp _ Subtype.val_injective)).trans
    (Fintype.card_coe S)

theorem spec_hsuCMHodge_weilType_aux :
    Module.finrank ℂ ↥(hsuCMHodge (1, 0) ⊓ Module.End.eigenspace (hsuJ.baseChange ℂ) root) = 3 ∧
      Module.finrank ℂ
        ↥(hsuCMHodge (1, 0) ⊓ Module.End.eigenspace (hsuJ.baseChange ℂ) (-root)) = 3 := by
  have hr := root_ne_zero
  rw [hsuB_hodge_one_zero]
  constructor
  · rw [hsuB_finrank_inf_eigenspace root {3, 4, 5}]
    · rfl
    · intro k
      fin_cases k <;> simp [hsuPeriodSign, hr, neg_eq_iff_add_eq_zero, ← two_mul]
  · rw [hsuB_finrank_inf_eigenspace (-root) {0, 1, 2}]
    · rfl
    · intro k
      fin_cases k <;> simp [hsuPeriodSign, hr, eq_neg_iff_add_eq_zero, ← two_mul]

theorem hsuB_E_u (i j : Fin 12) :
    hsuE.baseChange ℂ (hsuBu i) (hsuBu j) = (hsuE (Pi.single i 1) (Pi.single j 1) : ℂ) := by
  simp [LinearMap.BilinForm.baseChange_tmul]

theorem hsuB_E_ev_od (k l : Fin 6) :
    hsuE (Pi.single (⟨2 * k.val, by omega⟩ : Fin 12) (1 : ℚ))
      (Pi.single (⟨2 * l.val + 1, by omega⟩ : Fin 12) (1 : ℚ)) =
      if k = l then hsuWeights k else 0 := by
  rw [hsuE_apply]
  fin_cases k <;> fin_cases l <;> simp [hsuWeights]


theorem hsuB_E_ev_ev (k l : Fin 6) :
    hsuE (Pi.single (⟨2 * k.val, by omega⟩ : Fin 12) (1 : ℚ))
      (Pi.single (⟨2 * l.val, by omega⟩ : Fin 12) (1 : ℚ)) = 0 := by
  rw [hsuE_apply]
  fin_cases k <;> fin_cases l <;> simp

theorem hsuB_E_od_od (k l : Fin 6) :
    hsuE (Pi.single (⟨2 * k.val + 1, by omega⟩ : Fin 12) (1 : ℚ))
      (Pi.single (⟨2 * l.val + 1, by omega⟩ : Fin 12) (1 : ℚ)) = 0 := by
  rw [hsuE_apply]
  fin_cases k <;> fin_cases l <;> simp

theorem hsuB_E_od_ev (k l : Fin 6) :
    hsuE (Pi.single (⟨2 * k.val + 1, by omega⟩ : Fin 12) (1 : ℚ))
      (Pi.single (⟨2 * l.val, by omega⟩ : Fin 12) (1 : ℚ)) =
      if k = l then -hsuWeights k else 0 := by
  rw [hsuE_apply]
  fin_cases k <;> fin_cases l <;> simp [hsuWeights]

theorem hsuB_E_vec_vec (k l : Fin 6) :
    hsuE.baseChange ℂ (hsuPeriodVec k) (hsuPeriodVec l) = 0 := by
  rw [hsuB_vec_eq, hsuB_vec_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hsuB_E_u,
    hsuB_E_ev_ev, hsuB_E_od_od, hsuB_E_ev_od, hsuB_E_od_ev, smul_eq_mul]
  split_ifs with h
  · subst h; push_cast; ring
  · simp

theorem spec_hsuCMHodge_isotropic_aux :
    ∀ x ∈ hsuCMHodge (1, 0), ∀ y ∈ hsuCMHodge (1, 0), hsuE.baseChange ℂ x y = 0 := by
  intro x hx y hy
  simp only [hsuCMHodge, ite_true] at hx hy
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy
  simp [map_sum, LinearMap.sum_apply, hsuB_E_vec_vec]


theorem hsuB_E_vec_vecBar (k l : Fin 6) :
    hsuE.baseChange ℂ (hsuPeriodVec k) (hsuPeriodVecBar l) =
      if k = l then 2 * hsuPeriodSign k * root * (hsuWeights k : ℂ) else 0 := by
  rw [hsuB_vec_eq, hsuB_vecBar_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hsuB_E_u,
    hsuB_E_ev_ev, hsuB_E_od_od, hsuB_E_ev_od, hsuB_E_od_ev, smul_eq_mul]
  split_ifs with h
  · subst h; push_cast; ring
  · simp

/-- The positive weight `-ε_k w_k` of block `k` in the second Riemann relation. -/
def hsuBq (k : Fin 6) : ℝ := ![1, 1, 1, 1, 1, 2] k

theorem hsuBq_pos (k : Fin 6) : 0 < hsuBq k := by
  fin_cases k <;> simp [hsuBq]

theorem hsuB_I_E_coeff (k : Fin 6) :
    Complex.I * (2 * hsuPeriodSign k * root * (hsuWeights k : ℂ)) =
      ((2 * Real.sqrt 3 * hsuBq k : ℝ) : ℂ) := by
  have h : Complex.I * root = -(Real.sqrt 3 : ℂ) := by
    rw [root, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have h' : Complex.I * (2 * hsuPeriodSign k * root * (hsuWeights k : ℂ)) =
      2 * hsuPeriodSign k * (hsuWeights k : ℂ) * (Complex.I * root) := by ring
  rw [h', h]
  fin_cases k <;> (simp [hsuPeriodSign, hsuWeights, hsuBq]; try ring)

theorem spec_hsuCMHodge_positive_aux :
    ∀ x ∈ hsuCMHodge (1, 0), x ≠ 0 →
      0 < (Complex.I * hsuE.baseChange ℂ x (complexConj (Fin 12 → ℚ) x)).re := by
  intro x hx hx0
  rw [hsuB_hodge_one_zero] at hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  have hconj : complexConj (Fin 12 → ℚ) (∑ k, c k • hsuPeriodVec k) =
      ∑ k, starRingEnd ℂ (c k) • hsuPeriodVecBar k := by
    simp only [map_sum, complexConj_smul, hsuB_conj_vec]
  have hE : Complex.I * hsuE.baseChange ℂ (∑ k, c k • hsuPeriodVec k)
      (∑ k, starRingEnd ℂ (c k) • hsuPeriodVecBar k) =
      ((∑ k, Complex.normSq (c k) * (2 * Real.sqrt 3 * hsuBq k) : ℝ) : ℂ) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      hsuB_E_vec_vecBar, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_mul, ← hsuB_I_E_coeff, ← Complex.mul_conj]
    ring
  rw [hconj, hE, Complex.ofReal_re]
  have hc : ∃ k, c k ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (by simp [h])
  obtain ⟨k, hk⟩ := hc
  refine Finset.sum_pos' (fun i _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
  · exact mul_nonneg (Complex.normSq_nonneg _)
      (mul_nonneg (by positivity) (hsuBq_pos i).le)
  · exact mul_pos (Complex.normSq_pos.mpr hk)
      (mul_pos (by positivity) (hsuBq_pos k))

theorem hsuB_torus_apply (x : Fin 12 → ℚ) :
    hsuCMTorus x = ![3 * x 1, -x 0, 3 * x 3, -x 2, 3 * x 5, -x 4, -3 * x 7, x 6, -3 * x 9, x 8,
      -3 * x 11, x 10] := by
  funext i
  fin_cases i <;>
    simp [hsuCMTorus, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      hsuCMTorus₁₂, hsuJ₁₂]

theorem hsuB_T_ev (k : Fin 6) :
    hsuCMTorus (Pi.single (⟨2 * k.val, by omega⟩ : Fin 12) (1 : ℚ)) =
      (if k.val < 3 then -1 else 1 : ℚ) • Pi.single (⟨2 * k.val + 1, by omega⟩ : Fin 12) (1 : ℚ) := by
  rw [hsuB_torus_apply]
  funext i
  fin_cases k <;> fin_cases i <;> simp

theorem hsuB_T_od (k : Fin 6) :
    hsuCMTorus (Pi.single (⟨2 * k.val + 1, by omega⟩ : Fin 12) (1 : ℚ)) =
      (if k.val < 3 then 3 else -3 : ℚ) • Pi.single (⟨2 * k.val, by omega⟩ : Fin 12) (1 : ℚ) := by
  rw [hsuB_torus_apply]
  funext i
  fin_cases k <;> fin_cases i <;> simp

theorem hsuB_TC_ev (k : Fin 6) :
    hsuCMTorus.baseChange ℂ (hsuBu ⟨2 * k.val, by omega⟩) =
      hsuPeriodSign k • hsuBu ⟨2 * k.val + 1, by omega⟩ := by
  rw [LinearMap.baseChange_tmul, hsuB_T_ev, TensorProduct.tmul_smul, hsuB_qsmul, hsuPeriodSign]
  split_ifs <;> norm_num

theorem hsuB_TC_od (k : Fin 6) :
    hsuCMTorus.baseChange ℂ (hsuBu ⟨2 * k.val + 1, by omega⟩) =
      (-3 * hsuPeriodSign k) • hsuBu ⟨2 * k.val, by omega⟩ := by
  rw [LinearMap.baseChange_tmul, hsuB_T_od, TensorProduct.tmul_smul, hsuB_qsmul, hsuPeriodSign]
  split_ifs <;> norm_num

theorem hsuB_T_vec (k : Fin 6) :
    hsuCMTorus.baseChange ℂ (hsuPeriodVec k) = root • hsuPeriodVec k := by
  have h1 := hsuB_sign_sq k
  have h2 := hsuB_root_mul_root
  rw [hsuB_vec_eq, map_add, map_smul, hsuB_TC_ev, hsuB_TC_od, smul_add, smul_smul,
    smul_smul]
  rw [add_comm]
  congr 1
  · congr 1
    linear_combination -hsuPeriodSign k * h2
  · congr 1
    linear_combination root * h1

theorem hsuB_T_vecBar (k : Fin 6) :
    hsuCMTorus.baseChange ℂ (hsuPeriodVecBar k) = (-root) • hsuPeriodVecBar k := by
  have h1 := hsuB_sign_sq k
  have h2 := hsuB_root_mul_root
  rw [hsuB_vecBar_eq, map_add, map_smul, hsuB_TC_ev, hsuB_TC_od, smul_add, smul_smul,
    smul_smul]
  rw [add_comm]
  congr 1
  · congr 1
    linear_combination -hsuPeriodSign k * h2
  · congr 1
    linear_combination -root * h1

theorem hsuB_sqrt3_ne_zero : (Real.sqrt 3 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))

theorem hsuB_eq_on_span {v : Fin 6 → ℂ ⊗[ℚ] (Fin 12 → ℚ)}
    (f g : Module.End ℂ (ℂ ⊗[ℚ] (Fin 12 → ℚ))) (h : ∀ k, f (v k) = g (v k))
    {x : ℂ ⊗[ℚ] (Fin 12 → ℚ)} (hx : x ∈ Submodule.span ℂ (Set.range v)) : f x = g x := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  simp only [map_sum, map_smul, h]

theorem spec_hsuCMHodge_gradingOperator_eq_aux :
    gradingOperator hsuCMHodge spec_hsuCMHodge_isInternal_aux =
      ((Real.sqrt 3 : ℂ)⁻¹) • hsuCMTorus.baseChange ℂ := by
  have hs : (Real.sqrt 3 : ℂ)⁻¹ * root = Complex.I := by
    rw [root]; field_simp [hsuB_sqrt3_ne_zero]
  refine linearMap_ext_of_isInternal spec_hsuCMHodge_isInternal_aux fun pq x hx => ?_
  obtain ⟨p, q⟩ := pq
  rw [gradingOperator_apply_of_mem _ _ hx]
  simp only [hsuCMHodge] at hx
  split_ifs at hx with h1 h2
  · simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    refine hsuB_eq_on_span ((Complex.I * (((1 : ℤ) : ℂ) - ((0 : ℤ) : ℂ))) • LinearMap.id) _
      (fun k => ?_) hx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hsuB_T_vec, smul_smul, hs, LinearMap.id_apply]
    norm_num
  · simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    refine hsuB_eq_on_span ((Complex.I * (((0 : ℤ) : ℂ) - ((1 : ℤ) : ℂ))) • LinearMap.id) _
      (fun k => ?_) hx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hsuB_T_vecBar, smul_smul, mul_neg, hs,
      LinearMap.id_apply]
    norm_num
  · rw [(Submodule.mem_bot ℂ).mp hx]
    simp


theorem hsuB_torus_comp_J : hsuCMTorus.comp hsuJ = hsuJ.comp hsuCMTorus := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hsuB_torus_apply, hsuJ_apply, hsuJ_apply,
    hsuB_torus_apply]
  funext i
  fin_cases i <;> simp

theorem hsuB_torus_skew (x y : Fin 12 → ℚ) :
    hsuE (hsuCMTorus x) y = -hsuE x (hsuCMTorus y) := by
  rw [hsuE_apply, hsuE_apply, hsuB_torus_apply, hsuB_torus_apply]
  simp
  ring

theorem hsuB_torus_baseChange_skew (x y : ℂ ⊗[ℚ] (Fin 12 → ℚ)) :
    hsuE.baseChange ℂ (hsuCMTorus.baseChange ℂ x) y =
      -hsuE.baseChange ℂ x (hsuCMTorus.baseChange ℂ y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', neg_add]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy', neg_add]
    | tmul b y =>
      simp only [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, hsuB_torus_skew,
        neg_smul]

/-- The `√-3` eigenvector `√-3 e₂ₖ + e₂ₖ₊₁` of `J_ℂ` in block `k`. -/
def hsuBg (k : Fin 6) : ℂ ⊗[ℚ] (Fin 12 → ℚ) :=
  root • hsuBu ⟨2 * k.val, by omega⟩ + hsuBu ⟨2 * k.val + 1, by omega⟩

theorem hsuB_J_g (k : Fin 6) : hsuJ.baseChange ℂ (hsuBg k) = root • hsuBg k := by
  have h2 := hsuB_root_mul_root
  rw [hsuBg, map_add, map_smul, hsuB_JC_ev, hsuB_JC_od, smul_add, smul_smul, add_comm, h2]

theorem hsuB_T_g (k : Fin 6) :
    hsuCMTorus.baseChange ℂ (hsuBg k) = (hsuPeriodSign k * root) • hsuBg k := by
  have h2 := hsuB_root_mul_root
  rw [hsuBg, map_add, map_smul, hsuB_TC_ev, hsuB_TC_od, smul_add, smul_smul, smul_smul,
    add_comm]
  congr 1
  · congr 1
    linear_combination -hsuPeriodSign k * h2
  · congr 1
    ring

theorem hsuBcrd_g (i l : Fin 6) :
    hsuBcrd ⟨2 * i.val + 1, by omega⟩ (hsuBg l) = if l = i then 1 else 0 := by
  rw [hsuBg, map_add, map_smul, hsuBcrd_u, hsuBcrd_u]
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

abbrev hsuBW := Module.End.eigenspace (hsuJ.baseChange ℂ) root

abbrev hsuBSplit := polarizedSplitting hsuE spec_hsuE_nondegenerate hsuJ
  spec_hsuJ_sq spec_hsuE_skew

theorem hsuB_finrank_W : Module.finrank ℂ hsuBW = 6 := by
  have h := hsuBSplit.finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Module.finrank_prod, Subspace.dual_finrank_eq] at h
  change Module.finrank ℂ (Module.End.eigenspace (hsuJ.baseChange ℂ) root) = 6
  omega

def hsuBgW (k : Fin 6) : hsuBW :=
  ⟨hsuBg k, Module.End.mem_eigenspace_iff.mpr (hsuB_J_g k)⟩

theorem hsuB_linearIndependent_gW : LinearIndependent ℂ hsuBgW :=
  LinearIndependent.of_comp hsuBW.subtype (hsuB_linearIndependent_of_crd _ hsuBcrd_g)

def hsuBbW : Module.Basis (Fin 6) ℂ hsuBW :=
  basisOfLinearIndependentOfCardEqFinrank hsuB_linearIndependent_gW
    (by rw [Fintype.card_fin, hsuB_finrank_W])

theorem hsuB_firstBlock_apply (X : Module.End ℂ (ℂ ⊗[ℚ] (Fin 12 → ℚ))) (x : hsuBW)
    (hX : X x ∈ hsuBW) :
    firstBlock hsuBW (hsuBSplit.conj X) x = ⟨X x, hX⟩ := by
  have h1 : hsuBSplit.symm (x, 0) = (x : ℂ ⊗[ℚ] (Fin 12 → ℚ)) := by
    rw [polarizedSplitting_symm_apply, map_zero]
    simp
  have h2 : hsuBSplit (X x) = (⟨X x, hX⟩, 0) :=
    polarizedSplitting_pos _ _ _ _ _ ⟨X x, hX⟩
  simp only [firstBlock, LinearMap.comp_apply, LinearEquiv.conj_apply, LinearMap.inl_apply,
    LinearEquiv.coe_coe, h1, h2, LinearMap.fst_apply]

theorem spec_hsuCMHodge_gradingOperator_mem_complexSU_aux :
    gradingOperator hsuCMHodge spec_hsuCMHodge_isInternal_aux ∈
      complexSU hsuE spec_hsuE_nondegenerate hsuJ spec_hsuJ_sq spec_hsuE_skew := by
  rw [spec_hsuCMHodge_gradingOperator_eq_aux,
    mem_complexSU _ _ _ _ _ spec_hsuE_isAlt_aux]
  set s : ℂ := (Real.sqrt 3 : ℂ)⁻¹
  have hcomm : (hsuCMTorus.baseChange ℂ).comp (hsuJ.baseChange ℂ) =
      (hsuJ.baseChange ℂ).comp (hsuCMTorus.baseChange ℂ) := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hsuB_torus_comp_J]
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, hcomm]
  · intro x y
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, map_smul,
      hsuB_torus_baseChange_skew, smul_neg]
  · have hW : ∀ k, (s • hsuCMTorus.baseChange ℂ) (hsuBbW k : ℂ ⊗[ℚ] (Fin 12 → ℚ)) ∈ hsuBW := by
      intro k
      rw [Module.End.mem_eigenspace_iff, ← LinearMap.comp_apply, LinearMap.comp_smul, ← hcomm,
        ← LinearMap.smul_comp, LinearMap.comp_apply, Module.End.mem_eigenspace_iff.mp
          (hsuBbW k).2, map_smul]
    have hval : ∀ k, firstBlock hsuBW (hsuBSplit.conj (s • hsuCMTorus.baseChange ℂ))
        (hsuBbW k) = (s * (hsuPeriodSign k * root)) • hsuBbW k := by
      intro k
      rw [hsuB_firstBlock_apply _ _ (hW k)]
      apply Subtype.ext
      simp only [hsuBbW, coe_basisOfLinearIndependentOfCardEqFinrank, hsuBgW,
        LinearMap.smul_apply, hsuB_T_g, smul_smul, SetLike.val_smul]
    rw [LinearMap.trace_eq_matrix_trace ℂ hsuBbW, Matrix.trace]
    simp only [Matrix.diag, LinearMap.toMatrix_apply, hval]
    simp only [map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    simp [Fin.sum_univ_succ, hsuPeriodSign]

theorem spec_hsuWeilTriple_hodge_hsuCMHodge_aux :
    ∀ i, (hsuWeilTriple i).2 ∈
      LieModule.maxTrivSubmodule ℚ (hodgeLieAlgebra hsuCMHodge spec_hsuCMHodge_isInternal_aux)
        (MixedTensorOfType (Fin 12 → ℚ) (hsuWeilTriple i).1) := by
  refine (spec_hodge_iff_gradingOperator_mem_mixedTensorStabilizer_aux hsuWeilTriple).mpr ?_
  rw [spec_mixedTensorStabilizer_hsuWeilTriple_aux, LieSubalgebra.mem_toSubmodule]
  exact spec_hsuCMHodge_gradingOperator_mem_complexSU_aux

theorem spec_hodgeLieAlgebra_hsuCMHodge_aux :
    (hodgeLieAlgebra hsuCMHodge spec_hsuCMHodge_isInternal_aux).toSubmodule = ℚ ∙ hsuCMTorus := by
  have hC := spec_hsuCMHodge_gradingOperator_eq_aux
  have hs : ((Real.sqrt 3 : ℂ)⁻¹) ≠ 0 := by
    refine inv_ne_zero ?_
    rw [Complex.ofReal_ne_zero]
    positivity
  have hle : hodgeLieAlgebra hsuCMHodge spec_hsuCMHodge_isInternal_aux ≤
      lineLieSubalgebra hsuCMTorus := by
    refine hodgeLieAlgebra_le _ _ ?_
    rw [hC]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨hsuCMTorus, Submodule.mem_span_singleton_self hsuCMTorus, rfl⟩)
  have hT0 : hsuCMTorus ≠ 0 := by
    intro h
    have h1 := congrArg (fun f : Module.End ℚ (Fin 12 → ℚ) => f (Pi.single 1 1) 0) h
    simp [hsuCMTorus, hsuCMTorus₁₂, hsuJ₁₂, Matrix.toLin'_apply, Matrix.mulVec_single] at h1
  have hne : (hodgeLieAlgebra hsuCMHodge spec_hsuCMHodge_isInternal_aux).toSubmodule ≠ ⊥ := by
    intro hbot
    have hmem :=
      gradingOperator_mem_span_hodgeLieAlgebra hsuCMHodge spec_hsuCMHodge_isInternal_aux
    rw [hbot, Submodule.bot_coe, Set.image_singleton, LinearMap.baseChange_zero,
      Submodule.span_zero_singleton, Submodule.mem_bot, hC, smul_eq_zero] at hmem
    rcases hmem with h | h
    · exact hs h
    · exact hT0 (LinearMap.baseChangeHom_injective (R := ℚ) (S := ℂ) (M := Fin 12 → ℚ)
        (N := Fin 12 → ℚ) (by simpa using h))
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rw [finrank_span_singleton hT0, Nat.one_le_iff_ne_zero]
  intro h0
  exact hne (Submodule.finrank_eq_zero.mp h0)

theorem spec_hsuCMHodge_hSU_fails_aux :
    complexSpan (hodgeLieAlgebra hsuCMHodge spec_hsuCMHodge_isInternal_aux).toSubmodule ≠
      (complexSU hsuE spec_hsuE_nondegenerate hsuJ spec_hsuJ_sq spec_hsuE_skew).toSubmodule := by
  intro h
  have h35 := spec_finrank_hsu_complexSU
  rw [← h, spec_hodgeLieAlgebra_hsuCMHodge_aux] at h35
  have hle : complexSpan (ℚ ∙ hsuCMTorus) ≤ ℂ ∙ hsuCMTorus.baseChange ℂ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hX
    refine Submodule.mem_span_singleton.mpr ⟨(a : ℂ), ?_⟩
    dsimp only
    rw [LinearMap.baseChange_smul, ← Rat.cast_smul_eq_qsmul ℂ]
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank ℂ (ℂ ∙ hsuCMTorus.baseChange ℂ) ≤ 1 := by
    simpa using finrank_span_le_card ({hsuCMTorus.baseChange ℂ} : Set _)
  have h3 := h1.trans h2
  omega

end CMHodge

section Assembly

variable {H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] (Fin 12 → ℚ))} {hH : DirectSum.IsInternal H}

theorem spec_hsu_hodgeLieAlgebra_le_complexSU_aux
    (ht : ∀ i, (hsuWeilTriple i).2 ∈ LieModule.maxTrivSubmodule ℚ (hodgeLieAlgebra H hH)
      (MixedTensorOfType (Fin 12 → ℚ) (hsuWeilTriple i).1)) :
    complexSpan (hodgeLieAlgebra H hH).toSubmodule ≤
      (complexSU hsuE spec_hsuE_nondegenerate hsuJ spec_hsuJ_sq spec_hsuE_skew).toSubmodule := by
  rw [← spec_mixedTensorStabilizer_hsuWeilTriple_aux]
  exact spec_hodgeLieAlgebra_le_mixedTensorStabilizer hsuWeilTriple ht

theorem spec_hsu_hSU_of_weilTriple_and_generators_aux {m : ℕ}
    (g : Fin m → Module.End ℂ (ℂ ⊗[ℚ] (Fin 12 → ℚ)))
    (ht : ∀ i, (hsuWeilTriple i).2 ∈ LieModule.maxTrivSubmodule ℚ (hodgeLieAlgebra H hH)
      (MixedTensorOfType (Fin 12 → ℚ) (hsuWeilTriple i).1))
    (hgenerate : (complexSU hsuE spec_hsuE_nondegenerate hsuJ spec_hsuJ_sq
      spec_hsuE_skew).toSubmodule ≤ Submodule.span ℂ (Set.range g))
    (hg : ∀ i, g i ∈ complexSpan (hodgeLieAlgebra H hH).toSubmodule) :
    complexSpan (hodgeLieAlgebra H hH).toSubmodule =
      (complexSU hsuE spec_hsuE_nondegenerate hsuJ spec_hsuJ_sq spec_hsuE_skew).toSubmodule := by
  exact spec_hSU_of_mixedTensorStabilizer_and_generators hsuWeilTriple _ g ht
    spec_mixedTensorStabilizer_hsuWeilTriple_aux hgenerate hg

end Assembly

end HodgeLean.Foundations
