module

public import HodgeLean.Foundations.PositivePolarization
public import HodgeLean.Blocks.Weil.WeilTheorem

@[expose] public section

noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 2048
open scoped TensorProduct
open HodgeLean.Foundations
namespace HodgeLean.Foundations.Program

theorem cq_rank_two_positive {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (b : Module.Basis (Fin 2) ℚ V) (I : Module.End ℝ (ℝ ⊗[ℚ] V))
    (hI : I ∘ₗ I = -LinearMap.id) :
    ∃ ω : ⋀[ℚ]^2 V, p1_IsPositive ω I := by
  let B := b.baseChange ℝ
  let a := B.repr (I (B 0)) 0
  let c := B.repr (I (B 0)) 1
  let t := B.repr (I (B 1)) 0
  let d := B.repr (I (B 1)) 1
  have h0 : I (B 0) = a • B 0 + c • B 1 := by
    simpa only [Fin.sum_univ_two] using (B.sum_repr (I (B 0))).symm
  have h1 : I (B 1) = t • B 0 + d • B 1 := by
    simpa only [Fin.sum_univ_two] using (B.sum_repr (I (B 1))).symm
  have hsq := LinearMap.congr_fun hI (B 0)
  change I (I (B 0)) = -(B 0) at hsq
  rw [h0, map_add, map_smul, map_smul, h0, h1] at hsq
  have ha : a * a + c * t = -1 := by
    simpa only [map_add, map_smul, map_neg, B.repr_self, Finsupp.smul_apply,
      Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul,
      mul_one, mul_zero, add_zero] using congrArg (fun v => B.repr v 0) hsq
  have hc0 : c ≠ 0 := by intro hc; rw [hc, zero_mul, add_zero] at ha; nlinarith [sq_nonneg a]
  have hac : a * c + c * d = 0 := by
    simpa only [map_add, map_smul, map_neg, B.repr_self, Finsupp.smul_apply,
      Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul,
      mul_one, mul_zero, zero_add, neg_zero] using congrArg (fun v => B.repr v 1) hsq
  have hd : d = -a := by
    have hmul : c * (a + d) = 0 := by nlinarith [hac]
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hmul).resolve_left hc0)
  have hdet : a * d - t * c = 1 := by rw [hd]; nlinarith [ha]
  let ω := exteriorPower.ιMulti ℚ 2 ![b 0, b 1]
  have hcontract (φ : Module.Dual ℝ (ℝ ⊗[ℚ] V)) :
      p1_realContract ω φ = φ (B 0) • B 1 - φ (B 1) • B 0 := by
    simpa only [B, Module.Basis.baseChange_apply] using p1l_realContract_ιMulti (b 0) (b 1) φ
  have hinv (φ ψ : Module.Dual ℝ (ℝ ⊗[ℚ] V)) :
      (ψ ∘ₗ I) (p1_realContract ω (φ ∘ₗ I)) = ψ (p1_realContract ω φ) := by
    rw [hcontract, hcontract]
    simp only [LinearMap.comp_apply, map_sub, map_smul, h0, h1, map_add, smul_eq_mul]
    calc
      _ = (a * d - t * c) * (φ (B 0) * ψ (B 1) - φ (B 1) * ψ (B 0)) := by ring
      _ = _ := by rw [hdet, one_mul]
  have hval (φ : Module.Dual ℝ (ℝ ⊗[ℚ] V)) :
      φ (p1_realContract ω (φ ∘ₗ I)) =
        c * (φ (B 1))^2 - t * (φ (B 0))^2 + 2*a*φ (B 0)*φ (B 1) := by
    rw [hcontract]
    simp only [LinearMap.comp_apply, map_sub, map_smul, h0, h1, map_add, smul_eq_mul]
    rw [hd]
    ring
  have hnonzero (φ : Module.Dual ℝ (ℝ ⊗[ℚ] V)) (hφ : φ ≠ 0) :
      0 < (c * φ (B 1) + a * φ (B 0))^2 + (φ (B 0))^2 := by
    by_contra h
    have hx : φ (B 0) = 0 := by nlinarith [sq_nonneg (c * φ (B 1) + a * φ (B 0)), sq_nonneg (φ (B 0))]
    have hy : φ (B 1) = 0 := by
      have : c * φ (B 1) = 0 := by rw [hx] at h; nlinarith [sq_nonneg (c * φ (B 1))]
      exact (mul_eq_zero.mp this).resolve_left hc0
    apply hφ
    apply B.ext
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have hid (φ : Module.Dual ℝ (ℝ ⊗[ℚ] V)) :
      c * φ (p1_realContract ω (φ ∘ₗ I)) =
        (c * φ (B 1) + a * φ (B 0))^2 + (φ (B 0))^2 := by
    rw [hval]
    linear_combination -(φ (B 0))^2 * ha
  rcases lt_or_gt_of_ne hc0 with hc | hc
  · refine ⟨-ω, ?_, ?_⟩
    · intro φ ψ
      simp only [p1l_realContract_neg, LinearMap.neg_apply, map_neg, hinv]
    · intro φ hφ
      have hp := hnonzero φ hφ
      rw [← hid] at hp
      simp only [p1l_realContract_neg, LinearMap.neg_apply, map_neg]
      exact neg_pos.mpr (neg_of_mul_pos_right hp hc.le)
  · refine ⟨ω, hinv, ?_⟩
    intro φ hφ
    exact pos_of_mul_pos_right ((hid φ).symm ▸ hnonzero φ hφ) hc.le



theorem cq_product_negative_of_three {idx : Type*} [Fintype idx] (d : idx → ℚ)
    (hd : ∀ i, d i ≠ 0) (hc : {i | d i < 0}.ncard = 3) :
    ∏ i, d i < 0 := by
  classical
  let S := Finset.univ.filter (fun i => d i < 0)
  have hcard : S.card = 3 := by
    have he : (↑S : Set idx) = {i | d i < 0} := by
      ext i
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_setOf_eq]
    simpa only [← he, Set.ncard_coe_finset] using hc
  have hp : 0 < ∏ i ∈ S, -d i := by
    apply Finset.prod_pos
    intro i hi
    exact neg_pos.mpr (Finset.mem_filter.mp hi).2
  have hn : ∏ i ∈ S, d i < 0 := by
    have he := Finset.prod_neg (s := S) d
    rw [hcard] at he
    norm_num at he
    rw [he] at hp
    linarith
  have hr : 0 < ∏ i ∈ Finset.univ.filter (fun i => ¬d i < 0), d i := by
    apply Finset.prod_pos
    intro i hi
    exact lt_of_le_of_ne (le_of_not_gt (Finset.mem_filter.mp hi).2) (hd i).symm
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => d i < 0) d]
  exact mul_neg_of_neg_of_pos hn hr


theorem cq_topExteriorPower_sup_le_wedgeType {E : Type*}
    [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (P Q : Submodule ℂ E) (hdis : P ⊓ Q = ⊥) :
    LinearMap.range
        (exteriorPower.map (Module.finrank ℂ P + Module.finrank ℂ Q) (P ⊔ Q).subtype) ≤
      HodgeBlocks.wedgeType P Q (Module.finrank ℂ P) (Module.finrank ℂ Q) := by
  let k := Module.finrank ℂ P
  let l := Module.finrank ℂ Q
  have hfin : Module.finrank ℂ ↥(P ⊔ Q) = k + l := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [hdis, finrank_bot, add_zero] at h
    omega
  change LinearMap.range (exteriorPower.map (k + l) (P ⊔ Q).subtype) ≤
    HodgeBlocks.wedgeType P Q k l
  let f : ↥P × ↥Q →ₗ[ℂ] ↥(P ⊔ Q) :=
    { toFun := fun x => ⟨x.1.1 + x.2.1,
        Submodule.add_mem _ (Submodule.mem_sup_left x.1.2) (Submodule.mem_sup_right x.2.2)⟩
      map_add' := by intros; ext; simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := by intros; ext; simp }
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨p, q⟩ ⟨p', q'⟩ heq
      have hsum : p.1 + q.1 = p'.1 + q'.1 := by
        have := congrArg Subtype.val heq
        simpa [f] using this
      have hpq : p.1 - p'.1 ∈ P ⊓ Q := ⟨P.sub_mem p.2 p'.2, by
        have heq : p.1 - p'.1 = -(q.1 - q'.1) := by
          apply eq_neg_of_add_eq_zero_left
          calc
            (p.1 - p'.1) + (q.1 - q'.1) = (p.1 + q.1) - (p'.1 + q'.1) := by abel
            _ = 0 := sub_eq_zero.mpr hsum
        rw [heq]
        exact Q.neg_mem (Q.sub_mem q.2 q'.2)⟩
      have hp0 : p.1 - p'.1 = 0 := by
        rw [hdis, Submodule.mem_bot] at hpq
        exact hpq
      have hp_eq : p = p' := Subtype.ext (sub_eq_zero.mp hp0)
      have hq_eq : q = q' := by
        apply Subtype.ext
        rw [hp_eq] at hsum
        exact add_left_cancel hsum
      simp [hp_eq, hq_eq]
    · rintro ⟨x, hx⟩
      rcases Submodule.mem_sup.mp hx with ⟨p, hp, q, hq, rfl⟩
      exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), rfl⟩
  let e : (↥P × ↥Q) ≃ₗ[ℂ] ↥(P ⊔ Q) := LinearEquiv.ofBijective f hf
  let bP : Module.Basis (Fin k) ℂ P := Module.finBasis ℂ P
  let bQ : Module.Basis (Fin l) ℂ Q := Module.finBasis ℂ Q
  let b : Module.Basis (Fin (k + l)) ℂ ↥(P ⊔ Q) :=
    ((bP.prod bQ).map e).reindex finSumFinEquiv
  intro x hx
  rcases hx with ⟨y, rfl⟩
  let s : Set.powersetCard (Fin (k + l)) (k + l) :=
    ⟨Finset.univ, by simp⟩
  letI : Unique (Set.powersetCard (Fin (k + l)) (k + l)) :=
    { default := s
      uniq := fun t => Subtype.ext (Finset.eq_univ_of_card t.1 (by simp [t.2])) }
  have hs (i : Fin (k + l)) : Set.powersetCard.ofFinEmbEquiv.symm s i = i := by
    exact congrFun (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono.eq_id i
  let c := (b.exteriorPower (k + l)).repr y s
  have hy : y = c • b.exteriorPower (k + l) s := by
    symm
    simpa [c, show (default : Set.powersetCard (Fin (k + l)) (k + l)) = s from
      Subsingleton.elim _ _] using
      (b.exteriorPower (k + l)).sum_repr y
  rw [hy, map_smul]
  apply Submodule.smul_mem
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  have hm := DFunLike.congr_fun
    (exteriorPower.map_comp_ιMulti (P ⊔ Q).subtype)
    (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)
  have hm' : exteriorPower.map (k + l) (P ⊔ Q).subtype
      (exteriorPower.ιMulti ℂ (k + l)
        (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) =
      exteriorPower.ιMulti ℂ (k + l)
        ((P ⊔ Q).subtype ∘ b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
    simpa using hm
  rw [hm']
  have hargs :
      (P ⊔ Q).subtype ∘ b ∘ Set.powersetCard.ofFinEmbEquiv.symm s =
        Fin.append (fun i => (bP i : E)) (fun i => (bQ i : E)) := by
    funext i
    simp only [Function.comp_apply]
    rw [hs]
    generalize hj : finSumFinEquiv.symm i = j
    have hi : i = finSumFinEquiv j := by
      rw [← hj, finSumFinEquiv.apply_symm_apply]
    subst i
    rw [show b (finSumFinEquiv j) = ((bP.prod bQ).map e) j by simp [b]]
    cases j with
    | inl i => simp [e, f]
    | inr i =>
      rw [finSumFinEquiv_apply_right, Fin.append_right]
      simp [e, f]
  rw [hargs]
  exact HodgeBlocks.ιMulti_append_mem_wedgeType P Q k l
    (fun i => (bP i : E)) (fun i => (bP i).2)
    (fun i => (bQ i : E)) (fun i => (bQ i).2)


end HodgeLean.Foundations.Program
