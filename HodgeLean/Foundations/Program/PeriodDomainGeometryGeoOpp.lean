module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoTop
public import HodgeLean.Foundations.Program.VariationHodge

@[expose] public section

/-!
# Opposite flags

A `Q_ℂ`-isometry `φ` for which `x ↦ Q_ℂ(x, σφx)` is anisotropic carries every flag `G` of the
compact dual to the opposite flag `σφ(G)`. Such an isometry is built from a basis in normal form:
an orthonormal basis for a symmetric form, a symplectic basis for an alternating one.
-/

noncomputable section

open Module Set
open scoped TensorProduct ComplexConjugate

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

section Symplectic

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  (B : LinearMap.BilinForm ℂ M)

/-- Symplectic families spanning a nondegenerate subspace of an alternating form. -/
theorem PeriodDomainGeometryGeo_symplectic_aux (hanti : ∀ x y, B x y = -B y x) :
    ∀ k, ∀ K : Submodule ℂ M, finrank ℂ K = k → (∀ x ∈ K, (∀ y ∈ K, B x y = 0) → x = 0) →
      ∃ (m : ℕ) (e f : Fin m → M), (∀ i, e i ∈ K) ∧ (∀ i, f i ∈ K) ∧
        (∀ i j, B (e i) (f j) = if i = j then 1 else 0) ∧ (∀ i j, B (e i) (e j) = 0) ∧
        (∀ i j, B (f i) (f j) = 0) ∧ K ≤ Submodule.span ℂ (range e ∪ range f) := by
  have hself : ∀ x, B x x = 0 := fun x ↦ by
    have := hanti x x
    linear_combination this / 2
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro K hk hK
  by_cases hK0 : K = ⊥
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    rw [hK0]; exact bot_le
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  obtain ⟨y₀, hy₀K, hxy₀⟩ : ∃ y ∈ K, B x y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (hK x hxK h)
  set y := (B x y₀)⁻¹ • y₀ with hydef
  have hyK : y ∈ K := K.smul_mem _ hy₀K
  have hxy : B x y = 1 := by
    rw [hydef, map_smul, smul_eq_mul, inv_mul_cancel₀ hxy₀]
  have hyx : B y x = -1 := by rw [hanti, hxy]
  let K' : Submodule ℂ M := K ⊓ LinearMap.ker (B x) ⊓ LinearMap.ker (B y)
  have hK'mem : ∀ z, z ∈ K' ↔ z ∈ K ∧ B x z = 0 ∧ B y z = 0 := by
    intro z
    simp only [K', Submodule.mem_inf, LinearMap.mem_ker, and_assoc]
  have hdec : ∀ z ∈ K, z + (B y z) • x - (B x z) • y ∈ K' := by
    intro z hz
    rw [hK'mem]
    refine ⟨K.sub_mem (K.add_mem hz (K.smul_mem _ hxK)) (K.smul_mem _ hyK), ?_, ?_⟩
    · simp only [map_sub, map_add, map_smul, smul_eq_mul, hself, hxy]
      ring
    · simp only [map_sub, map_add, map_smul, smul_eq_mul, hself, hyx]
      ring
  have hlt : finrank ℂ K' < k := by
    rw [← hk]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inf_le_left.trans inf_le_left) ?_)
    intro h
    have : x ∈ K' := h ▸ hxK
    rw [hK'mem, hyx] at this
    exact absurd this.2.2 (by norm_num)
  have hK'nd : ∀ z ∈ K', (∀ w ∈ K', B z w = 0) → z = 0 := by
    intro z hz hzw
    rw [hK'mem] at hz
    apply hK z hz.1
    intro u hu
    have h := hzw _ (hdec u hu)
    have hzx : B z x = 0 := by rw [hanti, hz.2.1, neg_zero]
    have hzy : B z y = 0 := by rw [hanti, hz.2.2, neg_zero]
    simpa only [map_sub, map_add, map_smul, smul_eq_mul, hzx, hzy, mul_zero, add_zero,
      sub_zero] using h
  obtain ⟨m, e', f', he', hf', hef, hee, hff, hspan⟩ := ih _ hlt K' rfl hK'nd
  have hxe : ∀ i, B x (e' i) = 0 := fun i ↦ ((hK'mem _).mp (he' i)).2.1
  have hxf : ∀ i, B x (f' i) = 0 := fun i ↦ ((hK'mem _).mp (hf' i)).2.1
  have hye : ∀ i, B y (e' i) = 0 := fun i ↦ ((hK'mem _).mp (he' i)).2.2
  have hyf : ∀ i, B y (f' i) = 0 := fun i ↦ ((hK'mem _).mp (hf' i)).2.2
  refine ⟨m + 1, Fin.cons x e', Fin.cons y f', fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_,
    fun i j ↦ ?_, fun i j ↦ ?_, ?_⟩
  · refine Fin.cases hxK (fun i ↦ ((hK'mem _).mp (he' i)).1) i
  · refine Fin.cases hyK (fun i ↦ ((hK'mem _).mp (hf' i)).1) i
  · refine Fin.cases (Fin.cases ?_ (fun j ↦ ?_) j) (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) j) i
    · simp [hxy]
    · simp [hxf, (Fin.succ_ne_zero j).symm]
    · simp [hanti (e' i), hye, (Fin.succ_ne_zero i)]
    · simp [hef]
  · refine Fin.cases (Fin.cases ?_ (fun j ↦ ?_) j) (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) j) i
    · simp [hself]
    · simp [hxe]
    · simp [hanti (e' i), hxe]
    · simp [hee]
  · refine Fin.cases (Fin.cases ?_ (fun j ↦ ?_) j) (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) j) i
    · simp [hself]
    · simp [hyf]
    · simp [hanti (f' i), hyf]
    · simp [hff]
  · intro u hu
    have hsub : Submodule.span ℂ (range e' ∪ range f') ≤
        Submodule.span ℂ (range (Fin.cons x e' : Fin (m + 1) → M) ∪ range (Fin.cons y f')) := by
      apply Submodule.span_mono
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨i.succ, by simp⟩
      · exact Or.inr ⟨i.succ, by simp⟩
    have hx : x ∈ Submodule.span ℂ (range (Fin.cons x e' : Fin (m + 1) → M) ∪
        range (Fin.cons y f')) := Submodule.subset_span (Or.inl ⟨0, by simp⟩)
    have hy : y ∈ Submodule.span ℂ (range (Fin.cons x e' : Fin (m + 1) → M) ∪
        range (Fin.cons y f')) := Submodule.subset_span (Or.inr ⟨0, by simp⟩)
    have hu' := hsub (hspan (hdec u hu))
    have : u = (u + (B y u) • x - (B x u) • y) - (B y u) • x + (B x u) • y := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hu' (Submodule.smul_mem _ _ hx))
      (Submodule.smul_mem _ _ hy)

/-- **Symplectic bases.** A nondegenerate alternating form has a symplectic basis. -/
theorem PeriodDomainGeometryGeo_symplectic_basis (hanti : ∀ x y, B x y = -B y x)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ (m : ℕ) (b : Basis (Fin m ⊕ Fin m) ℂ M),
      (∀ i j, B (b (.inl i)) (b (.inr j)) = if i = j then 1 else 0) ∧
      (∀ i j, B (b (.inl i)) (b (.inl j)) = 0) ∧ (∀ i j, B (b (.inr i)) (b (.inr j)) = 0) := by
  obtain ⟨m, e, f, -, -, hef, hee, hff, hspan⟩ :=
    PeriodDomainGeometryGeo_symplectic_aux B hanti _ ⊤ rfl fun x _ hx ↦ hnd x fun y ↦ hx y trivial
  have hli : LinearIndependent ℂ (Sum.elim e f) := by
    classical
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hfe : ∀ i j, B (f i) (e j) = -(if j = i then 1 else 0) := fun i j ↦ by rw [hanti, hef]
    rintro (i | i)
    · have h := congrArg (fun z ↦ B z (f i)) hg
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_smul,
        LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hef, hff,
        mul_zero, Finset.sum_const_zero, add_zero, map_zero, LinearMap.zero_apply] at h
      simpa [mul_ite] using h
    · have h := congrArg (fun z ↦ B (e i) z) hg
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_smul,
        smul_eq_mul, hef, hee, mul_zero, Finset.sum_const_zero, zero_add, map_zero] at h
      simpa [mul_ite, eq_comm] using h
  have hsp : ⊤ ≤ Submodule.span ℂ (range (Sum.elim e f)) := by
    rw [Set.Sum.elim_range]; exact hspan
  let b := Basis.mk hli hsp
  refine ⟨m, b, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> simp [b, hef, hee, hff]

end Symplectic

section Hermitian

variable (Q : LinearMap.BilinForm ℚ V)

/-- In a basis adapted to `φ`, the form `x ↦ Q_ℂ(x, σφx)` is the standard Hermitian form. -/
theorem PeriodDomainGeometryGeo_form_sigma_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ (ℂ ⊗[ℚ] V)) (φ : Module.End ℂ (ℂ ⊗[ℚ] V))
    (hb : ∀ k l, Q.baseChange ℂ (b k) (sigmaQ V (φ (b l))) = if k = l then 1 else 0)
    (x : ℂ ⊗[ℚ] V) :
    Q.baseChange ℂ x (sigmaQ V (φ x)) = ∑ k, b.repr x k * conj (b.repr x k) := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, hb]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
    simp only [mul_ite, mul_one, mul_zero, ite_eq_right_iff]
    intro h
    exact absurd h hlk) (by simp)]
  simp [mul_comm]

theorem PeriodDomainGeometryGeo_form_sigma_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ (ℂ ⊗[ℚ] V)) (φ : Module.End ℂ (ℂ ⊗[ℚ] V))
    (hb : ∀ k l, Q.baseChange ℂ (b k) (sigmaQ V (φ (b l))) = if k = l then 1 else 0)
    {x : ℂ ⊗[ℚ] V} (hx : Q.baseChange ℂ x (sigmaQ V (φ x)) = 0) : x = 0 := by
  rw [PeriodDomainGeometryGeo_form_sigma_eq Q b φ hb] at hx
  have hre : ∑ k, ‖b.repr x k‖ ^ 2 = 0 := by
    have := congrArg Complex.re hx
    simp only [Complex.re_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
      Complex.zero_re] at this
    exact this
  have hk : ∀ k, b.repr x k = 0 := by
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg ‖b.repr x k‖)).mp hre k
      (Finset.mem_univ k)
    simpa using this
  rw [← b.sum_repr x]
  simp [hk]

/-- The isometry property can be checked on a basis. -/
theorem PeriodDomainGeometryGeo_isometry_of_basis {ι : Type*} (b : Basis ι ℂ (ℂ ⊗[ℚ] V))
    (φ : Module.End ℂ (ℂ ⊗[ℚ] V))
    (h : ∀ i j, Q.baseChange ℂ (φ (b i)) (φ (b j)) = Q.baseChange ℂ (b i) (b j)) :
    ∀ x y, Q.baseChange ℂ (φ x) (φ y) = Q.baseChange ℂ x y := by
  have : (Q.baseChange ℂ).compl₁₂ φ φ = Q.baseChange ℂ :=
    LinearMap.BilinForm.ext_basis b fun i j ↦ by simpa using h i j
  intro x y
  exact LinearMap.congr_fun₂ this x y

/-- **A compatible conjugation for a symmetric form.** -/
theorem PeriodDomainGeometryGeo_exists_conj_symm (hnd : (Q.baseChange ℂ).Nondegenerate)
    (hsymm : ∀ x y, Q.baseChange ℂ x y = Q.baseChange ℂ y x) :
    ∃ φ : Module.End ℂ (ℂ ⊗[ℚ] V), (∀ x y, Q.baseChange ℂ (φ x) (φ y) = Q.baseChange ℂ x y) ∧
      ∀ x, Q.baseChange ℂ x (sigmaQ V (φ x)) = 0 → x = 0 := by
  classical
  haveI : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := Q.baseChange ℂ) ⟨hsymm⟩
  have hvv : ∀ i, Q.baseChange ℂ (v i) (v i) ≠ 0 := fun i ↦
    LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate hv hnd i
  choose s hs using fun i ↦ IsAlgClosed.exists_pow_nat_eq (Q.baseChange ℂ (v i) (v i))
    (by norm_num : 0 < 2)
  have hs0 : ∀ i, s i ≠ 0 := fun i h ↦ hvv i (by rw [← hs i, h]; ring)
  let w := v.isUnitSMul (w := fun i ↦ (s i)⁻¹) fun i ↦ (inv_ne_zero (hs0 i)).isUnit
  have hw : ∀ i, w i = (s i)⁻¹ • v i := fun i ↦ Basis.isUnitSMul_apply _ i
  have hww : ∀ i j, Q.baseChange ℂ (w i) (w j) = if i = j then 1 else 0 := by
    intro i j
    simp only [hw, map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, ← hs i]
      field_simp [hs0 i]
    · rw [if_neg hij, hv hij, mul_zero, mul_zero]
  let φ := w.constr ℂ fun i ↦ sigmaQ V (w i)
  have hφ : ∀ i, φ (w i) = sigmaQ V (w i) := fun i ↦ w.constr_basis ℂ _ i
  refine ⟨φ, PeriodDomainGeometryGeo_isometry_of_basis Q w φ fun i j ↦ ?_, fun x hx ↦
    PeriodDomainGeometryGeo_form_sigma_ne_zero Q w φ (fun k l ↦ ?_) hx⟩
  · rw [hφ, hφ, d1hs_baseChange_sigmaQ, hww]
    split_ifs <;> simp
  · rw [hφ, sigmaQ_involutive, hww]

/-- **A compatible conjugation for an alternating form.** -/
theorem PeriodDomainGeometryGeo_exists_conj_anti (hnd : (Q.baseChange ℂ).Nondegenerate)
    (hanti : ∀ x y, Q.baseChange ℂ x y = -Q.baseChange ℂ y x) :
    ∃ φ : Module.End ℂ (ℂ ⊗[ℚ] V), (∀ x y, Q.baseChange ℂ (φ x) (φ y) = Q.baseChange ℂ x y) ∧
      ∀ x, Q.baseChange ℂ x (sigmaQ V (φ x)) = 0 → x = 0 := by
  classical
  obtain ⟨m, b, hef, hee, hff⟩ := PeriodDomainGeometryGeo_symplectic_basis (Q.baseChange ℂ)
    hanti hnd.1
  have hfe : ∀ i j, Q.baseChange ℂ (b (.inr i)) (b (.inl j)) = -(if j = i then 1 else 0) :=
    fun i j ↦ by rw [hanti, hef]
  let φ := b.constr ℂ (Sum.elim (fun i ↦ sigmaQ V (b (.inr i))) fun i ↦ -sigmaQ V (b (.inl i)))
  have hφl : ∀ i, φ (b (.inl i)) = sigmaQ V (b (.inr i)) := fun i ↦ by
    simp [φ, b.constr_basis]
  have hφr : ∀ i, φ (b (.inr i)) = -sigmaQ V (b (.inl i)) := fun i ↦ by
    simp [φ, b.constr_basis]
  refine ⟨φ, PeriodDomainGeometryGeo_isometry_of_basis Q b φ ?_, fun x hx ↦
    PeriodDomainGeometryGeo_form_sigma_ne_zero Q b φ ?_ hx⟩
  · rintro (i | i) (j | j)
    · rw [hφl, hφl, d1hs_baseChange_sigmaQ, hff, hee, map_zero]
    · rw [hφl, hφr, map_neg, d1hs_baseChange_sigmaQ, hfe, hef]
      rcases eq_or_ne i j with rfl | h
      · simp
      · simp [h, Ne.symm h]
    · rw [hφr, hφl, map_neg, LinearMap.neg_apply, d1hs_baseChange_sigmaQ, hef, hfe]
      rcases eq_or_ne i j with rfl | h
      · simp
      · simp [h, Ne.symm h]
    · simp only [hφr, map_neg, LinearMap.neg_apply, neg_neg]
      rw [d1hs_baseChange_sigmaQ, hee, hff, map_zero]
  · rintro (i | i) (j | j)
    · rw [hφl, sigmaQ_involutive, hef]; simp
    · rw [hφr, map_neg, sigmaQ_involutive, map_neg, hee]; simp
    · rw [hφl, sigmaQ_involutive, hff]; simp
    · rw [hφr, map_neg, sigmaQ_involutive, map_neg, hfe]
      rcases eq_or_ne i j with rfl | h
      · simp
      · simp [h, Ne.symm h]

end Hermitian

section Opposite

variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

theorem PeriodDomainGeometryGeo_isCompl_of_disjoint {A C : Submodule ℂ (ℂ ⊗[ℚ] V)}
    (hd : Disjoint A C) (hdim : finrank ℂ A + finrank ℂ C = finrank ℂ (ℂ ⊗[ℚ] V)) :
    IsCompl A C := by
  refine ⟨hd, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq A C
  rw [hd.eq_bot, finrank_bot, add_zero] at h
  omega

/-- **Opposite flags from a compatible conjugation.** -/
theorem PeriodDomainGeometryGeo_exists_opposite_of_conj
    (hs : ∀ x y, Q x y = (-1 : ℚ) ^ n * Q y x) {G : d1b_Flag V}
    (hG : G ∈ d1b_CompactDual n Q f) (φ : Module.End ℂ (ℂ ⊗[ℚ] V))
    (hφ : ∀ x y, Q.baseChange ℂ (φ x) (φ y) = Q.baseChange ℂ x y)
    (hani : ∀ x, Q.baseChange ℂ x (sigmaQ V (φ x)) = 0 → x = 0) :
    ∃ C ∈ d1b_CompactDual n Q f, d1b_IsOpposite n G C := by
  have hnd := PeriodDomainGeometryGeo_nondegenerate_of_mem hG.1
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hx : φ x = 0 := hx
    exact hani x (by rw [hx, map_zero, map_zero])
  let e := LinearEquiv.ofInjectiveEndo φ hinj
  have he : ∀ x, e x = φ x := fun _ ↦ rfl
  let C : d1b_Flag V := fun q ↦ ((G q).map e.toLinearMap).map (sigmaQ V)
  have hCmem : ∀ q x, x ∈ C q ↔ ∃ y ∈ G q, x = sigmaQ V (φ y) := by
    intro q x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e y, ⟨y, hy, rfl⟩, rfl⟩
  have hCdim : ∀ q, finrank ℂ (C q) = f q := by
    intro q
    rw [WeilAction.finrank_map_sigmaQ, LinearEquiv.finrank_map_eq, hG.2 q]
  have hsum : ∀ p, f p + f (n - p + 1) = finrank ℂ (ℂ ⊗[ℚ] V) := by
    intro p
    rw [← hG.2, ← hG.2, hG.1.orthogonal p, LinearMap.BilinForm.finrank_orthogonal hnd]
    have := Submodule.finrank_le (G p)
    omega
  have hsym := d1hs_baseChange_symm (n := n) (Q := Q) hs
  refine ⟨C, ⟨⟨fun p q hpq ↦ ?_, ?_, ?_, fun p ↦ ?_⟩, hCdim⟩, fun p ↦ ?_⟩
  · exact Submodule.map_mono (Submodule.map_mono (hG.1.antitone hpq))
  · obtain ⟨a, ha⟩ := hG.1.exhaustive
    refine ⟨a, ?_⟩
    show ((G a).map e.toLinearMap).map (sigmaQ V) = ⊤
    rw [ha, Submodule.map_top, LinearEquiv.range, d1_map_sigmaQ_top]
  · obtain ⟨c, hc⟩ := hG.1.separated
    exact ⟨c, by show ((G c).map e.toLinearMap).map (sigmaQ V) = ⊥; rw [hc]; simp⟩
  · apply Submodule.eq_of_le_of_finrank_le
    · intro y hy
      obtain ⟨y', hy', rfl⟩ := (hCmem _ y).mp hy
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro z hz
      obtain ⟨z', hz', rfl⟩ := (hCmem _ z).mp hz
      show Q.baseChange ℂ (sigmaQ V (φ z')) (sigmaQ V (φ y')) = 0
      rw [d1hs_baseChange_sigmaQ, hφ]
      rw [hG.1.orthogonal p] at hy'
      rw [(LinearMap.BilinForm.mem_orthogonal_iff.mp hy') z' hz', map_zero]
    · rw [LinearMap.BilinForm.finrank_orthogonal hnd, hCdim, hCdim]
      have := hsum p
      omega
  · refine PeriodDomainGeometryGeo_isCompl_of_disjoint ?_ ?_
    · rw [Submodule.disjoint_def]
      intro x hx hxC
      obtain ⟨y, hy, rfl⟩ := (hCmem _ x).mp hxC
      apply hani
      rw [hG.1.orthogonal p] at hy
      have hxy : Q.baseChange ℂ (sigmaQ V (φ y)) y = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hy) _ hx
      rw [d1hs_baseChange_sigmaQ, hφ, hsym, hxy, mul_zero, map_zero]
    · rw [hG.2, hCdim]
      exact hsum p

/-- **Every flag of the compact dual has an opposite flag.** -/
theorem PeriodDomainGeometryGeo_exists_opposite
    (hs : ∀ x y, Q x y = (-1 : ℚ) ^ n * Q y x) {G : d1b_Flag V}
    (hG : G ∈ d1b_CompactDual n Q f) : ∃ C ∈ d1b_CompactDual n Q f, d1b_IsOpposite n G C := by
  have hnd := PeriodDomainGeometryGeo_nondegenerate_of_mem hG.1
  have hsym := d1hs_baseChange_symm (n := n) (Q := Q) hs
  rcases Int.even_or_odd n with hn | hn
  · obtain ⟨φ, hφ, hani⟩ := PeriodDomainGeometryGeo_exists_conj_symm Q hnd fun x y ↦ by
      rw [hsym, hn.neg_one_zpow, one_mul]
    exact PeriodDomainGeometryGeo_exists_opposite_of_conj hs hG φ hφ hani
  · obtain ⟨φ, hφ, hani⟩ := PeriodDomainGeometryGeo_exists_conj_anti Q hnd fun x y ↦ by
      rw [hsym, hn.neg_one_zpow, neg_one_mul]
    exact PeriodDomainGeometryGeo_exists_opposite_of_conj hs hG φ hφ hani

end Opposite

end HodgeLean.Foundations.Program
