module

public import HodgeLean.Foundations.Program.ParabolicCohomologyDefs
public import HodgeLean.Foundations.Library.ParabolicCohomology.Lemmas

@[expose] public section

/-! # Lemmas for PC stage H2 (deprecated names)

The telescoping identities for the partial products `Q_i`, the invariant form
`h(x, y) = star x ⬝ᵥ (H *ᵥ y)` and the partial sums `F_k` of the parameter model moved to
`HodgeLean.Foundations.Library.ParabolicCohomology`. Each old name remains here as a deprecated
theorem with its old statement, in the old names, whose proof applies the moved lemma; the two old
definitions `pc_Fn` and `pc_localPartEquiv` remain as deprecated reducible aliases.
-/

noncomputable section

open Matrix

namespace HodgeLean.Foundations.Program

set_option linter.deprecated false

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.finRange_filter_lt_eq_take`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.finRange_filter_lt_eq_take (since := "2026-12-08")]
theorem pc_filter_lt_eq_take : ∀ (r : ℕ) (i : Fin r),
    (List.finRange r).filter (fun j => decide (j < i)) = (List.finRange r).take i :=
  HodgeLean.Foundations.Library.ParabolicCohomology.finRange_filter_lt_eq_take

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct_eq_take`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct_eq_take (since := "2026-12-08")]
theorem pc_Q_eq_take {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (i : Fin r) :
    pc_Q T i = ((List.ofFn T).take i).prod :=
  HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct_eq_take T i

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.ofFn_take_succ_prod`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.ofFn_take_succ_prod (since := "2026-12-08")]
theorem pc_take_succ_prod {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (i : Fin r) :
    ((List.ofFn T).take (i + 1)).prod = pc_Q T i * T i :=
  HodgeLean.Foundations.Library.ParabolicCohomology.ofFn_take_succ_prod T i

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.sum_prefixProduct_mul_one_sub`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.sum_prefixProduct_mul_one_sub (since := "2026-12-08")]
theorem pc_sum_Q_sub {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) :
    ∑ i, pc_Q T i * (1 - T i) = 1 - (List.ofFn T).prod :=
  HodgeLean.Foundations.Library.ParabolicCohomology.sum_prefixProduct_mul_one_sub T

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.productRelation_apply'`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.productRelation_apply' (since := "2026-12-08")]
theorem pc_relation_apply' {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K) :
    pc_relation T a = ∑ i, (pc_Q T i * (1 - T i)) *ᵥ a i :=
  HodgeLean.Foundations.Library.ParabolicCohomology.productRelation_apply' T a

/-! ### The form `h(x, y) = star x ⬝ᵥ (H *ᵥ y)` -/

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.hermitianForm_invariant`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.hermitianForm_invariant (since := "2026-12-08")]
theorem pc_form_invariant {K : Type*} [Field K] [StarRing K] {ι : Type*} [Fintype ι]
    (H A : Matrix ι ι K) (hA : Aᴴ * H * A = H) (x y : ι → K) :
    star (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ y)) = star x ⬝ᵥ (H *ᵥ y) :=
  HodgeLean.Foundations.Library.ParabolicCohomology.hermitianForm_invariant H A hA x y

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.hermitianForm_star`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.hermitianForm_star (since := "2026-12-08")]
theorem pc_form_star {K : Type*} [Field K] [StarRing K] {ι : Type*} [Fintype ι]
    (H : Matrix ι ι K) (hHerm : Hᴴ = H) (x y : ι → K) :
    star (star x ⬝ᵥ (H *ᵥ y)) = star y ⬝ᵥ (H *ᵥ x) :=
  HodgeLean.Foundations.Library.ParabolicCohomology.hermitianForm_star H hHerm x y

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.list_prod_invariant`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.list_prod_invariant (since := "2026-12-08")]
theorem pc_list_prod_invariant {K : Type*} [Field K] [StarRing K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (H : Matrix ι ι K) :
    ∀ l : List (Matrix ι ι K), (∀ A ∈ l, Aᴴ * H * A = H) → l.prodᴴ * H * l.prod = H :=
  HodgeLean.Foundations.Library.ParabolicCohomology.list_prod_invariant H

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct_invariant`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct_invariant (since := "2026-12-08")]
theorem pc_Q_invariant {K : Type*} [Field K] [StarRing K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ} (T : Fin r → Matrix ι ι K) (H : Matrix ι ι K)
    (hinv : ∀ i, (T i)ᴴ * H * T i = H) (i : Fin r) :
    (pc_Q T i)ᴴ * H * pc_Q T i = H :=
  HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct_invariant T H hinv i

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.det_ne_zero_of_prod_eq_one`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.det_ne_zero_of_prod_eq_one (since := "2026-12-08")]
theorem pc_det_ne_zero {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (hprod : (List.ofFn T).prod = 1) (i : Fin r) :
    (T i).det ≠ 0 :=
  HodgeLean.Foundations.Library.ParabolicCohomology.det_ne_zero_of_prod_eq_one T hprod i

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct_det_ne_zero`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct_det_ne_zero (since := "2026-12-08")]
theorem pc_Q_det_ne_zero {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (hprod : (List.ofFn T).prod = 1) (i : Fin r) :
    (pc_Q T i).det ≠ 0 :=
  HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct_det_ne_zero T hprod i

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.partialSumNat`. -/
@[deprecated (since := "2026-12-08"), reducible]
alias pc_Fn :=
    HodgeLean.Foundations.Library.ParabolicCohomology.partialSumNat

/-- The defining equation of `pc_Fn` in the old names (used by `rw [pc_Fn]`). -/
theorem pc_Fn_unfold {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K) (k : ℕ) :
    pc_Fn T a k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin r => (j : ℕ) < k), pc_Q T j *ᵥ pc_c T a j := rfl

attribute [eqns pc_Fn_unfold] pc_Fn

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.partialSum_eq_partialSumNat`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.partialSum_eq_partialSumNat (since := "2026-12-08")]
theorem pc_F_eq_Fn {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K) (i : Fin r) :
    pc_F T a i = pc_Fn T a i :=
  HodgeLean.Foundations.Library.ParabolicCohomology.partialSum_eq_partialSumNat T a i

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.partialSumNat_zero`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.partialSumNat_zero (since := "2026-12-08")]
theorem pc_Fn_zero {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K) : pc_Fn T a 0 = 0 :=
  HodgeLean.Foundations.Library.ParabolicCohomology.partialSumNat_zero T a

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.partialSumNat_eq_productRelation`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.partialSumNat_eq_productRelation (since := "2026-12-08")]
theorem pc_Fn_r {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K) : pc_Fn T a r = pc_relation T a :=
  HodgeLean.Foundations.Library.ParabolicCohomology.partialSumNat_eq_productRelation T a

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.partialSumNat_succ`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.partialSumNat_succ (since := "2026-12-08")]
theorem pc_Fn_succ {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K) (i : Fin r) :
    pc_Fn T a (i + 1) = pc_Fn T a i + pc_Q T i *ᵥ pc_c T a i :=
  HodgeLean.Foundations.Library.ParabolicCohomology.partialSumNat_succ T a i

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.partialSumNat_const`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.partialSumNat_const (since := "2026-12-08")]
theorem pc_Fn_const {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (v : ι → K) :
    ∀ k ≤ r, pc_Fn T (fun _ => v) k = v - ((List.ofFn T).take k).prod *ᵥ v :=
  HodgeLean.Foundations.Library.ParabolicCohomology.partialSumNat_const T v

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.vecMul_list_prod_of_forall`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.vecMul_list_prod_of_forall (since := "2026-12-08")]
theorem pc_vecMul_list_prod {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → K) : ∀ l : List (Matrix ι ι K), (∀ A ∈ l, φ ᵥ* A = φ) → φ ᵥ* l.prod = φ :=
  HodgeLean.Foundations.Library.ParabolicCohomology.vecMul_list_prod_of_forall φ

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.vecMul_relation_iff`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.vecMul_relation_iff (since := "2026-12-08")]
theorem pc_vecMul_relation_iff {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (T : Fin r → Matrix ι ι K) (φ : ι → K) :
    (∀ i, φ ᵥ* (pc_Q T i * (1 - T i)) = 0) ↔ ∀ i, φ ᵥ* T i = φ :=
  HodgeLean.Foundations.Library.ParabolicCohomology.vecMul_relation_iff T φ

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.mem_commonFixedSpaceTranspose_iff`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.mem_commonFixedSpaceTranspose_iff (since := "2026-12-08")]
theorem pc_mem_fixedTranspose_iff {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (T : Fin r → Matrix ι ι K) (φ : ι → K) :
    φ ∈ pc_fixedTranspose T ↔ ∀ i, φ ᵥ* T i = φ :=
  HodgeLean.Foundations.Library.ParabolicCohomology.mem_commonFixedSpaceTranspose_iff T φ

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.mem_commonFixedSpace_iff`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.mem_commonFixedSpace_iff (since := "2026-12-08")]
theorem pc_mem_fixed_iff {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (T : Fin r → Matrix ι ι K) (w : ι → K) :
    w ∈ pc_fixed T ↔ ∀ i, T i *ᵥ w = w :=
  HodgeLean.Foundations.Library.ParabolicCohomology.mem_commonFixedSpace_iff T w

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.finrank_range_productRelation`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.finrank_range_productRelation (since := "2026-12-08")]
theorem pc_finrank_range_relation {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (T : Fin r → Matrix ι ι K) :
    Module.finrank K (LinearMap.range (pc_relation T)) +
      Module.finrank K (pc_fixedTranspose T) = Fintype.card ι :=
  HodgeLean.Foundations.Library.ParabolicCohomology.finrank_range_productRelation T

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.localParametersEquiv`. -/
@[deprecated (since := "2026-12-08"), reducible]
alias pc_localPartEquiv :=
    HodgeLean.Foundations.Library.ParabolicCohomology.localParametersEquiv

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.finrank_trivialParameters`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.finrank_trivialParameters (since := "2026-12-08")]
theorem pc_finrank_trivialPart {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (T : Fin r → Matrix ι ι K) :
    Module.finrank K (pc_trivialPart T) + Module.finrank K (pc_fixed T) =
      Fintype.card ι + ∑ i, Module.finrank K (pc_localFixed T i) :=
  HodgeLean.Foundations.Library.ParabolicCohomology.finrank_trivialParameters T

section map

variable {K L : Type*} [Field K] [Field L] (f : K →+* L) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {r : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.ringHom_comp_mulVec`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.ringHom_comp_mulVec (since := "2026-12-08")]
theorem pc_comp_mulVec {κ : Type*} [Fintype κ] (M : Matrix ι κ K) (v : κ → K) :
    f ∘ (M *ᵥ v) = M.map f *ᵥ (f ∘ v) :=
  HodgeLean.Foundations.Library.ParabolicCohomology.ringHom_comp_mulVec f M v

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.matrix_map_one_sub`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.matrix_map_one_sub (since := "2026-12-08")]
theorem pc_map_one_sub (A : Matrix ι ι K) : (1 - A).map f = 1 - A.map f :=
  HodgeLean.Foundations.Library.ParabolicCohomology.matrix_map_one_sub f A

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.matrix_map_inv`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.matrix_map_inv (since := "2026-12-08")]
theorem pc_map_inv (A : Matrix ι ι K) : (A⁻¹).map f = (A.map f)⁻¹ :=
  HodgeLean.Foundations.Library.ParabolicCohomology.matrix_map_inv f A

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct_map`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct_map (since := "2026-12-08")]
theorem pc_Q_map (T : Fin r → Matrix ι ι K) (i : Fin r) :
    pc_Q (fun j => (T j).map f) i = (pc_Q T i).map f :=
  HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct_map f T i

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.loopValue_map`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.loopValue_map (since := "2026-12-08")]
theorem pc_c_map (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K) (i : Fin r) :
    f ∘ pc_c T a i = pc_c (fun j => (T j).map f) (fun j => f ∘ a j) i :=
  HodgeLean.Foundations.Library.ParabolicCohomology.loopValue_map f T a i

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.partialSum_map`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.partialSum_map (since := "2026-12-08")]
theorem pc_F_map (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K) (i : Fin r) :
    f ∘ pc_F T a i = pc_F (fun j => (T j).map f) (fun j => f ∘ a j) i :=
  HodgeLean.Foundations.Library.ParabolicCohomology.partialSum_map f T a i

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.productRelation_map`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.productRelation_map (since := "2026-12-08")]
theorem pc_relation_map (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K) :
    pc_relation (fun j => (T j).map f) (fun j => f ∘ a j) = f ∘ pc_relation T a :=
  HodgeLean.Foundations.Library.ParabolicCohomology.productRelation_map f T a

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.cupPairingInvFree_map`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.cupPairingInvFree_map (since := "2026-12-08")]
theorem pc_SInvFree_map [StarRing K] [StarRing L] (hf : ∀ x, f (star x) = star (f x))
    (T : Fin r → Matrix ι ι K) (H : Matrix ι ι K) (a b : Fin r → ι → K) :
    pc_SInvFree (fun j => (T j).map f) (H.map f) (fun j => f ∘ a j) (fun j => f ∘ b j) =
      f (pc_SInvFree T H a b) :=
  HodgeLean.Foundations.Library.ParabolicCohomology.cupPairingInvFree_map f hf T H a b

end map

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.finrank_ker_of_cert`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.finrank_ker_of_cert (since := "2026-12-08")]
theorem pc_finrank_ker_of_cert {K : Type*} [Field K] {n k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin k) K) (C : Matrix (Fin k) (Fin n) K) (M : Matrix (Fin n) (Fin n) K)
    (h1 : A * B = 0) (h2 : C * B = 1) (h3 : B * C + M * A = 1) :
    Module.finrank K (LinearMap.ker (Matrix.toLin' A)) = k :=
  HodgeLean.Foundations.Library.ParabolicCohomology.finrank_ker_of_cert A B C M h1 h2 h3

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.finrank_ker_of_cert_map`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.finrank_ker_of_cert_map (since := "2026-12-08")]
theorem pc_finrank_ker_of_cert_map {K L : Type*} [Field K] [Field L] (f : K →+* L) {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin k) K) (C : Matrix (Fin k) (Fin n) K)
    (M : Matrix (Fin n) (Fin n) K) (h1 : A * B = 0) (h2 : C * B = 1) (h3 : B * C + M * A = 1) :
    Module.finrank L (LinearMap.ker (Matrix.toLin' (A.map f))) = k :=
  HodgeLean.Foundations.Library.ParabolicCohomology.finrank_ker_of_cert_map f A B C M h1 h2 h3

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.commonFixedSpace_eq_bot_of_cert`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.commonFixedSpace_eq_bot_of_cert (since := "2026-12-08")]
theorem pc_fixed_eq_bot_of_cert {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r m : ℕ} (T : Fin r → Matrix ι ι K) (idx : Fin m → Fin r) (L : Fin m → Matrix ι ι K)
    (h : ∑ k, L k * (T (idx k) - 1) = 1) : pc_fixed T = ⊥ :=
  HodgeLean.Foundations.Library.ParabolicCohomology.commonFixedSpace_eq_bot_of_cert T idx L h

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.independent_of_gram`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.independent_of_gram (since := "2026-12-08")]
theorem pc_independent_of_gram {K : Type*} [Field K] [StarRing K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r n : ℕ} (T : Fin r → Matrix ι ι K) (H : Matrix ι ι K)
    (hright : ∀ a x, a ∈ pc_Z T → x ∈ pc_trivialPart T → pc_S T H a x = 0)
    (v : Fin n → Fin r → ι → K) (hv : ∀ a, v a ∈ pc_Z T) (δ : K)
    (G : Matrix (Fin n) (Fin n) K) (hG : G.det ≠ 0)
    (hgram : ∀ a b, δ * pc_S T H (v a) (v b) = G a b) (c : Fin n → K)
    (hc : ∑ a, c a • v a ∈ pc_trivialPart T) : c = 0 :=
  HodgeLean.Foundations.Library.ParabolicCohomology.independent_of_gram T H hright v hv δ G hG
    hgram c hc

end HodgeLean.Foundations.Program
