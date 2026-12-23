module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Proofs for the exterior algebra of a finite product (`ExteriorPiWedge`)

Helpers (public, in `ExteriorPiWedge`):

* `mul_comm_of_mem`: graded commutativity of homogeneous elements of an exterior algebra;
* `sign_exponent_succ`: the recursion for the exponent `Σ_{i<j} β_i α_j`;
* `list_prod_mul_list_prod_eq`: the sign form for any family of homogeneous elements;
* `tmul_ne_zero_of_ne_zero`, `map_inl_mul_map_inr_ne_zero`: over a field, a tensor of nonzero
  vectors is nonzero, and so is `ι_M x ∧ ι_N y` in `⋀ (M × N)` (`ExteriorAlgebra.prodEquivTensor`).
-/

noncomputable section

namespace HodgeLean.Foundations.ExteriorPiWedge

/-- Graded commutativity: homogeneous elements of degrees `i` and `j` commute up to
`(-1)^{ij}`.
Source: Mathlib `ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm`, `ExteriorAlgebra.map_inl_inr_anticomm`. -/
theorem mul_comm_of_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {i j : ℕ}
    {z w : ExteriorAlgebra R M} (hz : z ∈ ⋀[R]^i M) (hw : w ∈ ⋀[R]^j M) :
    z * w = ((-1 : ℤˣ) ^ (j * i)) • (w * z) := by
  rw [← (Submodule.ext_iff.mp (ExteriorAlgebra.ιMulti_span_fixedDegree R _))] at hz hw
  refine Submodule.span_induction₂ (p := fun x y _ _ ↦
    x * y = ((-1 : ℤˣ) ^ (j * i)) • (y * x)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hz hw
  · rintro x y ⟨mx, rfl⟩ ⟨my, rfl⟩
    exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm R _ _
  all_goals simp +contextual [add_mul, mul_add]
  all_goals exact fun _ _ _ _ _ _ => smul_comm _ _ _

/-- The exponent `Σ_{i<j} β_i α_j` over `Fin (n + 1)` splits off the first index.
Source: Mathlib `Fin.sum_univ_succ`, `Finset.sum_filter`. -/
theorem sign_exponent_succ {n : ℕ} (α β : Fin (n + 1) → ℕ) :
    ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, β i * α j =
      β 0 * ∑ j : Fin n, α j.succ + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, β i.succ * α j.succ := by
  have key : ∀ {k : ℕ} (i : Fin k) (g : Fin k → ℕ),
      ∑ j ∈ Finset.Ioi i, g j = ∑ j, if i < j then g j else 0 := by
    intro k i g
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  simp [key, Fin.sum_univ_succ, Finset.mul_sum, Fin.succ_lt_succ_iff]

/-- **Sign form for families.** For homogeneous `a_i` of degree `α_i` and `b_i` of degree `β_i`,
`(∏ a_i)(∏ b_i) = (-1)^{Σ_{i<j} β_i α_j} ∏ (a_i b_i)`.
Source: `mul_comm_of_mem`, `sign_exponent_succ`. -/
theorem list_prod_mul_list_prod_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    ∀ {n : ℕ} (α β : Fin n → ℕ) (a b : Fin n → ExteriorAlgebra R M),
      (∀ i, a i ∈ ⋀[R]^(α i) M) → (∀ i, b i ∈ ⋀[R]^(β i) M) →
      (List.ofFn a).prod * (List.ofFn b).prod =
        ((-1 : ℤˣ) ^ (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, β i * α j)) •
          (List.ofFn fun i => a i * b i).prod
  | 0, _, _, _, _, _, _ => by simp
  | n + 1, α, β, a, b, ha, hb => by
    have ih := list_prod_mul_list_prod_eq (fun i => α i.succ) (fun i => β i.succ)
      (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _) (fun i => hb _)
    have hR : (List.ofFn fun i => a i.succ).prod ∈ ⋀[R]^(∑ i : Fin n, α i.succ) M := by
      have h := SetLike.list_prod_ofFn_mem_graded (A := fun k : ℕ => ⋀[R]^k M)
        (fun i => α i.succ) (fun i => a i.succ) (fun i => ha _)
      rwa [List.sum_ofFn] at h
    have hc := mul_comm_of_mem hR (hb 0)
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, sign_exponent_succ α β, mul_assoc, ← mul_assoc _ (b 0), hc,
      smul_mul_assoc, mul_assoc, ih]
    simp only [mul_smul_comm, mul_assoc, pow_add, mul_smul]

/-- Over a field, a tensor of two nonzero vectors is nonzero.
Source: Mathlib `Module.forall_dual_apply_eq_zero_iff`, `TensorProduct.lift.tmul`. -/
theorem tmul_ne_zero_of_ne_zero {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {a : A} {b : B} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ⊗ₜ[K] b ≠ 0 := by
  obtain ⟨f, hf⟩ := not_forall.1 fun h => ha ((Module.forall_dual_apply_eq_zero_iff K a).1 h)
  obtain ⟨g, hg⟩ := not_forall.1 fun h => hb ((Module.forall_dual_apply_eq_zero_iff K b).1 h)
  intro h0
  have h1 := congrArg (TensorProduct.lift ((LinearMap.mul K K).compl₁₂ f g)) h0
  rw [TensorProduct.lift.tmul, map_zero, LinearMap.compl₁₂_apply, LinearMap.mul_apply'] at h1
  exact mul_ne_zero hf hg h1

/-- Over a field, `ι_M x ∧ ι_N y ≠ 0` in `⋀ (M × N)` for nonzero `x ∈ ⋀ M` and `y ∈ ⋀ N`.
Source: Mathlib `ExteriorAlgebra.prodEquivTensor`, `ExteriorAlgebra.prodEquivTensor_symm_tmul`. -/
theorem map_inl_mul_map_inr_ne_zero {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {x : ExteriorAlgebra K M} {y : ExteriorAlgebra K N}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ExteriorAlgebra.map (LinearMap.inl K M N) x * ExteriorAlgebra.map (LinearMap.inr K M N) y ≠
      0 := by
  rw [← ExteriorAlgebra.prodEquivTensor_symm_tmul]
  intro h0
  have h1 := (ExteriorAlgebra.prodEquivTensor K M N).symm.injective (h0.trans (map_zero _).symm)
  exact tmul_ne_zero_of_ne_zero hx hy
    ((GradedTensorProduct.of K (fun i : ℕ => ⋀[K]^i M) (fun i : ℕ => ⋀[K]^i N)).injective
      (h1.trans (map_zero _).symm))

variable {R : Type*} [CommRing R] {r : ℕ} {V : Fin r → Type*} [∀ j, AddCommGroup (V j)]
  [∀ j, Module R (V j)]

theorem prod_mul_prod_eq_sign_smul_aux {m p : Fin r → ℕ} (ω : ∀ j, ⋀[R]^(m j) (V j))
    (x : ∀ j, ⋀[R]^(p j) (V j)) :
    (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single R V j)
        (ω j : ExteriorAlgebra R (V j))).prod *
      (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single R V j)
        (x j : ExteriorAlgebra R (V j))).prod =
    ((-1 : ℤˣ) ^ (∑ i : Fin r, ∑ j ∈ Finset.Ioi i, p i * m j)) •
      (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single R V j)
        ((ω j : ExteriorAlgebra R (V j)) * x j)).prod := by
  have hmem : ∀ {n : Fin r → ℕ} (y : ∀ j, ⋀[R]^(n j) (V j)) (j : Fin r),
      ExteriorAlgebra.map (LinearMap.single R V j) (y j : ExteriorAlgebra R (V j)) ∈
        ⋀[R]^(n j) (∀ j, V j) := by
    intro n y j
    have hj := (exteriorPower.map (n j) (LinearMap.single R V j) (y j)).2
    rw [exteriorPower.coe_map] at hj
    exact hj
  rw [list_prod_mul_list_prod_eq m p _ _ (hmem ω) (hmem x)]
  simp only [map_mul]

/-- The tail inclusion `∏_{j<r} V_{j+1} → ∏_{j<r+1} V_j`, `w ↦ Fin.cons 0 w`.
Source: Mathlib `Fin.cons`. -/
def consZero {K : Type*} [Field K] {W : Fin (r + 1) → Type*} [∀ j, AddCommGroup (W j)]
    [∀ j, Module K (W j)] : (∀ j : Fin r, W j.succ) →ₗ[K] ∀ j, W j where
  toFun w := Fin.cons 0 w
  map_add' v w := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_smul' c w := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem consZero_single {K : Type*} [Field K] {W : Fin (r + 1) → Type*} [∀ j, AddCommGroup (W j)]
    [∀ j, Module K (W j)] (j : Fin r) :
    (consZero (K := K) (W := W)) ∘ₗ LinearMap.single K (fun j : Fin r => W j.succ) j =
      LinearMap.single K W j.succ := by
  apply LinearMap.ext
  intro w
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · change (Fin.cons 0 (Pi.single j w) : ∀ j, W j) 0 = Pi.single j.succ w 0
    rw [Fin.cons_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm]
  · change (Fin.cons 0 (Pi.single j w) : ∀ j, W j) i.succ = Pi.single j.succ w i.succ
    rw [Fin.cons_succ]
    by_cases h : i = j
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun e => h (Fin.succ_injective _ e))]

theorem prod_map_single_ne_zero_aux {K : Type*} [Field K] {W : Fin r → Type*}
    [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] (a : ∀ j, ExteriorAlgebra K (W j))
    (ha : ∀ j, a j ≠ 0) :
    (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single K W j) (a j)).prod ≠ 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    let g : (W 0 × ∀ j : Fin r, W j.succ) →ₗ[K] ∀ j, W j :=
      (LinearMap.single K W 0).coprod consZero
    let h : (∀ j, W j) →ₗ[K] (W 0 × ∀ j : Fin r, W j.succ) :=
      (LinearMap.proj 0).prod (LinearMap.pi fun j : Fin r => LinearMap.proj j.succ)
    have hhg : h ∘ₗ g = LinearMap.id := by
      apply LinearMap.ext
      rintro ⟨v, w⟩
      refine Prod.ext ?_ (funext fun j => ?_)
      · change (Pi.single 0 v + Fin.cons 0 w : ∀ j, W j) 0 = v
        rw [Pi.add_apply, Pi.single_eq_same, Fin.cons_zero, add_zero]
      · change (Pi.single 0 v + Fin.cons 0 w : ∀ j, W j) j.succ = w j
        rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero j), Fin.cons_succ, zero_add]
    have hinj : Function.Injective (ExteriorAlgebra.map g) := by
      intro y z hyz
      have h1 := congrArg (ExteriorAlgebra.map h) hyz
      rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hhg,
        ExteriorAlgebra.map_id, AlgHom.id_apply, AlgHom.id_apply] at h1
    have h0 : (ExteriorAlgebra.map g).comp
        (ExteriorAlgebra.map (LinearMap.inl K (W 0) (∀ j : Fin r, W j.succ))) =
          ExteriorAlgebra.map (LinearMap.single K W 0) := by
      rw [ExteriorAlgebra.map_comp_map, LinearMap.coprod_inl]
    have hs : ∀ j : Fin r, ((ExteriorAlgebra.map g).comp
        (ExteriorAlgebra.map (LinearMap.inr K (W 0) (∀ j : Fin r, W j.succ)))).comp
          (ExteriorAlgebra.map (LinearMap.single K (fun j : Fin r => W j.succ) j)) =
            ExteriorAlgebra.map (LinearMap.single K W j.succ) := by
      intro j
      rw [ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map, LinearMap.coprod_inr,
        consZero_single]
    have htail : ((ExteriorAlgebra.map g).comp
        (ExteriorAlgebra.map (LinearMap.inr K (W 0) (∀ j : Fin r, W j.succ))))
          (List.ofFn fun j : Fin r => ExteriorAlgebra.map
            (LinearMap.single K (fun j : Fin r => W j.succ) j) (a j.succ)).prod =
        (List.ofFn fun j : Fin r => ExteriorAlgebra.map (LinearMap.single K W j.succ)
          (a j.succ)).prod := by
      rw [map_list_prod, List.map_ofFn]
      exact congrArg List.prod (congrArg List.ofFn (funext fun j => AlgHom.congr_fun (hs j) _))
    have key : (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single K W j) (a j)).prod =
        ExteriorAlgebra.map g
          (ExteriorAlgebra.map (LinearMap.inl K (W 0) (∀ j : Fin r, W j.succ)) (a 0) *
            ExteriorAlgebra.map (LinearMap.inr K (W 0) (∀ j : Fin r, W j.succ))
              (List.ofFn fun j : Fin r => ExteriorAlgebra.map
                (LinearMap.single K (fun j : Fin r => W j.succ) j) (a j.succ)).prod) := by
      rw [map_mul, List.ofFn_succ, List.prod_cons, ← htail]
      exact congrArg (· * _) (AlgHom.congr_fun h0 (a 0)).symm
    rw [key]
    intro hz
    exact map_inl_mul_map_inr_ne_zero (ha 0) (ih (fun j => a j.succ) (fun j => ha _))
      (hinj (hz.trans (map_zero _).symm))

end HodgeLean.Foundations.ExteriorPiWedge
