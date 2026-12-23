module

public import HodgeLean.Foundations.Library.LinearAlgebra.ExteriorPiWedgeProofs

@[expose] public section

/-!
# The exterior algebra of a finite product: separated wedges

Let `V = ∏_{j < r} V_j` and write `ι_j : ⋀ V_j → ⋀ V` for the algebra map induced by the
inclusion of the `j`-th factor. For homogeneous `ω_j ∈ ⋀^{m_j} V_j` and `x_j ∈ ⋀^{p_j} V_j`:

* `prod_mul_prod_eq_sign_smul` (body in `ExteriorPiWedgeProofs`): `(∏_j ι_j ω_j) ∧ (∏_j ι_j x_j)
  = (-1)^{Σ_{i<j} p_i m_j} ∏_j ι_j (ω_j ∧ x_j)` (graded commutativity of the separate factors);
* `prod_map_single_ne_zero` (body in `ExteriorPiWedgeProofs`): over a field, a product of nonzero elements of distinct
  factors is nonzero (`⋀ V` is the graded tensor product of the `⋀ V_j`; Mathlib
  `ExteriorAlgebra.prodEquivTensor` for two factors);
* `prod_mul_prod_ne_zero`: hence, over a field, if every per-factor wedge `ω_j ∧ x_j` is nonzero,
  then so is the wedge of the two products. This is the exterior-algebra core of the Künneth
  formula for top-degree cup products on a product of complex tori;
* `prod_map_single_mem`: a product of homogeneous elements of the factors is homogeneous of the
  total degree.

Claimed: the four statements for every commutative ring (field where stated) and every finite
family of modules. No dimension hypothesis is needed.
-/

noncomputable section

namespace HodgeLean.Foundations.ExteriorPiWedge

variable {R : Type*} [CommRing R] {r : ℕ} {V : Fin r → Type*} [∀ j, AddCommGroup (V j)]
  [∀ j, Module R (V j)]

/-- **Separated wedges, sign form.** Moving each `ι_i x_i` to the left past `ι_j ω_j` for `j > i`
costs the sign `(-1)^{p_i m_j}`. Source: Bourbaki, Algebra I (1989 English ed.), Ch. III §7.7, Prop.
10 (the exterior algebra of a direct sum is the skew tensor product of the exterior algebras;
citation not checked against the text); Mathlib `ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm`,
`ExteriorAlgebra.map_inl_inr_anticomm`. -/
theorem prod_mul_prod_eq_sign_smul {m p : Fin r → ℕ} (ω : ∀ j, ⋀[R]^(m j) (V j))
    (x : ∀ j, ⋀[R]^(p j) (V j)) :
    (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single R V j)
        (ω j : ExteriorAlgebra R (V j))).prod *
      (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single R V j)
        (x j : ExteriorAlgebra R (V j))).prod =
    ((-1 : ℤˣ) ^ (∑ i : Fin r, ∑ j ∈ Finset.Ioi i, p i * m j)) •
      (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single R V j)
        ((ω j : ExteriorAlgebra R (V j)) * x j)).prod :=
  prod_mul_prod_eq_sign_smul_aux ω x

example {m p : Fin r → ℕ} (ω : ∀ j, ⋀[R]^(m j) (V j)) (x : ∀ j, ⋀[R]^(p j) (V j)) :
    (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single R V j)
        (ω j : ExteriorAlgebra R (V j))).prod *
      (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single R V j)
        (x j : ExteriorAlgebra R (V j))).prod =
    ((-1 : ℤˣ) ^ (∑ i : Fin r, ∑ j ∈ Finset.Ioi i, p i * m j)) •
      (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single R V j)
        ((ω j : ExteriorAlgebra R (V j)) * x j)).prod :=
  prod_mul_prod_eq_sign_smul ω x

/-- **Separated products do not vanish.** Over a field, a product of nonzero elements taken from the
exterior algebras of distinct factors is nonzero. Source: Bourbaki, Algebra I (1989 English ed.),
Ch. III §7.7, Prop. 10 (citation not checked against the text); Mathlib
`ExteriorAlgebra.prodEquivTensor` (two factors). -/
theorem prod_map_single_ne_zero {K : Type*} [Field K] {W : Fin r → Type*}
    [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] (a : ∀ j, ExteriorAlgebra K (W j))
    (ha : ∀ j, a j ≠ 0) :
    (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single K W j) (a j)).prod ≠ 0 :=
  prod_map_single_ne_zero_aux a ha

example {K : Type*} [Field K] {W : Fin r → Type*} [∀ j, AddCommGroup (W j)]
    [∀ j, Module K (W j)] (a : ∀ j, ExteriorAlgebra K (W j)) (ha : ∀ j, a j ≠ 0) :
    (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single K W j) (a j)).prod ≠ 0 :=
  prod_map_single_ne_zero a ha

/-- **Separated wedges do not vanish.** Over a field, if every per-factor wedge `ω_j ∧ x_j` is
nonzero, then `(∏_j ι_j ω_j) ∧ (∏_j ι_j x_j)` is nonzero. Source: Bourbaki, Algebra I (1989 English
ed.), Ch. III §7.7, Prop. 10 (citation not checked against the text); `prod_mul_prod_eq_sign_smul`,
`prod_map_single_ne_zero`. -/
theorem prod_mul_prod_ne_zero {K : Type*} [Field K] {W : Fin r → Type*}
    [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] {m p : Fin r → ℕ}
    (ω : ∀ j, ⋀[K]^(m j) (W j)) (x : ∀ j, ⋀[K]^(p j) (W j))
    (h : ∀ j, (ω j : ExteriorAlgebra K (W j)) * x j ≠ 0) :
    (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single K W j)
        (ω j : ExteriorAlgebra K (W j))).prod *
      (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single K W j)
        (x j : ExteriorAlgebra K (W j))).prod ≠ 0 := by
  rw [prod_mul_prod_eq_sign_smul ω x]
  exact (smul_ne_zero_iff_ne _).2 (prod_map_single_ne_zero _ h)

/-- **Homogeneity.** A product of elements of the factors of degrees `n_j` lies in degree
`Σ_j n_j`.
Source: Mathlib `SetLike.list_prod_ofFn_mem_graded`, `exteriorPower.coe_map`. -/
theorem prod_map_single_mem {n : Fin r → ℕ} (a : ∀ j, ExteriorAlgebra R (V j))
    (ha : ∀ j, a j ∈ ⋀[R]^(n j) (V j)) :
    (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single R V j) (a j)).prod ∈
      ⋀[R]^(∑ j, n j) (∀ j, V j) := by
  have h := SetLike.list_prod_ofFn_mem_graded (A := fun i : ℕ => ⋀[R]^i (∀ j, V j)) n
    (fun j => ExteriorAlgebra.map (LinearMap.single R V j) (a j)) (fun j => by
      have hj := (exteriorPower.map (n j) (LinearMap.single R V j) ⟨a j, ha j⟩).2
      rw [exteriorPower.coe_map] at hj
      exact hj)
  rw [List.sum_ofFn] at h
  exact h

#print axioms prod_mul_prod_eq_sign_smul
#print axioms prod_map_single_ne_zero
#print axioms prod_mul_prod_ne_zero
#print axioms prod_map_single_mem

end HodgeLean.Foundations.ExteriorPiWedge
