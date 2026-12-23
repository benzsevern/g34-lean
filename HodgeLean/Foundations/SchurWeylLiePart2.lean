module

public import HodgeLean.Foundations.SchurWeylLiePart1

@[expose] public section

open PiTensorProduct Finset Module
open scoped TensorProduct

noncomputable section

/- `Module.End K W` is a Lie algebra under the commutator; Mathlib no longer makes
`LieRing.ofAssociativeRing` a global instance. -/
attribute [local instance 100] LieRing.ofAssociativeRing

namespace HodgeLean.Foundations.SchurWeyl

attribute [local instance] dualAddCommGroup

section Extend

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {ι κ J : Type*}

/-- `x ↦ x ⊗ D`: append `D ∈ (W^∨)^{⊗J}` in the dual slots `J`,
`W^{⊗ι} ⊗ (W^∨)^{⊗κ} → W^{⊗ι} ⊗ (W^∨)^{⊗(κ ⊕ J)}`.

Source: Goodman–Wallach, GTM 255, Ch. 5 (products of invariant tensors). -/
def extendDual (D : ⨂[K] _ : J, Module.Dual K W) :
    MixedTensor K W ι κ →ₗ[K] MixedTensor K W ι (κ ⊕ J) :=
  ((tmulEquiv K (Module.Dual K W)).toLinearMap ∘ₗ (TensorProduct.mk K _ _).flip D).lTensor _

theorem extendDual_tmul (D : ⨂[K] _ : J, Module.Dual K W) (t : ⨂[K] _ : ι, W)
    (u : ⨂[K] _ : κ, Module.Dual K W) :
    extendDual D (t ⊗ₜ u) = t ⊗ₜ tmulEquiv K (Module.Dual K W) (u ⊗ₜ D) :=
  rfl

/-- `v ↦ v ⊗ D'`: append `D' ∈ W^{⊗J}` in the slots `J`,
`W^{⊗ι} ⊗ (W^∨)^{⊗κ} → W^{⊗(ι ⊕ J)} ⊗ (W^∨)^{⊗κ}`.

Source: Goodman–Wallach, GTM 255, Ch. 5. -/
def extendVec (D' : ⨂[K] _ : J, W) : MixedTensor K W ι κ →ₗ[K] MixedTensor K W (ι ⊕ J) κ :=
  ((tmulEquiv K W).toLinearMap ∘ₗ (TensorProduct.mk K _ _).flip D').rTensor _

theorem extendVec_tmul (D' : ⨂[K] _ : J, W) (t : ⨂[K] _ : ι, W)
    (u : ⨂[K] _ : κ, Module.Dual K W) :
    extendVec D' (t ⊗ₜ u) = tmulEquiv K W (t ⊗ₜ D') ⊗ₜ u :=
  rfl

/-- `v ↦ v ⊗ D'` on `W ⊗ W^∨`. -/
example (D' : ⨂[K] _ : J, W) (w : W) (φ : Module.Dual K W) :
    extendVec D' (tprod K (fun _ : Fin 1 => w) ⊗ₜ tprod K (fun _ : Fin 1 => φ)) =
      tmulEquiv K W (tprod K (fun _ => w) ⊗ₜ D') ⊗ₜ tprod K (fun _ => φ) :=
  rfl

@[simp]
theorem extendDual_zero : extendDual (ι := ι) (κ := κ) (0 : ⨂[K] _ : J, Module.Dual K W) = 0 := by
  rw [extendDual, map_zero, LinearMap.comp_zero, LinearMap.lTensor_zero]

@[simp]
theorem extendVec_zero : extendVec (ι := ι) (κ := κ) (0 : ⨂[K] _ : J, W) = 0 := by
  rw [extendVec, map_zero, LinearMap.comp_zero, LinearMap.rTensor_zero]

variable [Fintype J]

/-- Contraction of the slots `J` of `W^{⊗(ι ⊕ J)}` against `D ∈ (W^∨)^{⊗J}`,
`W^{⊗(ι ⊕ J)} ⊗ (W^∨)^{⊗κ} → W^{⊗ι} ⊗ (W^∨)^{⊗κ}`.

Source: Goodman–Wallach, GTM 255, Ch. 5 (contractions of mixed tensors). -/
def contractVec (D : ⨂[K] _ : J, Module.Dual K W) :
    MixedTensor K W (ι ⊕ J) κ →ₗ[K] MixedTensor K W ι κ :=
  ((TensorProduct.rid K _).toLinearMap ∘ₗ (dualDistrib D).lTensor _ ∘ₗ
    (tmulEquiv K W).symm.toLinearMap).rTensor _

/-- Appending `D'` and contracting against `D` multiplies by `⟨D, D'⟩`. -/
theorem contractVec_extendVec (D : ⨂[K] _ : J, Module.Dual K W) (D' : ⨂[K] _ : J, W)
    (v : MixedTensor K W ι κ) : contractVec D (extendVec D' v) = dualDistrib D D' • v := by
  have : ((TensorProduct.rid K _).toLinearMap ∘ₗ (dualDistrib D).lTensor _ ∘ₗ
      (tmulEquiv K W).symm.toLinearMap) ∘ₗ
        ((tmulEquiv K W).toLinearMap ∘ₗ (TensorProduct.mk K (⨂[K] _ : ι, W) _).flip D') =
      dualDistrib D D' • LinearMap.id := by
    ext t
    simp
  rw [contractVec, extendVec, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, this,
    LinearMap.rTensor_smul, LinearMap.rTensor_id, LinearMap.smul_apply, LinearMap.id_apply]

/-- Contracting `t ⊗ D'` against `D`, on `W ⊗ W^∨`. -/
example (D : ⨂[K] _ : J, Module.Dual K W) (D' : ⨂[K] _ : J, W)
    (v : MixedTensor K W (Fin 1) (Fin 1)) :
    contractVec D (extendVec D' v) = dualDistrib D D' • v :=
  contractVec_extendVec D D' v

/-- `x ↦ x ⊗ D` on `W ⊗ W^∨`. -/
example (D : ⨂[K] _ : J, Module.Dual K W) (w : W) (φ : Module.Dual K W) :
    extendDual D (tprod K (fun _ : Fin 1 => w) ⊗ₜ tprod K (fun _ : Fin 1 => φ)) =
      tprod K (fun _ => w) ⊗ₜ tmulEquiv K _ (tprod K (fun _ => φ) ⊗ₜ D) :=
  rfl

variable [Fintype ι] [Fintype κ]

variable (κ) in
/-- The evaluation of a mixed tensor against `T ∈ (W^∨)^{⊗ι}` and `w : κ → W`:
`t ⊗ u ↦ ⟨T, t⟩ ⟨u, w₁ ⊗ ⋯ ⊗ w_k⟩`. These separate points (`ext_ev`).

Source: Goodman–Wallach, GTM 255, Ch. 5 (mixed tensors as multilinear functions). -/
def ev (T : ⨂[K] _ : ι, Module.Dual K W) (w : κ → W) : MixedTensor K W ι κ →ₗ[K] K :=
  LinearMap.mul' K K ∘ₗ
    TensorProduct.map (dualDistrib T) (LinearMap.applyₗ (tprod K w) ∘ₗ dualDistrib)

theorem ev_tmul (T : ⨂[K] _ : ι, Module.Dual K W) (w : κ → W) (t : ⨂[K] _ : ι, W)
    (u : ⨂[K] _ : κ, Module.Dual K W) :
    ev κ T w (t ⊗ₜ u) = dualDistrib T t * dualDistrib u (tprod K w) := by
  simp [ev]

/-- On `W ⊗ W^∨`, `ev` is `⟨φ, v⟩ ⟨ψ, w⟩`. -/
example (φ ψ : Module.Dual K W) (v w : W) :
    ev (Fin 1) (tprod K fun _ => φ) (fun _ => w)
      (tprod K (fun _ : Fin 1 => v) ⊗ₜ tprod K (fun _ : Fin 1 => ψ)) = φ v * ψ w := by
  simp [ev_tmul]

theorem prod_ite_eq_fun {α β : Type*} [Fintype α] [DecidableEq β] (f g : α → β) :
    (∏ i, if f i = g i then (1 : K) else 0) = if f = g then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem ev_basis {n : Type*} [Fintype n] [DecidableEq n] (b : Basis n K W)
    (p : (ι → n) × (κ → n)) (x : MixedTensor K W ι κ) :
    ev κ (tprod K fun i => b.dualBasis (p.1 i)) (fun k => b (p.2 k)) x =
      ((Basis.piTensorProduct fun _ : ι => b).tensorProduct
        (Basis.piTensorProduct fun _ : κ => b.dualBasis)).repr x p := by
  obtain ⟨p1, p2⟩ := p
  set B := (Basis.piTensorProduct fun _ : ι => b).tensorProduct
    (Basis.piTensorProduct fun _ : κ => b.dualBasis)
  have : ev κ (tprod K fun i => b.dualBasis (p1 i)) (fun k => b (p2 k)) =
      Finsupp.lapply (p1, p2) ∘ₗ B.repr.toLinearMap := by
    refine B.ext fun q => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, Basis.repr_self,
      Finsupp.lapply_apply, Finsupp.single_apply]
    obtain ⟨q1, q2⟩ := q
    simp only [B, Basis.tensorProduct_apply', Basis.piTensorProduct_apply, ev_tmul,
      dualDistrib_apply, Basis.dualBasis_apply_self, prod_ite_eq_fun, Prod.mk.injEq]
    by_cases h1 : q1 = p1
    · by_cases h2 : q2 = p2
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
    · simp [h1]
  exact congr($this x)

/-- **The evaluations separate points.** -/
theorem ext_ev [FiniteDimensional K W] {x y : MixedTensor K W ι κ}
    (h : ∀ (φ : ι → Module.Dual K W) (w : κ → W),
      ev κ (tprod K φ) w x = ev κ (tprod K φ) w y) : x = y := by
  let b := Module.finBasis K W
  apply ((Basis.piTensorProduct fun _ : ι => b).tensorProduct
    (Basis.piTensorProduct fun _ : κ => b.dualBasis)).repr.injective
  ext p
  rw [← ev_basis, ← ev_basis, h]

theorem ev_mixedEquiv [FiniteDimensional K W] (T : ⨂[K] _ : ι, Module.Dual K W) (w : ι → W)
    (x : MixedTensor K W ι ι) :
    ev ι T w x = dualDistrib T (mixedEquiv K W ι x (tprod K w)) := by
  have : ev ι T w = dualDistrib T ∘ₗ LinearMap.applyₗ (tprod K w) ∘ₗ
      (mixedEquiv K W ι).toLinearMap := by
    ext a ψ
    simp [ev_tmul, mul_comm]
  exact congr($this x)

theorem ev_contraction [FiniteDimensional K W] (T : ⨂[K] _ : ι, Module.Dual K W) (w : ι → W)
    (π : Equiv.Perm ι) :
    ev ι T w (contraction K W ι π) = dualDistrib T (tprod K fun i => w (π.symm i)) := by
  rw [ev_mixedEquiv, mixedEquiv_contraction, permRep_tprod]

theorem ev_lTensor_permRep (T : ⨂[K] _ : ι, Module.Dual K W) (w : κ → W) (τ : Equiv.Perm κ)
    (y : MixedTensor K W ι κ) :
    ev κ T w ((permRep K (Module.Dual K W) κ τ).lTensor _ y) = ev κ T (fun k => w (τ k)) y := by
  have : ev κ T w ∘ₗ (permRep K (Module.Dual K W) κ τ).lTensor _ = ev κ T (fun k => w (τ k)) := by
    ext a ψ
    simp only [LinearMap.compMultilinearMap_apply, TensorProduct.AlgebraTensorModule.curry_apply,
      TensorProduct.curry_apply, LinearMap.restrictScalars_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.lTensor_tmul, permRep_tprod, ev_tmul, dualDistrib_apply]
    congr 1
    exact (Fintype.prod_equiv τ _ _ fun k => by simp).symm
  exact congr($this y)

theorem ev_extendDual (D : ⨂[K] _ : J, Module.Dual K W) (T : ⨂[K] _ : ι, Module.Dual K W)
    (w : κ ⊕ J → W) (y : MixedTensor K W ι κ) :
    ev (κ ⊕ J) T w (extendDual D y) =
      ev κ T (fun k => w (Sum.inl k)) y * dualDistrib D (tprod K fun j => w (Sum.inr j)) := by
  have : ev (κ ⊕ J) T w ∘ₗ extendDual D =
      dualDistrib D (tprod K fun j => w (Sum.inr j)) • ev κ T (fun k => w (Sum.inl k)) := by
    ext a ψ
    simp only [LinearMap.compMultilinearMap_apply, TensorProduct.AlgebraTensorModule.curry_apply,
      TensorProduct.curry_apply, LinearMap.restrictScalars_apply, LinearMap.coe_comp,
      Function.comp_apply, extendDual_tmul, ev_tmul, dualDistrib_tmulEquiv_tprod,
      LinearMap.smul_apply, smul_eq_mul]
    simp only [Function.comp_def]
    ring
  rw [mul_comm]
  exact congr($this y)

theorem ev_contractVec (D : ⨂[K] _ : J, Module.Dual K W) (T : ⨂[K] _ : ι, Module.Dual K W)
    (w : κ → W) (z : MixedTensor K W (ι ⊕ J) κ) :
    ev κ T w (contractVec D z) = ev κ (tmulEquiv K (Module.Dual K W) (T ⊗ₜ D)) w z := by
  have : ev κ T w ∘ₗ contractVec D = ev κ (tmulEquiv K (Module.Dual K W) (T ⊗ₜ D)) w := by
    ext g ψ
    simp only [contractVec, LinearMap.compMultilinearMap_apply,
      TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.restrictScalars_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, tmulEquiv_symm_apply, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, ev_tmul, map_smul, dualDistrib_tmulEquiv_tprod, smul_eq_mul]
    simp only [Function.comp_def]
    ring
  exact congr($this z)

/-- **Contracting a permutation contraction against `D`.** Contracting the slots `J` of
`c_π ∈ W^{⊗(ι ⊕ J)} ⊗ (W^∨)^{⊗(ι ⊕ J)}` against `D` gives `c_1 ⊗ D` with its dual slots permuted
by `π⁻¹`. -/
theorem contractVec_contraction [FiniteDimensional K W] (D : ⨂[K] _ : J, Module.Dual K W)
    (π : Equiv.Perm (ι ⊕ J)) :
    contractVec D (contraction K W (ι ⊕ J) π) =
      (permRep K (Module.Dual K W) (ι ⊕ J) π.symm).lTensor _
        (extendDual D (contraction K W ι 1)) := by
  refine ext_ev fun φ w => ?_
  rw [ev_contractVec, ev_contraction, dualDistrib_tmulEquiv_tprod, ev_lTensor_permRep,
    ev_extendDual, ev_contraction]
  have h1 (i : ι) : (1 : Equiv.Perm ι).symm i = i := rfl
  simp [Function.comp_def, h1]

end Extend

section LieAction

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {ι κ J : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J]

omit [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] [Fintype ι] in
/-- Permuting the factors commutes with the derivation action. -/
theorem permRep_mul_tensorDer [Fintype ι] {M : Type*} [AddCommGroup M] [Module K M]
    (τ : Equiv.Perm ι) (f : Module.End K M) :
    permRep K M ι τ * tensorDer ι f = tensorDer ι f * permRep K M ι τ := by
  ext v
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, permRep_tprod,
    tensorDer_tprod, map_sum]
  refine Fintype.sum_equiv τ _ _ fun i => ?_
  congr 1
  funext j
  by_cases h : j = τ i
  · subst h
    have e : τ.symm (τ i) = i := τ.symm_apply_apply i
    simp only [Function.update_self]
    erw [e, Function.update_self]
  · have h' : τ.symm j ≠ i := fun h'' => h (by rw [← h'', Equiv.apply_symm_apply])
    simp [Function.update_of_ne h, Function.update_of_ne h']

theorem lie_lTensor_permRep (X : Module.End K W) (τ : Equiv.Perm κ) (y : MixedTensor K W ι κ) :
    ⁅X, (permRep K (Module.Dual K W) κ τ).lTensor _ y⁆ =
      (permRep K (Module.Dual K W) κ τ).lTensor _ ⁅X, y⁆ := by
  rw [lie_mixedTensor, lie_mixedTensor, mixedLie_apply, mixedLie_apply, map_sub]
  congr 1
  · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      ← LinearMap.lTensor_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
      permRep_mul_tensorDer]

theorem lie_extendDual (X : Module.End K W) (D : ⨂[K] _ : J, Module.Dual K W)
    (y : MixedTensor K W ι κ) :
    ⁅X, extendDual D y⁆ = extendDual D ⁅X, y⁆ - extendDual (tensorDer J X.dualMap D) y := by
  rw [lie_mixedTensor, lie_mixedTensor]
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul t u =>
    simp only [mixedLie_apply, map_sub, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      extendDual_tmul, tensorDer_tmulEquiv, TensorProduct.tmul_add]
    abel

theorem lie_extendVec (X : Module.End K W) (D' : ⨂[K] _ : J, W) (v : MixedTensor K W ι κ) :
    ⁅X, extendVec D' v⁆ = extendVec D' ⁅X, v⁆ + extendVec (tensorDer J X D') v := by
  rw [lie_mixedTensor, lie_mixedTensor]
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul t u =>
    simp only [mixedLie_apply, map_sub, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      extendVec_tmul, tensorDer_tmulEquiv, TensorProduct.add_tmul]
    abel

omit [DecidableEq ι] [DecidableEq κ] in
/-- The identity of `W` acts on `W^{⊗ι} ⊗ (W^∨)^{⊗κ}` by `|ι| - |κ|`. -/
theorem one_lie_mixedTensor [DecidableEq ι] [DecidableEq κ] (z : MixedTensor K W ι κ) :
    ⁅(1 : Module.End K W), z⁆ = ((Fintype.card ι : K) - Fintype.card κ) • z := by
  have hd : (1 : Module.End K W).dualMap = 1 := LinearMap.dualMap_id
  rw [lie_mixedTensor, mixedLie_apply, tensorDer_one, hd, tensorDer_one]
  simp only [LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.smul_apply,
    rTensor_one_apply, lTensor_one_apply, ← sub_smul]

end LieAction

section SlInvariants

variable {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

omit [DecidableEq J] [Fintype J] in
/-- **In equal degrees, `sl(W)`-invariants are `gl(W)`-invariants.** If `|ι| = |κ|`, the identity
of `W` acts on `W^{⊗ι} ⊗ (W^∨)^{⊗κ}` by `0`, and `gl(W) = sl(W) + K · 1` (when `N ≥ 1`; when
`N = 0` every `X` is `0`). -/
theorem mem_maxTriv_slEnd_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : Fintype.card ι = Fintype.card κ) {v : MixedTensor K W ι κ} :
    v ∈ LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W ι κ) ↔
      v ∈ LieModule.maxTrivSubmodule K (Module.End K W) (MixedTensor K W ι κ) := by
  simp only [LieModule.mem_maxTrivSubmodule]
  refine ⟨fun hv X => ?_, fun hv X => by rw [LieSubalgebra.coe_bracket_of_module, hv]⟩
  have h0 (X : Module.End K W) (hX : X ∈ slEnd K W) : ⁅X, v⁆ = 0 := by
    have := hv ⟨X, hX⟩
    rwa [LieSubalgebra.coe_bracket_of_module] at this
  rcases eq_or_ne (finrank K W) 0 with hN | hN
  · have : Subsingleton W := Module.finrank_zero_iff.mp hN
    have hX : X = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
    rw [hX, zero_lie]
  · set c := LinearMap.trace K W X / finrank K W
    have hX0 : X - c • 1 ∈ slEnd K W := by
      rw [mem_slEnd, map_sub, map_smul, LinearMap.trace_one, smul_eq_mul,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN), sub_self]
    have h1 : ⁅(1 : Module.End K W), v⁆ = 0 := by
      rw [one_lie_mixedTensor, h, sub_self, zero_smul]
    rw [← sub_add_cancel X (c • 1), add_lie, smul_lie, h0 _ hX0, h1, smul_zero, add_zero]

omit [DecidableEq J] [Fintype J] in
/-- **The first fundamental theorem for `sl(W)` in equal degrees.** The `sl(W)`-invariants of
`W^{⊗ι} ⊗ (W^∨)^{⊗ι}` are the span of the permutation contractions `c_π` (the case `m = 0` of
`maxTriv_slEnd_eq_span_detPow`, in the natural slots).

Source: Goodman–Wallach, GTM 255, Ch. 5 (first fundamental theorem for `SL(V)`); Procesi,
*Lie Groups*, Ch. 11. -/
theorem maxTriv_slEnd_eq_span_contraction :
    (LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W ι ι) :
      Submodule K (MixedTensor K W ι ι)) = Submodule.span K (Set.range (contraction K W ι)) := by
  rw [← maxTriv_mixedLie_eq_span_contraction]
  ext v
  exact mem_maxTriv_slEnd_iff rfl

/-- **`a = b = 1`:** the `sl(W)`-invariants of `W ⊗ W^∨ ≃ End W` are the line through the
identity contraction (for every `N`, in particular `N = 2`). -/
example : (LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W (Fin 1) (Fin 1)) :
    Submodule K (MixedTensor K W (Fin 1) (Fin 1))) = K ∙ contraction K W (Fin 1) 1 := by
  rw [maxTriv_slEnd_eq_span_contraction, ← invariants_mixedRep_fin_one,
    invariants_mixedRep_eq_span_contraction]

/-- **`sl(W)`-invariants with extra dual slots, abstract form.** Let `D ∈ (W^∨)^{⊗J}` and
`D' ∈ W^{⊗J}` be `sl(W)`-invariant with `⟨D, D'⟩ ≠ 0`. Then the `sl(W)`-invariants of
`W^{⊗ι} ⊗ (W^∨)^{⊗(ι ⊕ J)}` are spanned by the tensors `c_1 ⊗ D` (the identity contraction on
the slots `ι`, then `D` on the slots `J`) with their dual slots permuted by any `τ`.

The proof: for an invariant `v`, `v ⊗ D'` is `sl(W)`-invariant in equal degrees, where the
identity acts by `0`, so it is `gl(W)`-invariant, a combination of contractions `c_π`
(`maxTriv_mixedLie_eq_span_contraction`). Contracting against `D` recovers `⟨D, D'⟩ v`
(`contractVec_extendVec`) and sends `c_π` to `c_1 ⊗ D` permuted by `π⁻¹`
(`contractVec_contraction`). -/
theorem maxTriv_slEnd_eq_span (D : ⨂[K] _ : J, Module.Dual K W) (D' : ⨂[K] _ : J, W)
    (hD : ∀ X ∈ slEnd K W, tensorDer J X.dualMap D = 0)
    (hD' : ∀ X ∈ slEnd K W, tensorDer J X D' = 0) (hDD' : dualDistrib D D' ≠ 0) :
    (LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W ι (ι ⊕ J)) :
      Submodule K (MixedTensor K W ι (ι ⊕ J))) =
      Submodule.span K (Set.range fun τ : Equiv.Perm (ι ⊕ J) =>
        (permRep K (Module.Dual K W) (ι ⊕ J) τ).lTensor _
          (extendDual D (contraction K W ι 1))) := by
  apply le_antisymm
  · intro v hv
    rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hv
    have hsl (X : Module.End K W) (hX : X ∈ slEnd K W) : ⁅X, v⁆ = 0 := by
      have := hv ⟨X, hX⟩
      rwa [LieSubalgebra.coe_bracket_of_module] at this
    have h0 (X : Module.End K W) (hX : X ∈ slEnd K W) : ⁅X, extendVec D' v⁆ = 0 := by
      rw [lie_extendVec, hsl X hX, hD' X hX, map_zero, extendVec_zero, LinearMap.zero_apply,
        add_zero]
    have hgl : extendVec D' v ∈ (LieModule.maxTrivSubmodule K (Module.End K W)
        (MixedTensor K W (ι ⊕ J) (ι ⊕ J)) : Submodule K _) := by
      rw [LieSubmodule.mem_toSubmodule, ← mem_maxTriv_slEnd_iff rfl,
        LieModule.mem_maxTrivSubmodule]
      exact fun ⟨X, hX⟩ => by rw [LieSubalgebra.coe_bracket_of_module, h0 X hX]
    rw [maxTriv_mixedLie_eq_span_contraction] at hgl
    have hmap := Submodule.mem_map_of_mem (f := contractVec D) hgl
    rw [Submodule.map_span, contractVec_extendVec] at hmap
    have hv' : v = (dualDistrib D D')⁻¹ • (dualDistrib D D' • v) := by
      rw [smul_smul, inv_mul_cancel₀ hDD', one_smul]
    rw [hv']
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ hmap)
    rintro _ ⟨_, ⟨π, rfl⟩, rfl⟩
    exact ⟨π.symm, (contractVec_contraction D π).symm⟩
  · rw [Submodule.span_le]
    rintro _ ⟨τ, rfl⟩
    rw [SetLike.mem_coe, LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
    rintro ⟨X, hX⟩
    have hc : contraction K W ι 1 ∈ (LieModule.maxTrivSubmodule K (Module.End K W)
        (MixedTensor K W ι ι) : Submodule K _) := by
      rw [maxTriv_mixedLie_eq_span_contraction]
      exact Submodule.subset_span ⟨1, rfl⟩
    rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hc
    rw [LieSubalgebra.coe_bracket_of_module, lie_lTensor_permRep, lie_extendDual, hD X hX,
      extendDual_zero, LinearMap.zero_apply, sub_zero, hc X, map_zero, map_zero]

variable (ι) in
/-- **The `sl(W)`-invariants of `W^{⊗a} ⊗ (W^∨)^{⊗(a + mN)}` (T8(a), Lie form, `b = a + mN`).**
Over a field of characteristic zero, with `N = finrank K W`, `a = |ι|` and the dual slots
`ι ⊕ Blocks N m` (`a` slots, then `m` blocks of `N`), the `sl(W)`-invariants are spanned by the
tensors
`(1 ⊗ τ) (c_1 ⊗ ε^{⊗m})`, `τ ∈ Perm (ι ⊕ Blocks N m)`:
the identity contraction pairing `W`-slot `i` with dual slot `inl i`, the determinant tensors
`ε` on the blocks, and then the dual slots permuted by `τ` (`permRep`, which moves slot `s` to
slot `τ s`). Taking `τ = π ⊕ 1` gives `c_π ⊗ ε^{⊗m}`.

Source: Goodman–Wallach, *Symmetry, Representations, and Invariants*, GTM 255, Ch. 5 (first
fundamental theorem for `SL(V)`); Procesi, *Lie Groups*, Ch. 11; Weyl, *The Classical Groups*,
Ch. II. -/
theorem maxTriv_slEnd_eq_span_detPow (m : ℕ) :
    (LieModule.maxTrivSubmodule K (slEnd K W)
        (MixedTensor K W ι (ι ⊕ Blocks (finrank K W) m)) :
      Submodule K (MixedTensor K W ι (ι ⊕ Blocks (finrank K W) m))) =
      Submodule.span K (Set.range fun τ : Equiv.Perm (ι ⊕ Blocks (finrank K W) m) =>
        (permRep K (Module.Dual K W) _ τ).lTensor _
          (extendDual (detPow K W m) (contraction K W ι 1))) :=
  maxTriv_slEnd_eq_span _ (detPowDual K W m)
    (fun X hX => by rw [tensorDer_detPow, mem_slEnd.mp hX, mul_zero, zero_smul])
    (fun X hX => by rw [tensorDer_detPowDual, mem_slEnd.mp hX, mul_zero, zero_smul])
    (by
      rw [dualDistrib_detPow]
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

end SlInvariants

section Weights

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- The diagonal endomorphism `b i ↦ f i • b i` in a basis `b`.

Source: Fulton–Harris, *Representation Theory*, Lecture 15 (the Cartan subalgebra of
`sl_n`). -/
def diagEnd (b : Basis n K W) (f : n → K) : Module.End K W :=
  b.constr K fun i => f i • b i

omit [Fintype n] [DecidableEq n] in
theorem diagEnd_apply_basis (b : Basis n K W) (f : n → K) (i : n) :
    diagEnd b f (b i) = f i • b i :=
  b.constr_basis _ _ _

/-- The constant `f = c` gives `c • 1`. -/
example (b : Basis n K W) (c : K) : diagEnd b (fun _ => c) = c • 1 :=
  b.ext fun i => by simp [diagEnd_apply_basis]

theorem dualMap_diagEnd_dualBasis (b : Basis n K W) (f : n → K) (i : n) :
    (diagEnd b f).dualMap (b.dualBasis i) = f i • b.dualBasis i := by
  refine b.ext fun j => ?_
  rw [LinearMap.dualMap_apply, diagEnd_apply_basis, map_smul, LinearMap.smul_apply,
    Basis.dualBasis_apply_self, smul_eq_mul, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · simp

theorem trace_diagEnd (b : Basis n K W) (f : n → K) :
    LinearMap.trace K W (diagEnd b f) = ∑ i, f i := by
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, diagEnd_apply_basis, map_smul,
    Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (ι κ) in
/-- The basis `e_α ⊗ e^∨_β` of `W^{⊗ι} ⊗ (W^∨)^{⊗κ}`, `α : ι → n`, `β : κ → n`
(`mixedBasis_apply`).

Source: Goodman–Wallach, GTM 255, Ch. 5 (tensor bases of mixed tensors). -/
def mixedBasis (b : Basis n K W) : Basis ((ι → n) × (κ → n)) K (MixedTensor K W ι κ) :=
  (Basis.piTensorProduct fun _ : ι => b).tensorProduct
    (Basis.piTensorProduct fun _ : κ => b.dualBasis)

omit [DecidableEq ι] [DecidableEq κ] in
theorem mixedBasis_apply (b : Basis n K W) (p : (ι → n) × (κ → n)) :
    mixedBasis ι κ b p =
      tprod K (fun s => b (p.1 s)) ⊗ₜ tprod K (fun t => b.dualBasis (p.2 t)) := by
  rw [mixedBasis, Basis.tensorProduct_apply', Basis.piTensorProduct_apply,
    Basis.piTensorProduct_apply]

omit [DecidableEq ι] [DecidableEq κ] in
/-- On `W ⊗ W^∨`, `mixedBasis` is `e_i ⊗ e^∨_j`. -/
example (b : Basis n K W) (i j : n) :
    mixedBasis (Fin 1) (Fin 1) b (fun _ => i, fun _ => j) =
      tprod K (fun _ => b i) ⊗ₜ tprod K (fun _ => b.dualBasis j) :=
  mixedBasis_apply b _

/-- The weight of `e_α ⊗ e^∨_β` for the diagonal `f`: `∑ₛ f (α s) - ∑ₜ f (β t)`
(`lie_diagEnd_mixedBasis`).

Source: Fulton–Harris, *Representation Theory*, Lecture 15 (weights of tensor
representations of `sl_n`). -/
def weight (f : n → K) (p : (ι → n) × (κ → n)) : K :=
  ∑ s, f (p.1 s) - ∑ t, f (p.2 t)

omit [DecidableEq n] [DecidableEq ι] [DecidableEq κ] in
/-- A constant `f = c` has weight `(|ι| - |κ|) c`. -/
example (c : K) (p : (ι → n) × (κ → n)) :
    weight (fun _ => c) p = ((Fintype.card ι : K) - Fintype.card κ) * c := by
  simp [weight, sub_mul]

omit [Fintype ι] in
theorem tprod_update_smul_self {M : Type*} [AddCommGroup M] [Module K M] (v : ι → M) (s : ι)
    (c : K) : tprod K (Function.update v s (c • v s)) = c • tprod K v := by
  have := (PiTensorProduct.tprod K).map_update_smul v s c (v s)
  rwa [Function.update_eq_self] at this

/-- The diagonal acts on `e_α ⊗ e^∨_β` by its weight. -/
theorem lie_diagEnd_mixedBasis (b : Basis n K W) (f : n → K) (p : (ι → n) × (κ → n)) :
    ⁅diagEnd b f, mixedBasis ι κ b p⁆ = weight f p • mixedBasis ι κ b p := by
  rw [mixedBasis_apply, weight]
  conv_rhs => simp only [sub_smul, TensorProduct.smul_tmul']
  rw [lie_mixedTensor, mixedLie_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    tensorDer_tprod, tensorDer_tprod]
  simp only [diagEnd_apply_basis, dualMap_diagEnd_dualBasis]
  simp only [tprod_update_smul_self (fun s => b (p.1 s)),
    tprod_update_smul_self (fun t => b.dualBasis (p.2 t)), ← Finset.sum_smul,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]

theorem repr_lie_diagEnd (b : Basis n K W) (f : n → K) (x : MixedTensor K W ι κ)
    (p : (ι → n) × (κ → n)) :
    (mixedBasis ι κ b).repr ⁅diagEnd b f, x⁆ p = weight f p * (mixedBasis ι κ b).repr x p := by
  have : Finsupp.lapply p ∘ₗ (mixedBasis ι κ b).repr.toLinearMap ∘ₗ mixedLie K W ι κ (diagEnd b f) =
      weight f p • (Finsupp.lapply p ∘ₗ (mixedBasis ι κ b).repr.toLinearMap) := by
    refine (mixedBasis ι κ b).ext fun q => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, ← lie_mixedTensor,
      lie_diagEnd_mixedBasis, LinearEquiv.coe_coe, map_smul, Basis.repr_self,
      Finsupp.lapply_apply, Finsupp.single_apply, LinearMap.smul_apply,
      smul_eq_mul]
    split_ifs with h
    · rw [h]
    · simp
  exact congr($this x)

omit [Fintype n] [DecidableEq ι] [DecidableEq κ] in
/-- The weight of `e_k - e_l` is the difference of the slot counts. -/
theorem weight_sub_single (k l : n) (p : (ι → n) × (κ → n)) :
    weight (fun i => (if i = k then (1 : K) else 0) - if i = l then 1 else 0) p =
      (((univ.filter fun s => p.1 s = k).card - (univ.filter fun t => p.2 t = k).card -
        ((univ.filter fun s => p.1 s = l).card - (univ.filter fun t => p.2 t = l).card) : ℤ) :
          K) := by
  simp only [weight, Finset.sum_sub_distrib, Finset.sum_boole]
  push_cast
  ring

variable [CharZero K] [FiniteDimensional K W]

/-- **No `sl(W)`-invariants unless `N ∣ b - a`.** With `a = |ι|`, `b = |κ|` and
`N = finrank K W`: if `N` does not divide `b - a`, then `W^{⊗a} ⊗ (W^∨)^{⊗b}` has no nonzero
`sl(W)`-invariants.

The route is the weights of the diagonal torus: `diag(e_k - e_l)` lies in `sl(W)` and acts on
`e_α ⊗ e^∨_β` by `c_k - c_l`, where `c_k` is the number of `W`-slots of `α` equal to `k` minus the
number of dual slots of `β` equal to `k`. An invariant can only have coefficients where all
`c_k` agree, and then `a - b = ∑ c_k = N c_0`.

Source: Fulton–Harris, *Representation Theory*, Lecture 15 (weights of `sl_n`-representations);
Goodman–Wallach, GTM 255, Ch. 5 (first fundamental theorem for `SL(V)`). -/
theorem maxTriv_slEnd_eq_bot
    (h : ¬ (finrank K W : ℤ) ∣ (Fintype.card κ : ℤ) - Fintype.card ι) :
    LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W ι κ) = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]
  intro v hv
  rw [LieModule.mem_maxTrivSubmodule] at hv
  set b := Module.finBasis K W
  apply (mixedBasis ι κ b).repr.injective
  ext p
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hp
  let c : Fin (finrank K W) → ℤ := fun k =>
    (univ.filter fun s => p.1 s = k).card - (univ.filter fun t => p.2 t = k).card
  have hc (k l : Fin (finrank K W)) : c k = c l := by
    let f : Fin (finrank K W) → K := fun i => (if i = k then 1 else 0) - if i = l then 1 else 0
    have hf : diagEnd b f ∈ slEnd K W := by
      rw [mem_slEnd, trace_diagEnd]
      simp [f, Finset.sum_sub_distrib]
    have h0 := hv ⟨_, hf⟩
    rw [LieSubalgebra.coe_bracket_of_module] at h0
    have h1 := congrArg (fun x => (mixedBasis ι κ b).repr x p) h0
    simp only [repr_lie_diagEnd, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · rw [weight_sub_single, Int.cast_eq_zero] at h2
      simp only [c]
      omega
    · exact absurd h2 hp
  have hsum : ∑ k, c k = (Fintype.card ι : ℤ) - Fintype.card κ := by
    simp only [c, Finset.sum_sub_distrib]
    rw [← Nat.cast_sum, ← Nat.cast_sum,
      ← Finset.card_eq_sum_card_fiberwise fun s _ => Finset.mem_univ (p.1 s),
      ← Finset.card_eq_sum_card_fiberwise fun t _ => Finset.mem_univ (p.2 t),
      Finset.card_univ, Finset.card_univ]
  apply h
  rcases Nat.eq_zero_or_pos (finrank K W) with hN | hN
  · have : ∑ k, c k = 0 := by
      rw [Finset.univ_eq_empty_iff.mpr (by rw [hN]; infer_instance), Finset.sum_empty]
    rw [hN, Nat.cast_zero, zero_dvd_iff]
    omega
  · have h0 : ∑ k, c k = finrank K W * c ⟨0, hN⟩ := by
      rw [Finset.sum_congr rfl fun k _ => hc k ⟨0, hN⟩, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    exact ⟨-c ⟨0, hN⟩, by rw [mul_neg, ← h0, hsum, neg_sub]⟩

/-- **Falsification, `N = 2`, `a = 0`, `b = 1`:** `W^∨` has no nonzero `sl(W)`-invariant. -/
example (h : finrank K W = 2) :
    LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W (Fin 0) (Fin 1)) = ⊥ :=
  maxTriv_slEnd_eq_bot (by rw [h]; decide)

end Weights

section ExtendW

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {ι κ J : Type*} [Fintype J]

/-- Contraction of the dual slots `J` of `(W^∨)^{⊗(κ ⊕ J)}` against `D' ∈ W^{⊗J}`,
`W^{⊗ι} ⊗ (W^∨)^{⊗(κ ⊕ J)} → W^{⊗ι} ⊗ (W^∨)^{⊗κ}`.

Source: Goodman–Wallach, GTM 255, Ch. 5 (contractions of mixed tensors). -/
def contractDual (D' : ⨂[K] _ : J, W) : MixedTensor K W ι (κ ⊕ J) →ₗ[K] MixedTensor K W ι κ :=
  ((TensorProduct.rid K _).toLinearMap ∘ₗ
    (LinearMap.applyₗ D' ∘ₗ dualDistrib).lTensor _ ∘ₗ
      (tmulEquiv K (Module.Dual K W)).symm.toLinearMap).lTensor _

/-- Appending `D` and contracting against `D'` multiplies by `⟨D, D'⟩`. -/
theorem contractDual_extendDual (D : ⨂[K] _ : J, Module.Dual K W) (D' : ⨂[K] _ : J, W)
    (v : MixedTensor K W ι κ) : contractDual D' (extendDual D v) = dualDistrib D D' • v := by
  have : ((TensorProduct.rid K _).toLinearMap ∘ₗ
      (LinearMap.applyₗ D' ∘ₗ dualDistrib).lTensor _ ∘ₗ
        (tmulEquiv K (Module.Dual K W)).symm.toLinearMap) ∘ₗ
        ((tmulEquiv K (Module.Dual K W)).toLinearMap ∘ₗ
          (TensorProduct.mk K (⨂[K] _ : κ, Module.Dual K W) _).flip D) =
      dualDistrib D D' • LinearMap.id := by
    ext t
    simp
  rw [contractDual, extendDual, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, this,
    LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply, LinearMap.id_apply]

/-- Contracting `u ⊗ D` against `D'`, on `W ⊗ W^∨`. -/
example (D : ⨂[K] _ : J, Module.Dual K W) (D' : ⨂[K] _ : J, W)
    (v : MixedTensor K W (Fin 1) (Fin 1)) :
    contractDual D' (extendDual D v) = dualDistrib D D' • v :=
  contractDual_extendDual D D' v

variable [Fintype ι] [Fintype κ]

variable (κ) in
/-- `ev` with a general tensor `S ∈ W^{⊗κ}` in place of `w₁ ⊗ ⋯ ⊗ w_k`:
`t ⊗ u ↦ ⟨T, t⟩ ⟨u, S⟩`.

Source: Goodman–Wallach, GTM 255, Ch. 5 (mixed tensors as multilinear functions). -/
def ev₂ (T : ⨂[K] _ : ι, Module.Dual K W) (S : ⨂[K] _ : κ, W) : MixedTensor K W ι κ →ₗ[K] K :=
  LinearMap.mul' K K ∘ₗ TensorProduct.map (dualDistrib T) (LinearMap.applyₗ S ∘ₗ dualDistrib)

theorem ev₂_tprod (T : ⨂[K] _ : ι, Module.Dual K W) (w : κ → W) :
    ev₂ κ T (tprod K w) = ev κ T w :=
  rfl

/-- On `W ⊗ W^∨`, `ev₂` is `⟨φ, v⟩ ⟨ψ, S⟩`. -/
example (φ ψ : Module.Dual K W) (v : W) (S : ⨂[K] _ : Fin 1, W) :
    ev₂ (Fin 1) (tprod K fun _ => φ) S
      (tprod K (fun _ : Fin 1 => v) ⊗ₜ tprod K (fun _ : Fin 1 => ψ)) =
        φ v * dualDistrib (tprod K fun _ => ψ) S := by
  simp [ev₂]

omit [Fintype κ] in
theorem mixedEquiv_tmul [FiniteDimensional K W] (t : ⨂[K] _ : ι, W)
    (u : ⨂[K] _ : ι, Module.Dual K W) (S : ⨂[K] _ : ι, W) :
    mixedEquiv K W ι (t ⊗ₜ u) S = dualDistrib u S • t := by
  have : mixedEquiv K W ι (t ⊗ₜ u) = (dualDistrib u).smulRight t := by
    ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.smulRight_apply]
    induction u using PiTensorProduct.induction_on with
    | smul_tprod c ψ =>
      rw [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply, mixedEquiv_tmul_tprod, map_smul,
        LinearMap.smul_apply, dualDistrib_apply, smul_smul, smul_eq_mul]
    | add u u' hu hu' =>
      rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hu, hu', map_add,
        LinearMap.add_apply, add_smul]
  rw [this, LinearMap.smulRight_apply]

omit [Fintype κ] in
theorem ev₂_mixedEquiv [FiniteDimensional K W] (T : ⨂[K] _ : ι, Module.Dual K W)
    (S : ⨂[K] _ : ι, W) (x : MixedTensor K W ι ι) :
    ev₂ ι T S x = dualDistrib T (mixedEquiv K W ι x S) := by
  have : ev₂ ι T S = dualDistrib T ∘ₗ LinearMap.applyₗ S ∘ₗ (mixedEquiv K W ι).toLinearMap := by
    refine TensorProduct.ext' fun t u => ?_
    simp [ev₂, mixedEquiv_tmul, mul_comm]
  exact congr($this x)

omit [Fintype κ] in
theorem ev₂_contraction [FiniteDimensional K W] (T : ⨂[K] _ : ι, Module.Dual K W)
    (S : ⨂[K] _ : ι, W) (π : Equiv.Perm ι) :
    ev₂ ι T S (contraction K W ι π) = dualDistrib T (permRep K W ι π S) := by
  rw [ev₂_mixedEquiv, mixedEquiv_contraction]

omit [Fintype ι] in
theorem dualDistrib_tprod_permRep [Fintype ι] (φ : ι → Module.Dual K W) (π : Equiv.Perm ι)
    (S : ⨂[K] _ : ι, W) :
    dualDistrib (tprod K φ) (permRep K W ι π S) = dualDistrib (tprod K fun i => φ (π i)) S := by
  have : dualDistrib (tprod K φ) ∘ₗ permRep K W ι π = dualDistrib (tprod K fun i => φ (π i)) := by
    ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      permRep_tprod, dualDistrib_apply]
    exact (Fintype.prod_equiv π _ _ fun i => by simp).symm
  exact congr($this S)

omit [Fintype ι] [Fintype κ] in
theorem dualDistrib_tprod_tmulEquiv [Fintype ι] (φ : ι ⊕ J → Module.Dual K W)
    (S : ⨂[K] _ : ι, W) (D' : ⨂[K] _ : J, W) :
    dualDistrib (tprod K φ) (tmulEquiv K W (S ⊗ₜ D')) =
      dualDistrib (tprod K fun i => φ (Sum.inl i)) S *
        dualDistrib (tprod K fun j => φ (Sum.inr j)) D' := by
  have : dualDistrib (tprod K φ) ∘ₗ (tmulEquiv K W).toLinearMap =
      LinearMap.mul' K K ∘ₗ TensorProduct.map (dualDistrib (tprod K fun i => φ (Sum.inl i)))
        (dualDistrib (tprod K fun j => φ (Sum.inr j))) := by
    ext a b
    simp [Fintype.prod_sum_type]
  exact congr($this (S ⊗ₜ D'))

theorem ev₂_contractDual (D' : ⨂[K] _ : J, W) (T : ⨂[K] _ : ι, Module.Dual K W)
    (S : ⨂[K] _ : κ, W) (z : MixedTensor K W ι (κ ⊕ J)) :
    ev₂ κ T S (contractDual D' z) = ev₂ (κ ⊕ J) T (tmulEquiv K W (S ⊗ₜ D')) z := by
  have : ev₂ κ T S ∘ₗ contractDual D' = ev₂ (κ ⊕ J) T (tmulEquiv K W (S ⊗ₜ D')) := by
    refine TensorProduct.ext' fun t u => ?_
    induction u using PiTensorProduct.induction_on with
    | smul_tprod c ψ =>
      simp only [contractDual, ev₂, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.lTensor_tmul, TensorProduct.tmul_smul, map_smul, LinearEquiv.coe_coe,
        tmulEquiv_symm_apply, TensorProduct.rid_tmul, TensorProduct.map_tmul,
        LinearMap.applyₗ_apply_apply, LinearMap.mul'_apply, smul_eq_mul]
      rw [dualDistrib_tprod_tmulEquiv]
      ring
    | add u u' hu hu' => rw [TensorProduct.tmul_add, map_add, map_add, hu, hu']
  exact congr($this z)

omit [Fintype J] in
theorem ev_rTensor_permRep (φ : ι → Module.Dual K W) (w : κ → W) (τ : Equiv.Perm ι)
    (y : MixedTensor K W ι κ) :
    ev κ (tprod K φ) w ((permRep K W ι τ).rTensor _ y) = ev κ (tprod K fun i => φ (τ i)) w y := by
  have : ev κ (tprod K φ) w ∘ₗ (permRep K W ι τ).rTensor _ = ev κ (tprod K fun i => φ (τ i)) w :=
    TensorProduct.ext' fun t u => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul, ev_tmul,
        dualDistrib_tprod_permRep]
  exact congr($this y)

theorem ev_extendVec (D' : ⨂[K] _ : J, W) (φ : ι ⊕ J → Module.Dual K W) (w : κ → W)
    (y : MixedTensor K W ι κ) :
    ev κ (tprod K φ) w (extendVec D' y) =
      ev κ (tprod K fun i => φ (Sum.inl i)) w y *
        dualDistrib (tprod K fun j => φ (Sum.inr j)) D' := by
  have : ev κ (tprod K φ) w ∘ₗ extendVec D' =
      dualDistrib (tprod K fun j => φ (Sum.inr j)) D' • ev κ (tprod K fun i => φ (Sum.inl i)) w :=
    TensorProduct.ext' fun t u => by
      simp only [LinearMap.coe_comp, Function.comp_apply, extendVec_tmul, ev_tmul,
        dualDistrib_tprod_tmulEquiv, LinearMap.smul_apply, smul_eq_mul]
      ring
  rw [mul_comm]
  exact congr($this y)

omit [Fintype κ] in
/-- **Contracting a permutation contraction against `D'`.** Contracting the dual slots `J` of
`c_π ∈ W^{⊗(ι ⊕ J)} ⊗ (W^∨)^{⊗(ι ⊕ J)}` against `D'` gives `c_1 ⊗ D'` with its `W`-slots
permuted by `π`. -/
theorem contractDual_contraction [FiniteDimensional K W] [DecidableEq ι] [DecidableEq J]
    (D' : ⨂[K] _ : J, W) (π : Equiv.Perm (ι ⊕ J)) :
    contractDual D' (contraction K W (ι ⊕ J) π) =
      (permRep K W (ι ⊕ J) π).rTensor _ (extendVec D' (contraction K W ι 1)) := by
  refine ext_ev fun φ w => ?_
  conv_lhs => rw [← ev₂_tprod]
  rw [ev₂_contractDual, ev₂_contraction, dualDistrib_tprod_permRep, dualDistrib_tprod_tmulEquiv,
    ev_rTensor_permRep, ev_extendVec, ev_contraction]
  have h1 (i : ι) : (1 : Equiv.Perm ι).symm i = i := rfl
  simp [h1]

end ExtendW

section LieActionW

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem lie_rTensor_permRep (X : Module.End K W) (τ : Equiv.Perm ι) (y : MixedTensor K W ι κ) :
    ⁅X, (permRep K W ι τ).rTensor _ y⁆ = (permRep K W ι τ).rTensor _ ⁅X, y⁆ := by
  rw [lie_mixedTensor, lie_mixedTensor, mixedLie_apply, mixedLie_apply, map_sub]
  congr 1
  · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ← LinearMap.rTensor_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
      permRep_mul_tensorDer]
  · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]

end LieActionW

section SlInvariantsW

variable {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

/-- **`sl(W)`-invariants with extra `W`-slots, abstract form.** Let `D ∈ (W^∨)^{⊗J}` and
`D' ∈ W^{⊗J}` be `sl(W)`-invariant with `⟨D, D'⟩ ≠ 0`. Then the `sl(W)`-invariants of
`W^{⊗(ι ⊕ J)} ⊗ (W^∨)^{⊗ι}` are spanned by the tensors `c_1 ⊗ D'` (the identity contraction on
the slots `ι`, then `D'` on the `W`-slots `J`) with their `W`-slots permuted by any `τ`.

The proof mirrors `maxTriv_slEnd_eq_span`: append `D` on the dual side, use the first
fundamental theorem for `gl(W)` in equal degrees, and contract against `D'`
(`contractDual_extendDual`, `contractDual_contraction`). -/
theorem maxTriv_slEnd_eq_span_vec (D : ⨂[K] _ : J, Module.Dual K W) (D' : ⨂[K] _ : J, W)
    (hD : ∀ X ∈ slEnd K W, tensorDer J X.dualMap D = 0)
    (hD' : ∀ X ∈ slEnd K W, tensorDer J X D' = 0) (hDD' : dualDistrib D D' ≠ 0) :
    (LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W (ι ⊕ J) ι) :
      Submodule K (MixedTensor K W (ι ⊕ J) ι)) =
      Submodule.span K (Set.range fun τ : Equiv.Perm (ι ⊕ J) =>
        (permRep K W (ι ⊕ J) τ).rTensor _ (extendVec D' (contraction K W ι 1))) := by
  apply le_antisymm
  · intro v hv
    rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hv
    have hsl (X : Module.End K W) (hX : X ∈ slEnd K W) : ⁅X, v⁆ = 0 := by
      have := hv ⟨X, hX⟩
      rwa [LieSubalgebra.coe_bracket_of_module] at this
    have hgl : extendDual D v ∈ (LieModule.maxTrivSubmodule K (Module.End K W)
        (MixedTensor K W (ι ⊕ J) (ι ⊕ J)) : Submodule K _) := by
      rw [LieSubmodule.mem_toSubmodule, ← mem_maxTriv_slEnd_iff rfl,
        LieModule.mem_maxTrivSubmodule]
      exact fun ⟨X, hX⟩ => by
        rw [LieSubalgebra.coe_bracket_of_module, lie_extendDual, hsl X hX, hD X hX, map_zero,
          extendDual_zero, LinearMap.zero_apply, sub_zero]
    rw [maxTriv_mixedLie_eq_span_contraction] at hgl
    have hmap := Submodule.mem_map_of_mem (f := contractDual D') hgl
    rw [Submodule.map_span, contractDual_extendDual] at hmap
    have hv' : v = (dualDistrib D D')⁻¹ • (dualDistrib D D' • v) := by
      rw [smul_smul, inv_mul_cancel₀ hDD', one_smul]
    rw [hv']
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ hmap)
    rintro _ ⟨_, ⟨π, rfl⟩, rfl⟩
    exact ⟨π, (contractDual_contraction D' π).symm⟩
  · rw [Submodule.span_le]
    rintro _ ⟨τ, rfl⟩
    rw [SetLike.mem_coe, LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
    rintro ⟨X, hX⟩
    have hc : contraction K W ι 1 ∈ (LieModule.maxTrivSubmodule K (Module.End K W)
        (MixedTensor K W ι ι) : Submodule K _) := by
      rw [maxTriv_mixedLie_eq_span_contraction]
      exact Submodule.subset_span ⟨1, rfl⟩
    rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hc
    rw [LieSubalgebra.coe_bracket_of_module, lie_rTensor_permRep, lie_extendVec, hD' X hX,
      extendVec_zero, LinearMap.zero_apply, add_zero, hc X, map_zero, map_zero]

variable (ι) in
/-- **The `sl(W)`-invariants of `W^{⊗(b + mN)} ⊗ (W^∨)^{⊗b}` (T8(a), Lie form, `a = b + mN`).**
Over a field of characteristic zero, with `N = finrank K W`, `b = |ι|` and the `W`-slots
`ι ⊕ Blocks N m`, the `sl(W)`-invariants are spanned by the tensors
`(τ ⊗ 1) (c_1 ⊗ (ε^∨)^{⊗m})`, `τ ∈ Perm (ι ⊕ Blocks N m)`: the identity contraction pairing
`W`-slot `inl i` with dual slot `i`, the dual determinant tensors `ε^∨` on the blocks, and then the
`W`-slots permuted by `τ` (`permRep` moves slot `s` to slot `τ s`).

Source: Goodman–Wallach, *Symmetry, Representations, and Invariants*, GTM 255, Ch. 5 (first
fundamental theorem for `SL(V)`); Procesi, *Lie Groups*, Ch. 11. -/
theorem maxTriv_slEnd_eq_span_detPowDual (m : ℕ) :
    (LieModule.maxTrivSubmodule K (slEnd K W)
        (MixedTensor K W (ι ⊕ Blocks (finrank K W) m) ι) :
      Submodule K (MixedTensor K W (ι ⊕ Blocks (finrank K W) m) ι)) =
      Submodule.span K (Set.range fun τ : Equiv.Perm (ι ⊕ Blocks (finrank K W) m) =>
        (permRep K W _ τ).rTensor _ (extendVec (detPowDual K W m) (contraction K W ι 1))) :=
  maxTriv_slEnd_eq_span_vec (detPow K W m) _
    (fun X hX => by rw [tensorDer_detPow, mem_slEnd.mp hX, mul_zero, zero_smul])
    (fun X hX => by rw [tensorDer_detPowDual, mem_slEnd.mp hX, mul_zero, zero_smul])
    (by
      rw [dualDistrib_detPow]
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

end SlInvariantsW

section TopDegree

/-- Pairing the antisymmetrization with a permuted pure tensor multiplies by the sign. -/
theorem dualDistrib_antisymTensor_tprod_perm {K M ι : Type*} [Field K] [AddCommGroup M]
    [Module K M] [Fintype ι] [DecidableEq ι] (f : ι → Module.Dual K M) (u : ι → M)
    (σ : Equiv.Perm ι) :
    dualDistrib (antisymTensor K (Module.Dual K M) ι f) (tprod K fun i => u (σ i)) =
      (Equiv.Perm.sign σ : ℤ) * dualDistrib (antisymTensor K (Module.Dual K M) ι f)
        (tprod K u) := by
  simp only [antisymTensor_apply, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    dualDistrib_apply, zsmul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun ρ => ?_
  simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul,
    Int.cast_mul, Equiv.Perm.mul_apply]
  have hp : ∏ i, f (ρ (σ⁻¹ i)) (u i) = ∏ i, f (ρ i) (u (σ i)) := by
    rw [← Equiv.prod_comp σ (fun j => f (ρ (σ⁻¹ j)) (u j))]
    simp
  rw [hp]
  have h : ((Equiv.Perm.sign σ : ℤ) : K) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  generalize ((Equiv.Perm.sign σ : ℤ) : K) = s at h ⊢
  generalize ((Equiv.Perm.sign ρ : ℤ) : K) = r
  generalize ∏ x, (f (ρ x)) (u (σ x)) = P
  linear_combination (-(r * P)) * h

variable {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]

/-- The tensor `ε ∈ (W^∨)^{⊗N}` as a mixed tensor with no `W`-slots: `c_1 ⊗ ε` with
`c_1 = 1 ∈ W^{⊗0} ⊗ (W^∨)^{⊗0}`, in the slots `Fin 0 ⊕ Fin N` of `maxTriv_slEnd_eq_span`.

Source: Goodman–Wallach, GTM 255, Ch. 5 (the determinant as an `SL(V)`-invariant). -/
abbrev detMixed (K W : Type*) [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    MixedTensor K W (Fin 0) (Fin 0 ⊕ Fin (finrank K W)) :=
  extendDual (detTensor K W) (contraction K W (Fin 0) 1)

omit [CharZero K] in
/-- Permuting the dual slots of `ε` multiplies it by the sign. -/
theorem lTensor_permRep_detMixed (τ : Equiv.Perm (Fin 0 ⊕ Fin (finrank K W))) :
    (permRep K (Module.Dual K W) _ τ).lTensor _ (detMixed K W) =
      ((Equiv.Perm.sign τ : ℤ) : K) • detMixed K W := by
  set e := Equiv.emptySum (Fin 0) (Fin (finrank K W))
  refine ext_ev fun φ w => ?_
  rw [ev_lTensor_permRep, map_smul, ev_extendDual, ev_extendDual, smul_eq_mul]
  have hτ (j : Fin (finrank K W)) : τ (Sum.inr j) = Sum.inr (e.permCongr τ j) := by
    rcases h : τ (Sum.inr j) with i | i
    · exact i.elim0
    · simp [Equiv.permCongr_apply, e, h]
  simp only [hτ]
  rw [detTensor_eq, dualDistrib_antisymTensor_tprod_perm (u := fun j => w (Sum.inr j)),
    Equiv.Perm.sign_permCongr]
  have h0 : (fun k : Fin 0 => w (τ (Sum.inl k))) = fun k => w (Sum.inl k) :=
    funext fun k => k.elim0
  rw [h0]
  ring

/-- **`a = 0`, `b = N`: the `sl(W)`-invariants of `(W^∨)^{⊗N}` are the line through `ε`**
(slots `Fin 0 ⊕ Fin N`: no `W`-slots, then the `N` dual slots). For `N = 2` this is the line
through `e₁^∨ ⊗ e₂^∨ - e₂^∨ ⊗ e₁^∨`. -/
theorem maxTriv_slEnd_eq_span_detMixed :
    (LieModule.maxTrivSubmodule K (slEnd K W)
        (MixedTensor K W (Fin 0) (Fin 0 ⊕ Fin (finrank K W))) :
      Submodule K (MixedTensor K W (Fin 0) (Fin 0 ⊕ Fin (finrank K W)))) = K ∙ detMixed K W := by
  rw [maxTriv_slEnd_eq_span (detTensor K W) (detTensorDual K W)
    (fun X hX => by rw [tensorDer_detTensor, mem_slEnd.mp hX, zero_smul])
    (fun X hX => by rw [tensorDer_detTensorDual, mem_slEnd.mp hX, zero_smul])
    (by
      rw [dualDistrib_detTensor_detTensorDual]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨τ, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, lTensor_permRep_detMixed]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ⟨1, ?_⟩
    simp [map_one, Module.End.one_eq_id, LinearMap.lTensor_id]

/-- `ε` is `sl(W)`-invariant. -/
example : detMixed K W ∈ (LieModule.maxTrivSubmodule K (slEnd K W)
    (MixedTensor K W (Fin 0) (Fin 0 ⊕ Fin (finrank K W))) : Submodule K _) := by
  rw [maxTriv_slEnd_eq_span_detMixed]
  exact Submodule.mem_span_singleton_self _

/-- **Falsification: no symmetric invariant.** For `N ≥ 2`, an `sl(W)`-invariant of
`(W^∨)^{⊗N}` that is fixed by swapping two dual slots is `0` (for `N = 2`: `W^∨ ⊗ W^∨` has no
nonzero symmetric invariant). -/
theorem eq_zero_of_swap_invariant {x : MixedTensor K W (Fin 0) (Fin 0 ⊕ Fin (finrank K W))}
    (hx : x ∈ LieModule.maxTrivSubmodule K (slEnd K W)
      (MixedTensor K W (Fin 0) (Fin 0 ⊕ Fin (finrank K W)))) {i j : Fin (finrank K W)} (hij : i ≠ j)
    (hs : (permRep K (Module.Dual K W) _ (Equiv.swap (Sum.inr i) (Sum.inr j))).lTensor _ x = x) :
    x = 0 := by
  have hx' : x ∈ (LieModule.maxTrivSubmodule K (slEnd K W)
      (MixedTensor K W (Fin 0) (Fin 0 ⊕ Fin (finrank K W))) : Submodule K _) := hx
  rw [maxTriv_slEnd_eq_span_detMixed, Submodule.mem_span_singleton] at hx'
  obtain ⟨c, rfl⟩ := hx'
  rw [map_smul, lTensor_permRep_detMixed, Equiv.Perm.sign_swap (by simpa using hij)] at hs
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul, smul_neg]
    at hs
  have : (2 : K) • c • detMixed K W = 0 := by rw [two_smul]; nth_rw 1 [← hs]; exact neg_add_cancel _
  rw [smul_eq_zero] at this
  rcases this with h | h
  · exact absurd h two_ne_zero
  · exact h

/-- For `N = 2`: `W^∨ ⊗ W^∨` has no nonzero symmetric `sl(W)`-invariant. -/
example (h : finrank K W = 2) {x : MixedTensor K W (Fin 0) (Fin 0 ⊕ Fin (finrank K W))}
    (hx : x ∈ LieModule.maxTrivSubmodule K (slEnd K W)
      (MixedTensor K W (Fin 0) (Fin 0 ⊕ Fin (finrank K W))))
    (hs : (permRep K (Module.Dual K W) _
      (Equiv.swap (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨1, by omega⟩))).lTensor _ x = x) :
    x = 0 :=
  eq_zero_of_swap_invariant hx (by simp) hs

end TopDegree

end HodgeLean.Foundations.SchurWeyl
