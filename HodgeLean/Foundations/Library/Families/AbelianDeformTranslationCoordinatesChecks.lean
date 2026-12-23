module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Independent checks for translation coordinates of marked abelian lifts -/

@[expose] public section

open scoped TensorProduct
open Polynomial

namespace HodgeLean.Foundations.Library.Families.AbelianDeformTranslationCoordinatesChecks

universe u

/-- On the additive group over `ℚ`, translation by one commutes with `d/dX` on
`X ^ 2`. It does not commute with the derivation `X · d/dX` on `X`: at zero the
two sides evaluate to one and zero. So `X · d/dX` is not translation invariant,
and a trivialization by invariant derivations cannot use it.
Source: Edixhoven–van der Geer–Moonen, *Abelian Varieties* (2011 draft),
Ch. III, Prop. 3.15 (invariant differentials, checked against source). -/
theorem translation_commutes_with_invariant_derivative :
    derivative ((X ^ 2 : ℚ[X]).comp (X + C 1)) = (derivative (X ^ 2 : ℚ[X])).comp (X + C 1) ∧
      ((X * derivative X : ℚ[X]).comp (X + C 1)).eval 0 = 1 ∧
      (X * derivative (X.comp (X + C 1)) : ℚ[X]).eval 0 = 0 ∧
      (X * derivative X : ℚ[X]).comp (X + C 1) ≠ X * derivative (X.comp (X + C 1)) := by
  have h₁ : ((X * derivative X : ℚ[X]).comp (X + C 1)).eval 0 = 1 := by simp
  have h₀ : (X * derivative (X.comp (X + C 1)) : ℚ[X]).eval 0 = 0 := by simp
  refine ⟨by rw [derivative_comp, derivative_X_add_C, one_mul], h₁, h₀, fun h ↦ ?_⟩
  have hv := congrArg (eval 0) h
  rw [h₁, h₀] at hv
  exact one_ne_zero hv

/-- With `U = diag(1, 3)` on the cohomology factor and `D = 1` on a rank-one Lie
factor, the class `(e₁ ⊗ 1) ⊗ 1` satisfies the generator equation. After the
coordinate swap `e₁ ↔ e₂` it does not: the two sides have second coordinates
three and one. A linear change of coordinates moves the solutions of the
generator equation, so the coordinate equivalence has to depend on the class map.
Source: G34 v1.5 §2.1 (checked against source). -/
theorem coordinate_swap_moves_generator_solution :
    let U : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := Matrix.toLin' (Matrix.diagonal ![1, 3])
    let D : ℚ →ₗ[ℚ] ℚ := LinearMap.id
    let σ : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := Matrix.toLin' !![0, 1; 1, 0]
    let z : ((Fin 2 → ℚ) ⊗[ℚ] ℚ) ⊗[ℚ] ℚ :=
      ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ)
    let z' := TensorProduct.map (TensorProduct.map σ LinearMap.id) LinearMap.id z
    let coordinate : ((Fin 2 → ℚ) ⊗[ℚ] ℚ) ⊗[ℚ] ℚ →ₗ[ℚ] Fin 2 → ℚ :=
      (TensorProduct.rid ℚ (Fin 2 → ℚ)).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.rid ℚ (Fin 2 → ℚ)).toLinearMap LinearMap.id
    TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id z =
        TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id z ∧
      coordinate (TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id z') 1 = 3 ∧
      coordinate (TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id z') 1 = 1 ∧
      TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id z' ≠
        TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id z' := by
  intro U D σ z z' coordinate
  have hU : U (Pi.single 0 1) = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [U, Matrix.toLin'_apply]
  have hσ : σ (Pi.single 0 1) = Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp [σ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hU₁ : U (Pi.single 1 1) = Pi.single 1 3 := by
    ext i
    fin_cases i <;> simp [U, Matrix.toLin'_apply]
  have h₃ : coordinate (TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id z') 1
      = 3 := by
    simp [coordinate, z', z, hσ, hU₁]
  have h₁ : coordinate (TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id z') 1
      = 1 := by
    simp [coordinate, z', z, D, hσ]
  refine ⟨?_, h₃, h₁, fun h ↦ ?_⟩
  · simp only [z, D, TensorProduct.map_tmul, hU, LinearMap.id_apply]
  · have hv := congrArg (fun w ↦ coordinate w 1) h
    rw [h₃, h₁] at hv
    norm_num at hv

/-- Coefficient naturality forces a family of class maps into `H ⊗ I` to be
`σ ⊗ 1` for one linear map `σ`. On finite-dimensional coefficient spaces the
functor `I ↦ V ⊗ I` is represented by the dual of `V`, so the family is fixed by
its value on the universal class `∑ bᵢ ⊗ eᵢ`. This is the step behind the
existential coordinate `e` of `markedAbelianLift_generator_wedge_coordinates`:
the naturality hypothesis `hbase` fixes the class map only up to one linear map of `H`.
Source: Mac Lane, *Categories for the Working Mathematician* (2nd ed., 1998),
§III.2, the Yoneda lemma (citation not checked against the text). -/
theorem natural_class_map_eq_map_tensor
    {k : Type u} [Field k] {V H : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup H] [Module k H]
    (ξ : ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I], V ⊗[k] I → H ⊗[k] I)
    (hξ : ∀ (I J : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I] [AddCommGroup J] [Module k J]
      [Module.Finite k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J)
      (x : V ⊗[k] I),
      ξ J (TensorProduct.map LinearMap.id φ x) = TensorProduct.map LinearMap.id φ (ξ I x)) :
    ∃ σ : V →ₗ[k] H, ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I] (x : V ⊗[k] I),
      ξ I x = TensorProduct.map σ LinearMap.id x := by
  classical
  let b := Module.finBasis k V
  let u : V ⊗[k] (Fin (Module.finrank k V) → k) := ∑ i, b i ⊗ₜ Pi.single i 1
  let w := ξ (Fin (Module.finrank k V) → k) u
  let h : Fin (Module.finrank k V) → H :=
    TensorProduct.piScalarRight k k H (Fin (Module.finrank k V)) w
  have hw : w = ∑ i, h i ⊗ₜ (Pi.single i 1 : Fin (Module.finrank k V) → k) := by
    have hs := congrArg (TensorProduct.piScalarRight k k H (Fin (Module.finrank k V))).symm
      (Finset.univ_sum_single h)
    have hsw : (TensorProduct.piScalarRight k k H (Fin (Module.finrank k V))).symm h = w :=
      LinearEquiv.symm_apply_apply _ w
    rw [map_sum, hsw] at hs
    simp only [TensorProduct.piScalarRight_symm_single] at hs
    exact hs.symm
  refine ⟨b.constr k h, fun I _ _ _ _ _ x ↦ ?_⟩
  let c : Fin (Module.finrank k V) → I := fun i ↦
    TensorProduct.lid k I (TensorProduct.map (b.coord i) LinearMap.id x)
  have hx : ∑ i, b i ⊗ₜ c i = x := by
    suffices hy : ∀ y : V ⊗[k] I,
        ∑ i, b i ⊗ₜ TensorProduct.lid k I (TensorProduct.map (b.coord i) LinearMap.id y) = y from
      hy x
    intro y
    induction y with
    | tmul v m =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul,
        Module.Basis.coord_apply, Module.Basis.sum_repr]
    | add y y' hy hy' =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hy, hy']
  let φ : (Fin (Module.finrank k V) → k) →ₗ[k] I := Fintype.linearCombination k c
  have hφu : TensorProduct.map LinearMap.id φ u = x := by
    rw [← hx]
    simp only [u, map_sum, TensorProduct.map_tmul, LinearMap.id_apply, φ,
      Fintype.linearCombination_apply_single, one_smul]
  calc ξ I x = ξ I (TensorProduct.map LinearMap.id φ u) := by rw [hφu]
    _ = TensorProduct.map LinearMap.id φ w := hξ _ I φ u
    _ = ∑ i, h i ⊗ₜ c i := by
      conv_lhs => rw [hw]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, φ,
        Fintype.linearCombination_apply_single, one_smul]
    _ = TensorProduct.map (b.constr k h) LinearMap.id x := by
      conv_rhs => rw [← hx]
      simp only [map_sum, TensorProduct.map_tmul, Module.Basis.constr_basis, LinearMap.id_apply]

#print axioms translation_commutes_with_invariant_derivative
#print axioms coordinate_swap_moves_generator_solution
#print axioms natural_class_map_eq_map_tensor

end HodgeLean.Foundations.Library.Families.AbelianDeformTranslationCoordinatesChecks
