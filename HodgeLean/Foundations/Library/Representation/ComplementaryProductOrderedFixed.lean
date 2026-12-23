module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Representation.ComplementaryProductOrderedFixedProofs
import HodgeLean.Foundations.Symplectic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Implication from complementary determinant weights to fixedness in the
dependent ordered product.
-/

noncomputable section

namespace HodgeLean.Foundations

open Program

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The ordered head–tail exterior product is fixed in the dependent product
when the signed tail determinants contribute the reciprocal head weight.
Source: G34 v1.5, Proposition 4.6, step 2; `complementaryProduct_invariant`
and Mathlib's `Fin.consLinearEquiv`. -/
public theorem finCons_complementaryProduct_fixed
    {r : ℕ} (V : Fin (r + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (head : Module.End ℂ (V 0)) (tail : ∀ j : Fin r, Module.End ℂ (V j.succ))
    (x : ExteriorAlgebra ℂ (V 0)) (Z : ∀ j : Fin r, ExteriorAlgebra ℂ (V j.succ))
    (a : ℂˣ) (b : Fin r → ℂˣ) (hbalance : a = ∏ j, b j)
    (hx : ExteriorAlgebra.map head x = (a : ℂ) • x)
    (hZ : ∀ j, ExteriorAlgebra.map (tail j) (Z j) = ((b j : ℂ)⁻¹) • Z j) :
    let t := ExteriorAlgebra.map (Fin.consLinearEquiv ℂ V).toLinearMap (g32c_gammaAbs x Z)
    ExteriorAlgebra.map (LinearMap.pi fun j =>
      Fin.cons (α := fun i => Module.End ℂ (V i)) head tail j ∘ₗ LinearMap.proj j) t = t :=
  finCons_complementaryProduct_fixed_aux V head tail x Z a b hbalance hx hZ

example := @finCons_complementaryProduct_fixed

section Evaluation

private abbrev evalHead : ExteriorAlgebra ℂ ℂ := ExteriorAlgebra.ι ℂ 1
private abbrev evalTail (_ : Fin 1) : ExteriorAlgebra ℂ ℂ := ExteriorAlgebra.ι ℂ 1

private abbrev evalProduct : ExteriorAlgebra ℂ (Fin 2 → ℂ) :=
  ExteriorAlgebra.map (Fin.consLinearEquiv ℂ (fun _ : Fin 2 => ℂ)).toLinearMap
    (g32c_gammaAbs evalHead evalTail)

private abbrev evalAction (s : ℂ) : Module.End ℂ (Fin 2 → ℂ) :=
  LinearMap.pi fun j =>
    Fin.cons (α := fun _ : Fin 2 => Module.End ℂ ℂ) ((-2 : ℂ) • LinearMap.id)
      (fun _ => s • LinearMap.id) j ∘ₗ LinearMap.proj j

private noncomputable def evalVolume : ExteriorAlgebra ℂ (Fin 2 → ℂ) :=
  (exteriorPower.ιMulti ℂ 2 (Pi.basisFun ℂ (Fin 2)) : ⋀[ℂ]^2 (Fin 2 → ℂ))

private theorem evalVolume_ne_zero : evalVolume ≠ 0 := by
  intro he
  exact Symplectic.ιMulti_basis_ne_zero (Pi.basisFun ℂ (Fin 2))
    (Subtype.ext he)

private theorem evalVolume_eq :
    evalVolume = ExteriorAlgebra.ι ℂ (![1, 0] : Fin 2 → ℂ) *
      ExteriorAlgebra.ι ℂ (![0, 1] : Fin 2 → ℂ) := by
  have hb : (⇑(Pi.basisFun ℂ (Fin 2))) =
      (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℂ) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [Pi.basisFun_apply]
  rw [evalVolume, hb, Symplectic.coe_ιMulti_two]

private theorem evalProduct_eq :
    evalProduct = ExteriorAlgebra.ι ℂ (![1, 0] : Fin 2 → ℂ) *
      ExteriorAlgebra.ι ℂ (![0, 1] : Fin 2 → ℂ) := by
  classical
  simp only [evalProduct, g32c_gammaAbs, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one, map_mul, ExteriorAlgebra.map_apply_ι,
    LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
  congr 2 <;> ext j <;> fin_cases j <;>
    simp [Fin.consLinearEquiv, Fin.consEquiv, LinearMap.single_apply]

private theorem evalProduct_action (s : ℂ) :
    ExteriorAlgebra.map (evalAction s) evalProduct = ((-2 : ℂ) * s) • evalVolume := by
  rw [evalProduct_eq, evalVolume_eq, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
  have hleft : evalAction s ![1, 0] = (-2 : ℂ) • (![1, 0] : Fin 2 → ℂ) := by
    ext j
    fin_cases j <;> simp [evalAction, LinearMap.pi_apply, LinearMap.comp_apply]
  have hright : evalAction s ![0, 1] = s • (![0, 1] : Fin 2 → ℂ) := by
    ext j
    fin_cases j <;> simp [evalAction, LinearMap.pi_apply, LinearMap.comp_apply]
  rw [hleft, hright, map_smul, map_smul, smul_mul_smul_comm]

-- Independent coordinate calculations with a nonzero wedge, using weights
-- -2 and -1/2. Keeping the tail weight uninverted would give 4 times the wedge.
example :
    ExteriorAlgebra.map (evalAction (-1 / 2)) evalProduct = evalVolume ∧
    evalProduct = evalVolume ∧ evalVolume ≠ 0 ∧
    ExteriorAlgebra.map (evalAction (1 / 2)) evalProduct = -evalVolume ∧
    ExteriorAlgebra.map (evalAction (-2)) evalProduct = (4 : ℂ) • evalVolume := by
  refine ⟨?_, evalProduct_eq.trans evalVolume_eq.symm, evalVolume_ne_zero, ?_, ?_⟩
  · rw [evalProduct_action]
    norm_num
  · rw [evalProduct_action]
    norm_num
  · rw [evalProduct_action]
    norm_num

end Evaluation

end HodgeLean.Foundations
