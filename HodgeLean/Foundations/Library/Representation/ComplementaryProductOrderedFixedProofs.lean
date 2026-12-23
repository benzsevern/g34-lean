module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Representation.ComplementaryProductInvariant

/-! # Proofs for fixedness in the dependent product order -/

noncomputable section

namespace HodgeLean.Foundations

open Program

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem finCons_complementaryProduct_fixed_aux
    {r : ℕ} (V : Fin (r + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (head : Module.End ℂ (V 0)) (tail : ∀ j : Fin r, Module.End ℂ (V j.succ))
    (x : ExteriorAlgebra ℂ (V 0)) (Z : ∀ j : Fin r, ExteriorAlgebra ℂ (V j.succ))
    (a : ℂˣ) (b : Fin r → ℂˣ) (hbalance : a = ∏ j, b j)
    (hx : ExteriorAlgebra.map head x = (a : ℂ) • x)
    (hZ : ∀ j, ExteriorAlgebra.map (tail j) (Z j) = ((b j : ℂ)⁻¹) • Z j) :
    let t := ExteriorAlgebra.map (Fin.consLinearEquiv ℂ V).toLinearMap (g32c_gammaAbs x Z)
    ExteriorAlgebra.map (LinearMap.pi fun j =>
      Fin.cons (α := fun i => Module.End ℂ (V i)) head tail j ∘ₗ LinearMap.proj j) t = t := by
  let transport := (Fin.consLinearEquiv ℂ V).toLinearMap
  let action := LinearMap.pi fun j =>
    Fin.cons (α := fun i => Module.End ℂ (V i)) head tail j ∘ₗ LinearMap.proj j
  let productAction :=
    LinearMap.prodMap head (LinearMap.pi fun j => tail j ∘ₗ LinearMap.proj j)
  have intertwines : action ∘ₗ transport = transport ∘ₗ productAction := by
    refine LinearMap.ext fun w => funext fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · rfl
  change ExteriorAlgebra.map action (ExteriorAlgebra.map transport (g32c_gammaAbs x Z)) =
    ExteriorAlgebra.map transport (g32c_gammaAbs x Z)
  rw [g32c_map_map, intertwines, ← g32c_map_map]
  exact congrArg (ExteriorAlgebra.map transport)
    (complementaryProduct_invariant head tail x Z a b hbalance hx hZ)

#print axioms finCons_complementaryProduct_fixed_aux

end HodgeLean.Foundations
