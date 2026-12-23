module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCoupledModel
public import HodgeLean.Foundations.Library.Representation.ComplementaryProductOrderedFixed

/-!
# Balanced weights fix the exterior model of the coupled class (h46 unit HF-5, part 1)

The tensor-level step of `MarkedCoupledTail.coupledClass_fixed_aux`, stated on its own: when the
per-factor endomorphisms scale every top wedge of the head subspace `W` by `α`, the `j`-th tail
frame wedge by `(β j)⁻¹`, and `α = ∏ j, β j`, then their product fixes the exterior model
`coupledModel P Q W n d frame t = t ⊠ ⊠_j Z_j` for every `t ∈ ⋀ⁿ W` (not only on decomposable
`t`). The proof of `coupledClass_fixed_aux` uses this on decomposable `t` and then concludes at
class level; unit HF-5 needs the tensor itself, to feed `g32c_exterior_invariant_degree`.

General in the model: any head, tails, head subspace, frames and endomorphisms.
Claimed: the fixedness of the model. Not claimed: that the weights exist (HF-4.11).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped TensorProduct CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.MarkedCoupledTail

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Balanced weights fix the exterior model of the coupled class: if the head endomorphism scales
every top wedge of `W` by `α`, the `j`-th tail endomorphism scales the wedge of the `j`-th frame by
`(β j)⁻¹`, and `α = ∏ j, β j`, then the product endomorphism fixes `coupledModel … t` for every
`t ∈ ⋀ⁿ W`.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5
(weil-qsqrt3-v1.5), §4.2, Proposition 4.6 (`prop:supply`, TeX l.283-285), proof Steps 1-2
(TeX l.298-304: `U` acts on the top classes by `e_σ` and `det(u | V_{j,t_j})⁻¹`, so `Γ` is
`U`-invariant) (checked against source); `finCons_complementaryProduct_fixed`. -/
public theorem coupledModel_fixed {r : ℕ} (P : AbelianQuotient.Variety)
    (Q : Fin r → AbelianQuotient.Variety) (W : Submodule ℂ (ℂ ⊗[ℚ] HQ P.X 1)) (n : ℕ)
    (d : Fin r → ℕ) (frame : ∀ j, Fin (d j) → ℂ ⊗[ℚ] HQ (Q j).X 1)
    (actions : ∀ j : Fin (r + 1), Module.End ℂ
      (ℂ ⊗[ℚ] HQ ((Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety) j).X 1))
    (α : ℂˣ) (β : Fin r → ℂˣ) (hbalance : α = ∏ j, β j)
    (hhead : ∀ a : Fin n → W,
      ExteriorAlgebra.map (actions 0) (ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ n a)) =
        (α : ℂ) • ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ n a))
    (htail : ∀ j : Fin r,
      ExteriorAlgebra.map (R := ℂ)
          (M := ℂ ⊗[ℚ] HQ ((Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety) j.succ).X 1)
          (N := ℂ ⊗[ℚ] HQ ((Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety) j.succ).X 1)
          (actions j.succ) (complementWedge (frame j)) =
        ((β j : ℂ)⁻¹) • complementWedge (frame j))
    (t : ⋀[ℂ]^n W) :
    ExteriorAlgebra.map (LinearMap.pi fun j => actions j ∘ₗ LinearMap.proj j)
        (coupledModel P Q W n d frame t) =
      coupledModel P Q W n d frame t := by
  let V := fun j : Fin (r + 1) =>
    ℂ ⊗[ℚ] HQ ((Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety) j).X 1
  let Z : ∀ j : Fin r, ExteriorAlgebra ℂ (V j.succ) := fun j => complementWedge (frame j)
  have hact : LinearMap.pi (fun j =>
      Fin.cons (α := fun j => Module.End ℂ (V j)) (actions 0)
        (fun j => actions j.succ) j ∘ₗ LinearMap.proj j) =
      LinearMap.pi fun j => actions j ∘ₗ LinearMap.proj j := by
    apply LinearMap.ext
    intro x
    funext j
    change Fin.cons (α := fun i => Module.End ℂ (V i)) (actions 0)
      (fun i => actions i.succ) j (x j) = actions j (x j)
    cases j using Fin.cases with
    | zero => rfl
    | succ j => rfl
  have ht : t ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ n (M := W))) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have hfixed := finCons_complementaryProduct_fixed V (actions 0)
      (fun j => actions j.succ) (ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ n a)) Z
      α β hbalance (hhead a) htail
    rw [hact] at hfixed
    rw [coupledModel_ιMulti]
    exact hfixed
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

#print axioms coupledModel_fixed

end HodgeLean.Foundations.Program.G34Native.MarkedCoupledTail
