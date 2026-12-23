module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46HeadStable
public import HodgeLean.Papers.G34.Assembly.Prop46MilneTailStability

/-! # Balanced weights of Milne's group on the coupled product (h46 unit HF-4.0)

`Prop46.BalancedWeights s` is the weight hypothesis of `MarkedCoupledTail.coupledClass_fixed`,
written at the actual cover: the Milne package `markedMilneData s`, the per-factor action
`Prop46.MilneAction.act` of HF-3 (read on the head through `Prop46.HeadStable.headAct` and on the
tails through `Prop46.MilneTailStability.tailAct`), the head line `W.Vs` of the fibre and the
canonical signed frame. For every `u` in Milne's group there are units `α`, `β j` with
`α = ∏ j, β j`, such that `u` scales the head top wedges by `α` and the `j`-th complementary wedge
by `(β j)⁻¹`.

Scope: a definition only. Nothing here says that the weights exist; that is HF-4.11, from the
head weight (HF-4.7c), the tail weights (HF-4.8) and the balance (HF-4.10). -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34

local notation "P₀" => markedPrintedGeometricPrymFamily.toPrymFamily

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Balanced weights of Milne's group on the head line and the tail complements: for every `u` in
Milne's group of the actual marked Jacobian there are units `α` and `β j` with `α = ∏ j, β j`, the
transported head action scales every top wedge of `W.Vs` by `α`, and the transported action on the
`j`-th tail scales the wedge of the canonical signed frame by `(β j)⁻¹`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 1 (`U` acts on the top classes
by `e_σ` and by `det(u | V_{j,t_j})⁻¹`, and `e_σ = ∏ det(u | V_{j,t_j})`), TeX line 298 of
weil-qsqrt3-v1.5.tex (checked against source). -/
@[expose] public def BalancedWeights (s : PrintedCoverIndex) : Prop :=
  letI := (torusCohomology_cupProductOf ((P₀).fiber s).X).finite
  let W := ((P₀).fiber s).W.Vs
  ∀ u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol,
    ∃ (α : ℂˣ) (β : Fin markedOrderedComplementCount → ℂˣ),
      α = ∏ j, β j ∧
      (∀ a : Fin 8 → W,
        ExteriorAlgebra.map (HeadStable.headAct s u)
            (ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ 8 a)) =
          (α : ℂ) • ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ 8 a)) ∧
      (∀ j : Fin markedOrderedComplementCount,
        ExteriorAlgebra.map (MilneTailStability.tailAct s u j)
            (MarkedCoupledTail.complementWedge (canonicalSignedFrame.vectors s j)) =
          ((β j : ℂ)⁻¹) • MarkedCoupledTail.complementWedge (canonicalSignedFrame.vectors s j))

/-- With no tails the balance condition reads `α = 1`: the empty product of units is `1`. -/
example (α : ℂˣ) (β : Fin 0 → ℂˣ) (h : α = ∏ j, β j) : α = 1 := by
  rw [h, Finset.univ_eq_empty, Finset.prod_empty]

end Prop46

#print axioms Prop46.BalancedWeights

end HodgeLean.Foundations.Program.G34Native
