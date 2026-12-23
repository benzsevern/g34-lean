module

public import HodgeLean.Foundations.Library.Abelian.OrderedProductHeadTailProofs

/-!
# Head and tail of an ordered Milne product

The implication starts from retractions and degree-one equivariance on the head and tail of one
ordered family. The construction of these inputs and the comparison with a specific cup realization
are not proved in this file. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The first retraction and the ordered tail supply the positive retractions
for every coordinate of the same product.
Source: G34 v1.5, Proposition 4.6, step 2; `orderedProduct_milne_algebraic`. -/
public theorem orderedProduct_positive_retractions_of_head_tail
    {r : ℕ} {J : AbelianQuotient.Variety}
    {A : Fin (r + 1) → AbelianQuotient.Variety}
    (inc : ∀ j, AbelianQuotient.Hom (A j) J)
    (proj : ∀ j, AbelianQuotient.Hom J (A j))
    (degree : Fin (r + 1) → ℕ)
    (hposHead : 0 < degree 0) (hposTail : ∀ j : Fin r, 0 < degree j.succ)
    (hretHead : (inc 0).hom ≫ (proj 0).hom = 𝟙 (A 0).X ^ degree 0)
    (hretTail : ∀ j : Fin r,
      (inc j.succ).hom ≫ (proj j.succ).hom = 𝟙 (A j.succ).X ^ degree j.succ) :
    ∀ j, 0 < degree j ∧ (inc j).hom ≫ (proj j).hom = 𝟙 (A j).X ^ degree j :=
  orderedProduct_positive_retractions_of_head_tail_aux inc proj degree hposHead hposTail hretHead hretTail

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example
    {r : ℕ} {J : AbelianQuotient.Variety}
    {A : Fin (r + 1) → AbelianQuotient.Variety}
    (inc : ∀ j, AbelianQuotient.Hom (A j) J)
    (proj : ∀ j, AbelianQuotient.Hom J (A j))
    (degree : Fin (r + 1) → ℕ)
    (hposHead : 0 < degree 0) (hposTail : ∀ j : Fin r, 0 < degree j.succ)
    (hretHead : (inc 0).hom ≫ (proj 0).hom = 𝟙 (A 0).X ^ degree 0)
    (hretTail : ∀ j : Fin r,
      (inc j.succ).hom ≫ (proj j.succ).hom = 𝟙 (A j.succ).X ^ degree j.succ) :
    ∀ j, 0 < degree j ∧ (inc j).hom ≫ (proj j).hom = 𝟙 (A j).X ^ degree j :=
  orderedProduct_positive_retractions_of_head_tail inc proj degree hposHead hposTail hretHead hretTail

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Intertwining on the first projection and each tail projection gives
intertwining for the dependent action in the original occurrence order.
Source: G34 v1.5, Proposition 4.6, step 2; `orderedProduct_equivariant`. -/
public theorem orderedProduct_projection_equivariance_of_head_tail
    {r : ℕ} {J : AbelianQuotient.Variety}
    {A : Fin (r + 1) → AbelianQuotient.Variety}
    (proj : ∀ j, AbelianQuotient.Hom J (A j))
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1))
    (head : Module.End ℂ (ℂ ⊗[ℚ] HQ (A 0).X 1))
    (tail : ∀ j : Fin r, Module.End ℂ (ℂ ⊗[ℚ] HQ (A j.succ).X 1))
    (hhead : u ∘ₗ (homPullback (proj 0).hom 1).baseChange ℂ =
      (homPullback (proj 0).hom 1).baseChange ℂ ∘ₗ head)
    (htail : ∀ j : Fin r, u ∘ₗ (homPullback (proj j.succ).hom 1).baseChange ℂ =
      (homPullback (proj j.succ).hom 1).baseChange ℂ ∘ₗ tail j) :
    ∀ j, u ∘ₗ (homPullback (proj j).hom 1).baseChange ℂ =
      (homPullback (proj j).hom 1).baseChange ℂ ∘ₗ
        Fin.cons (α := fun k => Module.End ℂ (ℂ ⊗[ℚ] HQ (A k).X 1)) head tail j :=
  orderedProduct_projection_equivariance_of_head_tail_aux proj u head tail hhead htail

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example
    {r : ℕ} {J : AbelianQuotient.Variety}
    {A : Fin (r + 1) → AbelianQuotient.Variety}
    (proj : ∀ j, AbelianQuotient.Hom J (A j))
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1))
    (head : Module.End ℂ (ℂ ⊗[ℚ] HQ (A 0).X 1))
    (tail : ∀ j : Fin r, Module.End ℂ (ℂ ⊗[ℚ] HQ (A j.succ).X 1))
    (hhead : u ∘ₗ (homPullback (proj 0).hom 1).baseChange ℂ =
      (homPullback (proj 0).hom 1).baseChange ℂ ∘ₗ head)
    (htail : ∀ j : Fin r, u ∘ₗ (homPullback (proj j.succ).hom 1).baseChange ℂ =
      (homPullback (proj j.succ).hom 1).baseChange ℂ ∘ₗ tail j) :
    ∀ j, u ∘ₗ (homPullback (proj j).hom 1).baseChange ℂ =
      (homPullback (proj j).hom 1).baseChange ℂ ∘ₗ
        Fin.cons (α := fun k => Module.End ℂ (ℂ ⊗[ℚ] HQ (A k).X 1)) head tail j :=
  orderedProduct_projection_equivariance_of_head_tail proj u head tail hhead htail

end HodgeLean.Foundations
