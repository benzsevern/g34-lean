module

public import HodgeLean.Foundations.Library.Abelian.OrderedProductMilne

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem orderedProduct_positive_retractions_of_head_tail_aux
    {r : ℕ} {J : AbelianQuotient.Variety}
    {A : Fin (r + 1) → AbelianQuotient.Variety}
    (inc : ∀ j, AbelianQuotient.Hom (A j) J)
    (proj : ∀ j, AbelianQuotient.Hom J (A j))
    (degree : Fin (r + 1) → ℕ)
    (hposHead : 0 < degree 0) (hposTail : ∀ j : Fin r, 0 < degree j.succ)
    (hretHead : (inc 0).hom ≫ (proj 0).hom = 𝟙 (A 0).X ^ degree 0)
    (hretTail : ∀ j : Fin r,
      (inc j.succ).hom ≫ (proj j.succ).hom = 𝟙 (A j.succ).X ^ degree j.succ) :
    ∀ j, 0 < degree j ∧ (inc j).hom ≫ (proj j).hom = 𝟙 (A j).X ^ degree j := by
  refine Fin.cases ?_ ?_
  · exact ⟨hposHead, hretHead⟩
  · exact fun j => ⟨hposTail j, hretTail j⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem orderedProduct_projection_equivariance_of_head_tail_aux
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
        Fin.cons (α := fun k => Module.End ℂ (ℂ ⊗[ℚ] HQ (A k).X 1)) head tail j := by
  refine Fin.cases ?_ ?_
  · simpa only [Fin.cons_zero] using hhead
  · intro j
    simpa only [Fin.cons_succ] using htail j

#print axioms orderedProduct_positive_retractions_of_head_tail_aux
#print axioms orderedProduct_projection_equivariance_of_head_tail_aux

end HodgeLean.Foundations
