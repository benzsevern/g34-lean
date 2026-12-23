module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingReindex
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.CocycleProduct

@[expose] public section

/-! # Associating product transition data

Equivalent triple indices retain the product transition multipliers.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Associating three transition products on the equivalent triple index. -/
theorem Cocycle.product_assoc {X : Scheme} (c d e : Cocycle X) :
    ((c.product d).product e).reindex (Equiv.prodAssoc c.I d.I e.I).symm =
      c.product (d.product e) := by
  simp only [Cocycle.reindex, Cocycle.product, Equiv.prodAssoc, Equiv.symm_mk,
    Equiv.coe_fn_mk, mul_assoc]
  congr 1
  · funext i
    exact inf_assoc _ _ _
  · exact proof_irrel_heq _ _
  · apply Function.hfunext rfl
    intro i i' hi
    cases hi
    apply Function.hfunext rfl
    intro j j' hj
    cases hj
    apply Function.hfunext rfl
    intro V V' hV
    cases hV
    apply Function.hfunext (by simp only [inf_assoc])
    intro hi hi' hhi
    apply Function.hfunext (by simp only [inf_assoc])
    intro hj hj' hhj
    rfl
  all_goals exact proof_irrel_heq _ _

end HodgeLean.Foundations.Curves.Picard.LineBundles
