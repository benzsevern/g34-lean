module

public import HodgeLean.Foundations.Library.Abelian.OrderedProductMilne

@[expose] public section

/-!
# Torus classes of exterior elements on an ordered product (definitions)

`orderedProduct_classOf A n z`: for an ordered product `B = ∏_j A_j` of abelian varieties and an
element `z` of the exterior algebra of `⊕_j (ℂ ⊗ H¹(A_j))`, the degree-`n` class on `B` obtained
by taking the degree-`n` part of `z`, pushing it to `⋀^n (ℂ ⊗ H¹(B))` along the marking
`orderedProduct_one A` (sum of the projection pullbacks) and applying the complexified cup-wedge
map. It is `orderedProduct_class` in an arbitrary degree (`orderedProduct_class A p` is the
degree `2p` case, by `rfl`).

Definitions only.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct

namespace HodgeLean.Foundations

/-- The degree-`n` torus class on the ordered product of an element of the exterior algebra of the
direct sum of the degree-one classes of the factors. Source: Birkenhake–Lange, Complex Abelian
Varieties, 2nd ed. (2004), §1.3, Lemma 1.3.1 (citation not checked against the text);
`orderedProduct_class` (the even-degree case). -/
def orderedProduct_classOf {r : ℕ} (A : Fin r → AbelianQuotient.Variety) (n : ℕ)
    (z : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) :
    ℂ ⊗[ℚ] HQ (orderedProductVariety A).X n :=
  letI := (torusCohomology_cupProductOf (orderedProductVariety A).X).finite
  ((cupProductOf (orderedProductVariety A).X).cupWedgeMap n).baseChange ℂ
    ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm
      (exteriorPower.map n (orderedProduct_one A)
        (DirectSum.decompose (fun n : ℕ => ⋀[ℂ]^n _) z n)))

/-- `orderedProduct_class` is the even-degree case. -/
example {r : ℕ} (A : Fin r → AbelianQuotient.Variety) (p : ℕ)
    (z : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) :
    orderedProduct_class A p z = orderedProduct_classOf A (2 * p) z := rfl

#print axioms orderedProduct_classOf

end HodgeLean.Foundations
