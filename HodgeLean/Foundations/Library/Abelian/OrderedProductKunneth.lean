module

public import HodgeLean.Foundations.Library.Abelian.OrderedProductKunnethProofs

@[expose] public section

/-!
# Torus classes on an ordered product: cup products and nonvanishing

For an ordered product `B = ∏_j A_j` of abelian varieties, C7 (`TorusCohomology`, which holds for
`cupProductOf` by `torusCohomology_cupProductOf`) and the degree-one Künneth isomorphism
`⊕_j H¹(A_j) ≅ H¹(B)` (`cfd_oneMap_product_bijective`) make `orderedProduct_classOf A` a
multiplicative injection of the exterior algebra of `⊕_j (ℂ ⊗ H¹(A_j))` into `ℂ ⊗ H^*(B)`:

* `orderedProduct_classOf_cupC` (body in `OrderedProductKunnethProofs`): on homogeneous elements of degrees `a` and `b`, the cup
  product of the classes is the class of the product, in any target degree `c = a + b`;
* `orderedProduct_classOf_ne_zero` (body in `OrderedProductKunnethProofs`): a nonzero homogeneous element of degree `c` has a
  nonzero class;
* `orderedProduct_classOf_cast`: the degree casts `HQ.castEquiv` act trivially on these classes.

Claimed: the three statements for every finite ordered family of abelian varieties. Implication
from C7 at `cupProductOf` and degree-one Künneth, both.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct

namespace HodgeLean.Foundations.OrderedProductKunneth

/-- **Multiplicativity.** On homogeneous elements, the cup product of torus classes on the ordered
product is the torus class of the product. Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd
ed. (2004), §1.3, Lemma 1.3.1 (citation not checked against the text);
`f1575ExteriorCohomology_wedge`, `orderedProduct_classOf`. -/
theorem orderedProduct_classOf_cupC {r : ℕ} (A : Fin r → AbelianQuotient.Variety)
    {a b c : ℕ} (h : a + b = c) (z w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (hz : z ∈ ⋀[ℂ]^a (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (hw : w ∈ ⋀[ℂ]^b (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) :
    (cupProductOf (orderedProductVariety A).X).cupC h (orderedProduct_classOf A a z)
        (orderedProduct_classOf A b w) =
      orderedProduct_classOf A c (z * w) :=
  orderedProduct_classOf_cupC_aux A h z w hz hw

example {r : ℕ} (A : Fin r → AbelianQuotient.Variety) {a b : ℕ}
    (z w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (hz : z ∈ ⋀[ℂ]^a (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (hw : w ∈ ⋀[ℂ]^b (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) :
    (cupProductOf (orderedProductVariety A).X).cupC rfl (orderedProduct_classOf A a z)
        (orderedProduct_classOf A b w) =
      orderedProduct_classOf A (a + b) (z * w) :=
  orderedProduct_classOf_cupC A rfl z w hz hw

/-- **Nonvanishing.** A nonzero homogeneous element of degree `c` has a nonzero torus class on the
ordered product. Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.3, Lemma
1.3.1 (citation not checked against the text); `cfd_oneMap_product_bijective`,
`TorusCohomology.cupWedgeEquiv`. -/
theorem orderedProduct_classOf_ne_zero {r : ℕ} (A : Fin r → AbelianQuotient.Variety)
    {c : ℕ} (z : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (hz : z ∈ ⋀[ℂ]^c (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) (hz0 : z ≠ 0) :
    orderedProduct_classOf A c z ≠ 0 :=
  orderedProduct_classOf_ne_zero_aux A z hz hz0

example {r : ℕ} (A : Fin r → AbelianQuotient.Variety)
    (z : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (hz : z ∈ ⋀[ℂ]^0 (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) (hz0 : z ≠ 0) :
    orderedProduct_classOf A 0 z ≠ 0 :=
  orderedProduct_classOf_ne_zero A z hz hz0

/-- **Casts.** The degree cast `HQ.castEquiv` along `a = b` takes the degree-`a` torus class of
`z` to its degree-`b` class.
Source: `HQ.castEquiv`, `f1575_castC_self`. -/
theorem orderedProduct_classOf_cast {r : ℕ} (A : Fin r → AbelianQuotient.Variety) {a b : ℕ}
    (h : a = b) (z : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) :
    (HQ.castEquiv (orderedProductVariety A).X h).toLinearMap.baseChange ℂ
        (orderedProduct_classOf A a z) =
      orderedProduct_classOf A b z := by
  subst h
  exact f1575_castC_self _ rfl _

/-- The zero element has the zero class in every degree.
Source: `orderedProduct_classOf` (linear in `z`). -/
theorem orderedProduct_classOf_zero {r : ℕ} (A : Fin r → AbelianQuotient.Variety) (n : ℕ) :
    orderedProduct_classOf A n 0 = 0 := by
  simp only [orderedProduct_classOf, DirectSum.decompose_zero, DirectSum.zero_apply, map_zero]
  exact (congrArg _ (LinearEquiv.map_zero _)).trans (map_zero _)

#print axioms orderedProduct_classOf_cupC
#print axioms orderedProduct_classOf_ne_zero
#print axioms orderedProduct_classOf_cast
#print axioms orderedProduct_classOf_zero

end HodgeLean.Foundations.OrderedProductKunneth
