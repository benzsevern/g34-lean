module

public import HodgeLean.Foundations.Library.Abelian.OrderedProductMarking

@[expose] public section

/-! # Künneth gluing of a degree-one marking on a head-tail product

For an ordered family `A : Fin (r + 1) → AbelianQuotient.Variety`, the product
`cfd_product (r + 1) (A ·).X` is the binary product of the head `(A 0).X` with the ordered tail
`cfd_product r (A ·.succ).X`. The head-tail marking pulls the head coordinate back along the first
factor and the ordered tail marking `orderedProduct_one` back along the second. It equals the
ordered marking `orderedProduct_one A`, so the ordered marking equation `orderedProduct_marking`
holds for it with the same coordinate maps. The two factor maps are typed on the ordered product
itself (`orderedProduct_headProj`, `orderedProduct_tailProj`), so that every class lives in
the cohomology of `cfd_product (r + 1) _`.

Claimed: the equality of the two markings and the marking equation for the head-tail form.
Not claimed: anything outside degree one, or about cup products.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeLean.RealDefs HodgeLean.Adapters
open CategoryTheory.CartesianMonoidalCategory MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

namespace HodgeLean.Foundations

open Program

variable (J : AbelianQuotient.Variety) {r : ℕ} (A : Fin (r + 1) → AbelianQuotient.Variety)

/-- The first factor of the head-tail product, typed on the ordered product.
Source: Mathlib `CartesianMonoidalCategory.fst`; `cfd_product`. -/
def orderedProduct_headProj :
    cfd_product (r + 1) (fun j => (A j).X) ⟶ (A 0).X :=
  fst (A 0).X (cfd_product r (fun j => (A j.succ).X))

example : orderedProduct_headProj A = cfd_proj (r + 1) (fun j => (A j).X) 0 := rfl

/-- The second factor of the head-tail product (the ordered tail), typed on the ordered product.
Source: Mathlib `CartesianMonoidalCategory.snd`; `cfd_product`. -/
def orderedProduct_tailProj :
    cfd_product (r + 1) (fun j => (A j).X) ⟶ cfd_product r (fun j => (A j.succ).X) :=
  snd (A 0).X (cfd_product r (fun j => (A j.succ).X))

example (j : Fin r) : orderedProduct_tailProj A ≫ cfd_proj r (fun j => (A j.succ).X) j =
    cfd_proj (r + 1) (fun j => (A j).X) j.succ := rfl

/-- The head-tail marking of a binary product `P ⊗ B` with `B` an ordered product: the head
coordinate pulled back along the first factor plus the ordered tail marking pulled back along the
second. Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.3 (citation not
checked against the text); `orderedProduct_one`. -/
def orderedProduct_headTailOne : (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1) →ₗ[ℂ]
    ℂ ⊗[ℚ] HQ (cfd_product (r + 1) (fun j => (A j).X)) 1 :=
  (homPullback (orderedProduct_headProj A) 1).baseChange ℂ ∘ₗ
      LinearMap.proj (R := ℂ) (φ := fun k => ℂ ⊗[ℚ] HQ (A k).X 1) 0 +
    (homPullback (orderedProduct_tailProj A) 1).baseChange ℂ ∘ₗ
      orderedProduct_one (fun j => A j.succ) ∘ₗ
        LinearMap.pi (fun j => LinearMap.proj (R := ℂ)
          (φ := fun k => ℂ ⊗[ℚ] HQ (A k).X 1) j.succ)

set_option maxRecDepth 4000 in
example (v : ∀ j, ℂ ⊗[ℚ] HQ (A j).X 1) :
    orderedProduct_headTailOne A v =
      (homPullback (orderedProduct_headProj A) 1).baseChange ℂ (v 0) +
        (homPullback (orderedProduct_tailProj A) 1).baseChange ℂ
          (orderedProduct_one (fun j => A j.succ) (fun j => v j.succ)) := rfl

set_option maxRecDepth 4000 in
/-- Künneth gluing in degree one: the head-tail marking is the ordered marking of the whole family.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.3 (citation not checked
against the text); `cfd_proj`, `spec_homPullback_comp`. -/
theorem orderedProduct_headTailOne_eq :
    orderedProduct_headTailOne A = orderedProduct_one A := by
  have key : ∀ (j : Fin r) (x : ℂ ⊗[ℚ] HQ (A j.succ).X 1),
      (homPullback (orderedProduct_tailProj A) 1).baseChange ℂ
          ((homPullback (cfd_proj r (fun j => (A j.succ).X) j) 1).baseChange ℂ x) =
        (homPullback (cfd_proj (r + 1) (fun j => (A j).X) j.succ) 1).baseChange ℂ x := by
    intro j x
    have e : orderedProduct_tailProj A ≫ cfd_proj r (fun j => (A j.succ).X) j =
        cfd_proj (r + 1) (fun j => (A j).X) j.succ := rfl
    rw [← e, spec_homPullback_comp, LinearMap.baseChange_comp, LinearMap.comp_apply]
  apply LinearMap.ext
  intro v
  simp only [orderedProduct_headTailOne, orderedProduct_one, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply, LinearMap.pi_apply,
    map_sum, key, Fin.sum_univ_succ]
  rfl

set_option maxRecDepth 4000 in
/-- The ordered marking equation for the head-tail marking, with the coordinate maps of the whole
family: the head map at coordinate `0` and the tail maps at the others. The map
`g32c_lower J.X (r + 1) _ q` is `q 0 ⊗ₘ g32c_lower J.X r _ (q ·.succ)`. Source: Birkenhake–Lange,
Complex Abelian Varieties, 2nd ed. (2004), §1.3 (citation not checked against the text);
`orderedProduct_marking`, `orderedProduct_headTailOne_eq`. -/
theorem orderedProduct_headTail_marking (q : ∀ j, J.X ⟶ (A j).X) :
    (homPullback (g32c_lower J.X (r + 1) (fun j => (A j).X) q) 1).baseChange ℂ ∘ₗ
        orderedProduct_headTailOne A =
      g32p_powerOne J.X (r + 1) ∘ₗ orderedProduct_lower J A q := by
  rw [orderedProduct_headTailOne_eq]
  exact orderedProduct_marking J A q

#print axioms orderedProduct_headProj
#print axioms orderedProduct_tailProj
#print axioms orderedProduct_headTailOne
#print axioms orderedProduct_headTailOne_eq
#print axioms orderedProduct_headTail_marking

end HodgeLean.Foundations
