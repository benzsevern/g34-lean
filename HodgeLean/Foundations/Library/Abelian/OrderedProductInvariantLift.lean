module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Abelian.OrderedProductInvariantLiftProofs

/-!
# Invariant lifts on ordered abelian products

The implication starts from fixedness of a cohomology class under the action
transported through homogeneous cup realization. It gives a fixed lift in the
full exterior algebra. Fixedness of the marked cross classes is a separate
geometric input.
-/

noncomputable section

open HodgeLean.RealDefs
open scoped TensorProduct

namespace HodgeLean.Foundations

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Finite-product Künneth identifies the homogeneous exterior power with the
corresponding cohomology through the existing cup realization.
Source: Birkenhake–Lange, Complex Abelian Varieties, second edition, §1.3;
`cfd_oneMap_product_bijective` and `TorusCohomology.cupWedgeEquiv`. -/
public theorem orderedProduct_homogeneous_class_bijective
    {r : ℕ} (A : Fin r → AbelianQuotient.Variety) (c : ℕ) :
    Function.Bijective (fun w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1) =>
      orderedProduct_class A c (w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))) :=
  orderedProduct_homogeneous_class_bijective_aux A c

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example
    {r : ℕ} (A : Fin r → AbelianQuotient.Variety) (c : ℕ) :
    Function.Bijective (fun w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1) =>
      orderedProduct_class A c (w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))) :=
  orderedProduct_homogeneous_class_bijective A c

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- A class fixed under the action transported through homogeneous cup realization
has a simultaneously fixed exterior lift with that same realization.
Source: G34 v1.5, Proposition 4.6, step 2; `cq_exteriorPower_map_coe`. -/
public theorem orderedProduct_fixed_lift_of_class_fixed
    {r : ℕ} (A : Fin r → AbelianQuotient.Variety) (c : ℕ)
    {U : Type*} (S : Set U) (act : U → Module.End ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (ξ : ℂ ⊗[ℚ] HQ (orderedProductVariety A).X (2 * c))
    (hclass : Function.Bijective (fun w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1) =>
      orderedProduct_class A c (w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))))
    (hfixed : ∀ u ∈ S, ∀ w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1),
      orderedProduct_class A c (w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) = ξ →
      orderedProduct_class A c
        (exteriorPower.map (2 * c) (act u) w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) = ξ) :
    ∃ t : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1),
      (∀ u ∈ S, ExteriorAlgebra.map (act u) t = t) ∧ orderedProduct_class A c t = ξ :=
  orderedProduct_fixed_lift_of_class_fixed_aux A c S act ξ hclass hfixed

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example
    {r : ℕ} (A : Fin r → AbelianQuotient.Variety) (c : ℕ)
    {U : Type*} (S : Set U) (act : U → Module.End ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (ξ : ℂ ⊗[ℚ] HQ (orderedProductVariety A).X (2 * c))
    (hclass : Function.Bijective (fun w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1) =>
      orderedProduct_class A c (w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))))
    (hfixed : ∀ u ∈ S, ∀ w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1),
      orderedProduct_class A c (w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) = ξ →
      orderedProduct_class A c
        (exteriorPower.map (2 * c) (act u) w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) = ξ) :
    ∃ t : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1),
      (∀ u ∈ S, ExteriorAlgebra.map (act u) t = t) ∧ orderedProduct_class A c t = ξ :=
  orderedProduct_fixed_lift_of_class_fixed A c S act ξ hclass hfixed

end HodgeLean.Foundations
