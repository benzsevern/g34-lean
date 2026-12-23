module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Abelian.OrderedProductFixedGeneratorsProofs

/-!
# Ordered-product class fixedness from decomposable wedges

The implication from generator fixedness gives class fixedness on the image
of the exterior power.
-/

noncomputable section

open HodgeLean.RealDefs
open scoped TensorProduct

namespace HodgeLean.Foundations

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- A linear family of ordered-product classes is fixed if its values on
decomposable wedges are fixed.
Source: G34 v1.5, Proposition 4.6, step 2; `exteriorPower.linearMap_ext` and
`orderedProduct_homogeneous_class_bijective`. -/
public theorem orderedProduct_class_fixed_of_decomposable
    {r n : ℕ} (A : Fin r → AbelianQuotient.Variety) (c : ℕ)
    {U V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Set U) (act : U → Module.End ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (C : ⋀[ℂ]^n V →ₗ[ℂ] ℂ ⊗[ℚ] HQ (orderedProductVariety A).X (2 * c))
    (hgen : ∀ u ∈ S, ∀ (v : Fin n → V)
      (w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)),
      orderedProduct_class A c w = C (exteriorPower.ιMulti ℂ n v) →
      orderedProduct_class A c
        (exteriorPower.map (2 * c) (act u) w : ExteriorAlgebra ℂ _) =
          C (exteriorPower.ιMulti ℂ n v)) :
    ∀ t : ⋀[ℂ]^n V, ∀ u ∈ S, ∀ w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1),
      orderedProduct_class A c w = C t →
      orderedProduct_class A c
        (exteriorPower.map (2 * c) (act u) w : ExteriorAlgebra ℂ _) = C t :=
  orderedProduct_class_fixed_of_decomposable_aux A c S act C hgen

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example
    {r n : ℕ} (A : Fin r → AbelianQuotient.Variety) (c : ℕ)
    {U V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Set U) (act : U → Module.End ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (C : ⋀[ℂ]^n V →ₗ[ℂ] ℂ ⊗[ℚ] HQ (orderedProductVariety A).X (2 * c))
    (hgen : ∀ u ∈ S, ∀ (v : Fin n → V)
      (w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)),
      orderedProduct_class A c w = C (exteriorPower.ιMulti ℂ n v) →
      orderedProduct_class A c
        (exteriorPower.map (2 * c) (act u) w : ExteriorAlgebra ℂ _) =
          C (exteriorPower.ιMulti ℂ n v)) :
    ∀ t : ⋀[ℂ]^n V, ∀ u ∈ S, ∀ w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1),
      orderedProduct_class A c w = C t →
      orderedProduct_class A c
        (exteriorPower.map (2 * c) (act u) w : ExteriorAlgebra ℂ _) = C t :=
  orderedProduct_class_fixed_of_decomposable A c S act C hgen

end HodgeLean.Foundations
