module

public import HodgeLean.Foundations.Library.Families.StructureCechProductProofs

/-! # Degree-one Čech comparison for products of schemes

Affine covers compare additive Čech classes with sheaf cohomology and give
external products for flat, quasi-compact, separated schemes over an affine base.
The two projection pullbacks generate in degree one given universal degree-zero
units.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeLean.Foundations.Library.Families.StructureCechProduct

/-- The fixed affine-cover comparison is surjective and respects refined pullbacks.
Source: Stacks Project (2026), Lemmas 20.11.2, 20.11.3, 20.24.1 and 30.2.2
(Tags 01EQ, 0B8R, 02FU and 01XB, checked against source). -/
theorem structureCechH1_affineCover_surjective : StructureCechAffineH1Comparison.{u} :=
  structureCechH1_affineCover_surjective_aux

/-- The ring-linear degree-one product maps give the projection sum after
universal degree-zero units identify the constants from both factors.
Source: Stacks Project (2026), Lemmas 36.23.1 and 36.32.6 (Tags 0FLQ and 0E0L). -/
theorem structureCechProduct_degreeOne {S X Y P : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (g : Y ⟶ S) [Flat f] [Flat g]
    [QuasiCompact f] [QuasiCompact g] [IsSeparated f] [IsSeparated g]
    (p : P ⟶ X) (q : P ⟶ Y) (sq : IsPullback p q f g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (M : P.OrderedAffineCover)
    (left : M.ι → K.ι) (right : M.ι → L.ι)
    (hleft : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (left a))
    (hright : ∀ a, M.U a ≤ q ⁻¹ᵁ L.U (right a)) :
    StructureCechProductDegreeOne f g p q K L M left right hleft hright :=
  structureCechProduct_degreeOne_aux f g p q sq K L M left right hleft hright

#print axioms structureCechH1_affineCover_surjective
#print axioms structureCechProduct_degreeOne

end HodgeLean.Foundations.Library.Families.StructureCechProduct
