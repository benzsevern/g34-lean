module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyKunnethStepsProofs

/-! Künneth coordinates of the self-product under a self-map that covers a pair of
factor maps. The statement compares the ordered external cup coordinates of two
product covers: a self-map of the product acts on each Künneth summand as the
tensor product of the factor pullbacks. It is stated over a field for the structure
sheaf Čech model and asks for no group law. It does not compare ideal coefficients
on a thickening. -/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

open CategoryTheory.CartesianMonoidalCategory (fst snd)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "H[" A ";" K ";" n "]" =>
  HomologicalComplex.homology (C := ModuleCat k) (structureCech A K) n

/-- A self-map of the product that covers `φ` on the first factor and `ψ` on
the second acts on the `(i, j)` Künneth summand by `φ^* ⊗ ψ^*`. The two Künneth
coordinates may use different covers, and the factor pullbacks run between their
factor covers.
Source: The Stacks Project (2026), Lemma 33.29.1, Tag 0BED (Künneth coordinates by
external cup; checked against source, as cited in `AbelianDeformCohomology.lean`) and
§20.25, Eq. (20.25.3.2), Tag 07MB (the Čech cup as the product of front and back faces;
checked against source, as cited in `AbelianDeformCohomologyCupLaws.lean`). Compatibility
with the factor pullbacks is derived here from that face formula. Consumer: `exists_rosatiCechCoordinates_markedTwist`, G34 SM.b unit 17,
piece 17b. -/
theorem structureCech_kunneth_pullback_tmul
    (A : Over B) {K L : A.left.OrderedAffineCover}
    {P Q : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (E : CechKunneth A L Q)
    {φ ψ : A ⟶ A} {u : A ⊗ A ⟶ A ⊗ A}
    (hu₁ : u ≫ fst A A = fst A A ≫ φ) (hu₂ : u ≫ snd A A = snd A A ≫ ψ)
    (Fφ : CechPullback φ K L) (Fψ : CechPullback ψ K L) (F : CechPullback u P Q)
    (n : ℕ) (ij : {p : ℕ × ℕ // p.1 + p.2 = n})
    (x : H[A; K; ij.val.1]) (y : H[A; K; ij.val.2]) :
    F.onH n (D.equiv n (DirectSum.lof k _ _ ij (x ⊗ₜ[k] y))) =
      E.equiv n (DirectSum.lof k _ _ ij (Fφ.onH ij.val.1 x ⊗ₜ[k] Fψ.onH ij.val.2 y)) :=
  structureCech_kunneth_pullback_tmul_aux A D E hu₁ hu₂ Fφ Fψ F n ij x y

#print axioms structureCech_kunneth_pullback_tmul

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
