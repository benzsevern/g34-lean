module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.SignedOccurrenceInputsProofs

/-!
An implication from supplier lattice membership, algebraic endomorphisms and
cyclotomic coordinates on their images matching the numerical ranks supplies
the occurrence data for Proposition 4.6 on the marked Jacobians.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers HodgeLean.RealDefs
open scoped BigOperators CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

/-- Choose finite integer coefficients from the supplier lattice and realize
each supported endomorphism by its embedded image, retaining its pullback kernel.
Source: G34 v1.5, Proposition 4.6, steps 1–2; Mumford, Abelian Varieties, §8. -/
theorem signed_support_embedded_images
    {I B L : Type*} [AddCommGroup L] (value : B → L) (target : L)
    (hspan : target ∈ Submodule.span ℤ (Set.range value))
    (J : I → AbelianQuotient.Variety)
    (f : ∀ s, B → AbelianQuotient.Hom (J s) (J s)) :
    ∃ (coeff : B →₀ ℤ) (S : ∀ s, coeff.support → AbelianQuotient.Subvariety (J s)),
      (∑ b ∈ coeff.support, coeff b • value b) = target ∧
      (∀ s b, S s b = AbelianQuotient.imageSubvariety (f s b)) ∧
      (∀ s b, LinearMap.ker (homPullback (S s b).inclusion.hom 1) =
        LinearMap.ker (homPullback (f s b).hom 1)) :=
  signed_support_embedded_images_aux value target hspan J f

/-- Compute the dimension of the quotient by a complementary kernel from
cyclotomic coordinates on the selected embedded factor.
Source: G34 v1.5, Proposition 4.6, Spaces, classes and degrees;
Mumford, Abelian Varieties, §§7–8, 19; `cyc_finrank_field`. -/
theorem complement_quotient_dim_of_cyclotomic_coords
    {A : AbelianQuotient.Variety} {S N : AbelianQuotient.Subvariety A}
    (q : AbelianQuotient.Projection N)
    (hadd : ccm2_IsogenyOnPoints (AbelianQuotient.additionMap S N))
    (hq : Function.Surjective (Point.map q.map.hom))
    (hk : {x : ComplexPoint A.X | Point.map q.map.hom x = 1} =
      Set.range (Point.map N.inclusion.hom))
    (order rank : ℕ) [NeZero order]
    (coords : HQ S.B.X 1 ≃ₗ[ℚ] (Fin rank → cyc_Field order)) :
    2 * TopologicalSpace.dim q.Q.X.left = order.totient * rank :=
  complement_quotient_dim_of_cyclotomic_coords_aux q hadd hq hk order rank coords

/-- Transfer the parity of the admissible supplier's numerical rank to
the natural-number multiplicity used in its determinant degree.
Source: G34 v1.5, Definition 4.1 and Theorem 5.1; `SupplierAdmissible`. -/
theorem supplier_rank_mod_two_of_admissible
    {order genus rank : ℕ} {exps : List ℕ}
    (hadm : SupplierAdmissible order genus exps)
    (hrank : (rank : ℤ) = (2 * genus - 2 + exps.length : ℤ)) :
    rank % 2 = 0 :=
  supplier_rank_mod_two_of_admissible_aux hadm hrank

end HodgeLean.Foundations.Program.G34Native
