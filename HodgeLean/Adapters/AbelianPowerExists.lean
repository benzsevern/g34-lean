module

public import HodgeLean.Adapters.AbelianPowerExistsProofs

public section

/-! # Existence of the powers of an abelian variety

For every exponent there is an abelian variety with the power data of `A`,
including exponent zero, where it is a point. The witness is `g3_power A r` with
`g3_powerData A r`. No cohomological statement is made.
-/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeLean.Adapters

/-- C4: every power of `A` exists as an integral, smooth, projective commutative
group variety with its projections and inclusions. The exponent `r = 0` is allowed.
Source: G34, Hexagon v1.5, Corollary `cor:typeIII`, TeX line 633 ("every power");
Mumford, Abelian Varieties, §19 (biproducts of abelian varieties). -/
theorem abelianPower_exists (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] (r : ℕ) :
    ∃ (Y : Over (Spec ↧ℂ)) (_ : GrpObj Y) (_ : IsCommMonObj Y),
      IsIntegral Y.left ∧ Smooth Y.hom ∧ IsProjective Y.hom ∧
        Nonempty (AbelianPowerData A Y r) :=
  abelianPower_exists_aux A r

/-- The square of `A`. -/
example (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] :
    ∃ (Y : Over (Spec ↧ℂ)) (_ : GrpObj Y) (_ : IsCommMonObj Y),
      Nonempty (AbelianPowerData A Y 2) := by
  obtain ⟨Y, hG, hC, -, -, -, hP⟩ := abelianPower_exists A 2
  exact ⟨Y, hG, hC, hP⟩

#print axioms abelianPower_exists

end HodgeLean.Adapters
