module

public import HodgeLean.Papers.G34.TypeIIICorollaryProofs

public section

/-! # Hodge classes on powers of type III sixfolds

The statement is Corollary `cor:typeIII` of G34 for one polarized abelian
sixfold with an action of a definite rational quaternion algebra `D` that
contains `ℚ(√−3)`. The Hodge group equality is a hypothesis on the sixfold in a
basis of its own rational cohomology. Theorem B enters through
`G34TheoremB.g34_theoremB` and is not a hypothesis. The statement has no premise
on algebraic classes and no premise on the endomorphism algebra beyond the action.
A family of sixfolds and its moduli space are outside the statement.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj TensorProduct Quaternion
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.Program.GeneralTypeIII
open HodgeLean.Foundations.MeyerRational (binaryNormSymbol)

namespace HodgeLean.Papers.G34

variable (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
  [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]

local instance : Module.Finite ℚ (HQ A 1) := (torusCohomology_cupProductOf A).finite

/-- Every Hodge class on every power of a polarized abelian sixfold of type III is
algebraic, when the Hodge group is the generic group of its quaternionic type.
The algebra is `D = (a, c)` over `ℚ` with `a, c < 0`, so it is totally definite, and `hD`
says that `−3` is not a square at any finite place where `D` ramifies. By
`quaternion_embeds_quadratic_iff` this is the condition that `ℚ(√−3)` embeds in `D`.
The action `rho` and the polarization satisfy the PEL compatibility `hadj`, and
`hGroup` is equality with the connected group of `D`-linear isometries.
The exponent `r = 0` is included.
Source: G34, Hexagon v1.5, § Abelian sixfolds of type III, Corollary `cor:typeIII`,
TeX lines 632–640; Abdulali, Internat. J. Math. 10 (1999), §§2.5 and 4, Theorem 4.1;
Voight, Quaternion Algebras v1.0.7u, Proposition 14.6.7. -/
theorem g34_cor_typeIII
    (pol : HQ A 2) (hdim : TopologicalSpace.dim A.left = 6)
    (hpol : Symplectic.IsNondegenerate
      (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hpos : PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hpol)
    (a c : ℚ) (ha : a < 0) (hc : c < 0)
    (hD : ∀ (p : ℕ) [Fact p.Prime],
      binaryNormSymbol ℚ_[p] (a : ℚ_[p]) (c : ℚ_[p]) = -1 → ¬ IsSquare ((-3 : ℚ) : ℚ_[p]))
    (rho : ℍ[ℚ, a, 0, c] →ₐ[ℚ] AbelianEnd0 A)
    (hadj : ∀ d x y,
      polarizationForm (torusCohomology_cupProductOf A) hpol
        ((abelianEnd0Action A (rho d)).unop x) y =
      polarizationForm (torusCohomology_cupProductOf A) hpol x
        ((abelianEnd0Action A (rho (star d))).unop y))
    {n : ℕ} (basis : Module.Basis (Fin n) ℚ (HQ A 1))
    (hGroup : g2_hodgeGroup
      (abelianVarietyCohomologyOf (finiteBetti_abelian A)
        (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
        (torusCohomology_cupProductOf A)).weight1.H
      (abelianVarietyCohomologyOf (finiteBetti_abelian A)
        (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
        (torusCohomology_cupProductOf A)).weight1.isInternal basis =
      pelGenericGroup
        (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ basis)
          (Algebra.TensorProduct.basis ℂ basis)
          ((polarizationForm (torusCohomology_cupProductOf A) hpol).baseChange ℂ))
        (Set.range fun i : Fin 4 =>
          LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ basis)
            (Algebra.TensorProduct.basis ℂ basis)
            ((abelianEnd0Action A
              (rho (QuaternionAlgebra.basisOneIJK (a : ℚ) 0 c i))).unop.baseChange ℂ)))
    (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (r : ℕ) (power : AbelianPowerData A Y r) (p : ℕ) :
    Hdg^p(Y; ℚ) ≤ algebraicCycleClassSpan Y p :=
  TypeIIICorollaryProofs.g34_cor_typeIII_aux A pol hdim hpol hpos a c ha hc hD rho hadj basis
    hGroup Y r power p

/-- The local condition holds for `D = (−3, −1)`, whose first generator squares to `−3`. -/
example : ∀ (p : ℕ) [Fact p.Prime],
    binaryNormSymbol ℚ_[p] ((-3 : ℚ) : ℚ_[p]) ((-1 : ℚ) : ℚ_[p]) = -1 →
      ¬ IsSquare ((-3 : ℚ) : ℚ_[p]) := by
  refine ((Library.Quaternion.quaternion_embeds_quadratic_iff (by norm_num) (by norm_num)
    fun h => absurd h.nonneg (by norm_num)).mp ⟨QuadraticAlgebra.lift ⟨⟨0, 1, 0, 0⟩, ?_⟩⟩).2
  rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.mk_mul_mk,
    QuaternionAlgebra.algebraMap_eq, QuaternionAlgebra.mk.injEq]
  norm_num

#print axioms g34_cor_typeIII

end HodgeLean.Papers.G34
