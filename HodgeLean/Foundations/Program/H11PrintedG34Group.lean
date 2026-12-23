module

public import HodgeLean.Foundations.Program.H11PrintedG34
public import HodgeLean.Foundations.HodgeGroupAlgebraic

@[expose] public section

/-! G34 power implications with equality of rational algebraic Hodge groups. -/

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.WeilPower
open HodgeLean.Foundations.Symplectic HodgeLean.Adapters NumberField HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G32Native

variable (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A] [IsIntegral A.left]
  [Smooth A.hom] [IsProjective A.hom]
variable {L : Type*} [Field L] [Algebra ℚ L]
variable {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left]
  [Smooth Y.hom] [IsProjective Y.hom] {r : ℕ}

set_option maxHeartbeats 400000 in
/-- Theorem 11.2 with the rational algebraic Hodge-group equality.
Source: G34 Lemma 11.1 and §11, Theorem 11.2; Deligne, Hodge cycles on abelian
varieties, §3; Borel, Linear Algebraic Groups, II.7. -/
theorem h11s_g34_theorem112_group (θ : L →ₐ[ℚ] AbelianEnd0 A) (u : L)
    (hu : u ^ 2 = -algebraMap ℚ L 3) (hL : Algebra.adjoin ℚ {u} = ⊤) (pol : HQ A 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hRos : IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf A) pol) (pwAction A θ u))
    (hHg : letI := (finiteBetti_abelian A).finite 1
      g2_HodgeGroupEqGk (abelianWeightOneHodgeStructure A).H
        (abelianWeightOneHodgeStructure A).isInternal
        (polarizationForm (torusCohomology_cupProductOf A) hη) (pwActionRange A θ)
        (pwAction A θ u) 3)
    (hWA : letI := (finiteBetti_abelian A).finite 1
      WeilClassesAlgebraic (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A)
      (f1_weilAction A θ u 3 hu)
      (isWeilType_of_hodgeLieIsGk (by norm_num) (f1_weilAction A θ u 3 hu)
        (h10_sup_h01_eq_top (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
          (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A)) _ _ (g2_pw_hodgeLieIsGk A θ u (d := (3 : ℚ)) (by norm_num) hu
        (polarizationForm (torusCohomology_cupProductOf A) hη) hHg)))
    (P : AbelianPowerData A Y r) :
    ∀ p : ℕ, Hdg^p(Y; ℚ) ≤ algebraicCycleClassSpan Y p :=
  h11s_g34_theorem112 A θ u hu hL pol hη hRos (g2_pw_hodgeLieIsGk A θ u (d := (3 : ℚ)) (by norm_num) hu
        (polarizationForm (torusCohomology_cupProductOf A) hη) hHg) hWA P

#print axioms h11s_g34_theorem112_group

set_option maxHeartbeats 400000 in
/-- Theorem C with the rational algebraic Hodge-group equality.
Source: G34 Theorem C and §11, Lemma 11.1; Deligne, Hodge cycles on abelian
varieties, §3; Borel, Linear Algebraic Groups, II.7. -/
theorem h11s_g34_theoremC_group (hB : G34TheoremBStatement A) (θ : L →ₐ[ℚ] AbelianEnd0 A) (u : L)
    (hu : u ^ 2 = -algebraMap ℚ L 3) (hL : Algebra.adjoin ℚ {u} = ⊤) (pol : HQ A 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hRos : IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf A) pol) (pwAction A θ u))
    (hHg : letI := (finiteBetti_abelian A).finite 1
      g2_HodgeGroupEqGk (abelianWeightOneHodgeStructure A).H
        (abelianWeightOneHodgeStructure A).isInternal
        (polarizationForm (torusCohomology_cupProductOf A) hη) (pwActionRange A θ)
        (pwAction A θ u) 3)
    (hPos : PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hη)
    (hDim : TopologicalSpace.dim A.left = 6)
    (P : AbelianPowerData A Y r) :
    ∀ p : ℕ, Hdg^p(Y; ℚ) ≤ algebraicCycleClassSpan Y p :=
  h11s_g34_theoremC A hB θ u hu hL pol hη hRos (g2_pw_hodgeLieIsGk A θ u (d := (3 : ℚ)) (by norm_num) hu
        (polarizationForm (torusCohomology_cupProductOf A) hη) hHg) hPos hDim P

#print axioms h11s_g34_theoremC_group

end HodgeLean.Foundations.Program.G32Native
