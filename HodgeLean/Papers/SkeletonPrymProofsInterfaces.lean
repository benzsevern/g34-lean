module

public import HodgeLean.Adapters.AbelianCMDataDefs
public import HodgeLean.Adapters.AbelianEndomorphismsDefs
public import HodgeLean.Adapters.AbelianHodgeDischarge
public import HodgeLean.Adapters.AbelianHomPullbackDefs
public import HodgeLean.Adapters.CupProductOf
public import HodgeLean.Adapters.HodgeHigherDegreeAbelianDefs
public import HodgeLean.Adapters.PWTheorem42Eisenstein
public import HodgeLean.Adapters.PWTheorem42EisensteinDefs
public import HodgeLean.Adapters.PowersVocabulary
public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Foundations.ComplexSheafSingular
public import HodgeLean.Foundations.DualForm
public import HodgeLean.Foundations.PowersVocabularyDefs
public import HodgeLean.Foundations.Symplectic
public import HodgeLean.Papers.QS3ClassData
public import HodgeLean.Papers.SkeletonPrymDefsInterfaces
public import HodgeLean.RealDefs.AbelianVariety
public import HodgeLean.RealDefs.DimensionThree
public import HodgeLean.RealDefs.F1569
public import HodgeLean.RealDefs.Operations
public import HodgeLean.RealDefs.WeilClasses

@[expose] public section


/-! # G32 main-theorem skeleton: proof obligations -/

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.WeilPower
open HodgeLean.Foundations.Symplectic
open HodgeLean.Adapters

namespace HodgeLean.Papers

variable (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A] [IsIntegral A.left]
  [Smooth A.hom] [IsProjective A.hom]
variable {L : Type*} [Field L] [Algebra ℚ L]
variable {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left]
  [Smooth Y.hom] [IsProjective Y.hom] {r : ℕ}

theorem skelg32_theorem92_conditional_aux (θ : L →ₐ[ℚ] AbelianEnd0 A) (u : L)
    (hu : u ^ 2 = -algebraMap ℚ L 3) (hL : Algebra.adjoin ℚ {u} = ⊤) (pol : HQ A 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hRos : IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf A) pol) (pwAction A θ u))
    (hGk : letI := (finiteBetti_abelian A).finite 1
      HodgeLieIsGk (abelianWeightOneHodgeStructure A).H
        (abelianWeightOneHodgeStructure A).isInternal
        (polarizationForm (torusCohomology_cupProductOf A) hη) (pwActionRange A θ)
        (pwAction A θ u))
    (hWA : letI := (finiteBetti_abelian A).finite 1
      WeilClassesAlgebraic (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A)
      (f1_weilAction A θ u 3 hu)
      (isWeilType_of_hodgeLieIsGk (by norm_num) (f1_weilAction A θ u 3 hu)
        (h10_sup_h01_eq_top (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
          (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A)) _ _ hGk))
    (P : AbelianPowerData A Y r)
    (hPull : ∀ (a : Fin r → pwOrder A θ) (q : ℕ),
      (algebraicCycleClassSpan A q).map (homPullback (P.pwSumMap θ a) (2 * q)) ≤
        algebraicCycleClassSpan Y q)
    (hC9 : CycleClassMultiplicative (cupProductOf Y)) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(Y; ℚ) ≤ algebraicCycleClassSpan Y p :=
  HodgeLean.Adapters.pw_thm_4_2_hc A θ u hu hL pol hη hRos hGk hWA P hPull hC9 h11

end HodgeLean.Papers
