module

public import HodgeLean.Adapters.PWTheorem42Proofs

public section

/-! Small model, transport and transitivity steps for the Theorem 4.2 checks. -/

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.WeilPower
open HodgeLean.Foundations.Symplectic NumberField

namespace HodgeLean.Adapters

variable (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A] [IsIntegral A.left]
  [Smooth A.hom] [IsProjective A.hom]
variable {L : Type*} [Field L] [NumberField L] [IsCMField L]

variable {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom]
  [IsProjective Y.hom] {r : ℕ}

theorem pw42_map_congr {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (S T : Submodule ℚ V) (h : S = T) :
    S.map f = T.map f :=
  congrArg (fun U : Submodule ℚ V => U.map f) h

theorem pw42_finrank_two_model (hL : Module.finrank ℚ L = 2) (θ : L →ₐ[ℚ] AbelianEnd0 A) (u : L) {d : ℚ}
    (hd : 0 < d) (hu : u ^ 2 = -algebraMap ℚ L d)
    (hW : letI := (finiteBetti_abelian A).finite 1; (f1_weilAction A θ u d hu).IsWeilType)
    (r k : ℕ) :
    letI := (finiteBetti_abelian A).finite 1
    cmPowerSpan (pwActionRange A θ)
      (rationalExteriorHodge (abelianWeightOneHodgeStructure A).H
        (abelianWeightOneHodgeStructure A).isInternal r 2)
      ((f1_weilAction A θ u d hu).weilClasses
        (h10_sup_h01_eq_top (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
          (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A)) hW)
      k =
    divisorPulledWeilSpan (pwAction A θ u)
      (rationalExteriorHodge (abelianWeightOneHodgeStructure A).H
        (abelianWeightOneHodgeStructure A).isInternal r 2)
      ((f1_weilAction A θ u d hu).weilClasses
        (h10_sup_h01_eq_top (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
          (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A)) hW)
      k := by
  letI := (finiteBetti_abelian A).finite 1
  exact spec_a6_cmPowerSpan_range_eq_divisorPulledWeilSpan hL (pwAction A θ) u hd
    (by rw [hu, map_neg]) _ _ k

theorem pw42_powerSpan_eq_bot (θ : L →ₐ[ℚ] AbelianEnd0 A) (u : L) {d : ℚ} (hd : 0 < d)
    (hu : u ^ 2 = -algebraMap ℚ L d) (pol : HQ A 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hRos : ∀ (a : L) (x y : HQ A 1),
      polarizationForm (torusCohomology_cupProductOf A) hη (pwAction A θ a x) y =
        polarizationForm (torusCohomology_cupProductOf A) hη x
          (pwAction A θ (IsCMField.complexConj L a) y))
    (hGk : letI := (finiteBetti_abelian A).finite 1
      HodgeLieIsGk (abelianWeightOneHodgeStructure A).H
        (abelianWeightOneHodgeStructure A).isInternal
        (polarizationForm (torusCohomology_cupProductOf A) hη) (pwActionRange A θ)
        (pwAction A θ u))
    (P : AbelianPowerData A Y r) (p : ℕ) (hp : r * dim A.left < p) :
    letI := (finiteBetti_abelian A).finite 1
    pwPowerSpan A θ u d hu
      (isWeilType_of_hodgeLieIsGk hd (f1_weilAction A θ u d hu)
        (h10_sup_h01_eq_top (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
          (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A)) _ _ hGk) P p = ⊥ := by
  letI := (finiteBetti_abelian A).finite 1
  exact (pw_thm_4_2_generation_general_aux A θ u hd hu pol hη hRos hGk P p).symm.trans
    (spec_g2_hodgeClasses_eq_bot_of_lt P p hp)

theorem pw42_hodge_zero_eq_top (θ : L →ₐ[ℚ] AbelianEnd0 A) (u : L) {d : ℚ} (hd : 0 < d)
    (hu : u ^ 2 = -algebraMap ℚ L d) (pol : HQ A 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hRos : ∀ (a : L) (x y : HQ A 1),
      polarizationForm (torusCohomology_cupProductOf A) hη (pwAction A θ a x) y =
        polarizationForm (torusCohomology_cupProductOf A) hη x
          (pwAction A θ (IsCMField.complexConj L a) y))
    (hGk : letI := (finiteBetti_abelian A).finite 1
      HodgeLieIsGk (abelianWeightOneHodgeStructure A).H
        (abelianWeightOneHodgeStructure A).isInternal
        (polarizationForm (torusCohomology_cupProductOf A) hη) (pwActionRange A θ)
        (pwAction A θ u))
    (P : AbelianPowerData A Y r) :
    Hdg^0(Y; ℚ) = ⊤ := by
  letI := (finiteBetti_abelian A).finite 1
  exact (pw_thm_4_2_generation_general_aux A θ u hd hu pol hη hRos hGk P 0).trans
    (f1_pwPowerSpan_zero A θ u d hu _ P)

theorem pw42_finrank_two_transport (hL : Module.finrank ℚ L = 2) (θ : L →ₐ[ℚ] AbelianEnd0 A) (u : L) {d : ℚ}
    (hd : 0 < d) (hu : u ^ 2 = -algebraMap ℚ L d)
    (hW : letI := (finiteBetti_abelian A).finite 1; (f1_weilAction A θ u d hu).IsWeilType)
    (P : AbelianPowerData A Y r) (p : ℕ) :
    letI := (finiteBetti_abelian A).finite 1
    pwPowerSpan A θ u d hu hW P p =
      (divisorPulledWeilSpan (pwAction A θ u)
        (rationalExteriorHodge (abelianWeightOneHodgeStructure A).H
          (abelianWeightOneHodgeStructure A).isInternal r 2)
        ((f1_weilAction A θ u d hu).weilClasses
          (h10_sup_h01_eq_top (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
            (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A)) hW)
        (2 * p)).map (P.cohomologyMap (2 * p)) := by
  letI := (finiteBetti_abelian A).finite 1
  exact pw42_map_congr (P.cohomologyMap (2 * p)) _ _
    (pw42_finrank_two_model A hL θ u hd hu hW r (2 * p))

end HodgeLean.Adapters
