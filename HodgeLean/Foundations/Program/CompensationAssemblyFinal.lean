module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalProofs
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section

/-! Implication from G34 Theorem A and surface algebraicity through the geometric compensation classes.
-/
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.Symplectic ComplexConjugate
namespace HodgeLean.Foundations.Program

/-- C5 matched coordinates of every nonzero rational eightfold Weil class.
Source: G34 v1.5, proof of Proposition 10.2; van Geemen, LNM 1594, §4.2. -/
theorem cqa_matched_coordinates (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2)
    (WA : letI := (finiteBetti_abelian A).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure A) 3)
    (hWA : letI := (finiteBetti_abelian A).finite 1; WA.IsWeilType) (WY : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hWY : letI := (finiteBetti_abelian Y).finite 1; WY.IsWeilType) (W : letI := (finiteBetti_abelian (A ⊗ Y)).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure (A ⊗ Y)) 3)
    (hW : letI := (finiteBetti_abelian (A ⊗ Y)).finite 1; W.IsWeilType)
    (hJA : ∀ a, W.J (homPullback (fst A Y) 1 a) = homPullback (fst A Y) 1 (WA.J a))
    (hJY : ∀ b, W.J (homPullback (snd A Y) 1 b) = homPullback (snd A Y) 1 (WY.J b))
    (hkWA : 2 * Module.finrank ℂ ↥(WA.Vs ⊓ (abelianWeightOneHodgeStructure A).H (1, 0)) = 6) (hkWY : 2 * Module.finrank ℂ ↥(WY.Vs ⊓ (abelianWeightOneHodgeStructure Y).H (1, 0)) = 2) (hkW : 2 * Module.finrank ℂ ↥(W.Vs ⊓ (abelianWeightOneHodgeStructure (A ⊗ Y)).H (1, 0)) = 8)
    (ξ : HQ (A ⊗ Y) 8) (hξ : ξ ∈ cqa_weilAt (A ⊗ Y) W hW 8 hkW) (hξ0 : ξ ≠ 0) :
    ∃ (u : ℂ ⊗[ℚ] HQ A 6) (w : ℂ ⊗[ℚ] HQ Y 2) (c : ℂ),
      u ∈ cqa_line A 6 WA.Vs ∧ w ∈ cq9_line Y WY.Vs ∧ w ≠ 0 ∧ c ≠ 0 ∧
      LinearIndependent ℂ (![u, HodgeBlocks.sigmaQ (HQ A 6) u] : Fin 2 → ℂ ⊗[ℚ] HQ A 6) ∧
      (1 ⊗ₜ[ℚ] ξ) = c • cq8_crossC A Y 6 2 u w +
        conj c • cq8_crossC A Y 6 2 (HodgeBlocks.sigmaQ (HQ A 6) u) (HodgeBlocks.sigmaQ (HQ Y 2) w) :=
  cqa_matched_coordinates_aux A Y hA hY WA hWA WY hWY W hW hJA hJY hkWA hkWY hkW ξ hξ hξ0

example := @cqa_matched_coordinates

/-- Surface descent and the squared CM twist.
Source: G34 v1.5, proof of Proposition 10.2, two independent classes; cq8_surfaceEnd2_Vs. -/
theorem cqa_surface_coordinates (E : Over (Spec ↧ℂ)) [GrpObj E] [IsCommMonObj E]
    [IsIntegral E.left] [Smooth E.hom] [IsProjective E.hom] (hE : TopologicalSpace.dim E.left = 1)
    (ρ : E ⟶ E) [IsMonHom ρ] (hρ : 𝟙 E * ρ * (ρ ≫ ρ) = 1)
    (WY : letI := (finiteBetti_abelian (E ⊗ E)).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure (E ⊗ E)) 3)
    (hWY : letI := (finiteBetti_abelian (E ⊗ E)).finite 1; WY.IsWeilType)
    (hJ : WY.J = cp_weilOperator (E ⊗ E) (cp_conjAut E ρ))
    (hkWY : 2 * Module.finrank ℂ ↥(WY.Vs ⊓ (abelianWeightOneHodgeStructure (E ⊗ E)).H (1, 0)) = 2)
    (y : HQ (E ⊗ E) 2) (hy : y ∈ cqa_weilAt (E ⊗ E) WY hWY 2 hkWY) (hy0 : y ≠ 0) :
    ∃ (w : ℂ ⊗[ℚ] HQ (E ⊗ E) 2) (a : ℂ),
      w ∈ cq9_line (E ⊗ E) WY.Vs ∧ w ≠ 0 ∧ a ≠ 0 ∧
      (1 ⊗ₜ[ℚ] y) = a • w + conj a • (HodgeBlocks.sigmaQ (HQ (E ⊗ E) 2) w) ∧
      (1 ⊗ₜ[ℚ] homPullback (cq8_surfaceEnd2 E ρ) 2 y) =
        (((1 + cp_zeta) ^ 2) * a) • w +
          conj (((1 + cp_zeta) ^ 2) * a) • (HodgeBlocks.sigmaQ (HQ (E ⊗ E) 2) w) :=
  cqa_surface_coordinates_aux E hE ρ hρ WY hWY hJ hkWY y hy hy0

example := @cqa_surface_coordinates

/-- C7 identifies the geometric projection with tensor contraction.
Source: Hatcher, Algebraic Topology, §3.2 and Theorem 3.15; cq9_cross_cup. -/
theorem cqa_projection_tensor (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (t : (ℂ ⊗[ℚ] HQ A 6) ⊗[ℂ] (ℂ ⊗[ℚ] HQ Y 2))
    (y : ℂ ⊗[ℚ] HQ Y 2) :
    (cqa_projection A Y hY).baseChange ℂ
      ((cupProductOf (A ⊗ Y)).cupC rfl
        (TensorProduct.lift (cq8_crossC A Y 6 2) t)
        ((homPullback (snd A Y) 2).baseChange ℂ y)) =
      cq9_contract Y (cqa_integration Y hY).toLinearMap y t :=
  cqa_projection_tensor_aux A Y hY t y

example := @cqa_projection_tensor

/-- Rational descent places the geometric class in the sixfold Weil space.
Source: van Geemen, LNM 1594, §4.2; HodgeBlocks rational-kernel descent. -/
theorem cqa_class_mem_weil (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2)
    (WA : letI := (finiteBetti_abelian A).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure A) 3)
    (hWA : letI := (finiteBetti_abelian A).finite 1; WA.IsWeilType) (WY : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hWY : letI := (finiteBetti_abelian Y).finite 1; WY.IsWeilType) (W : letI := (finiteBetti_abelian (A ⊗ Y)).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure (A ⊗ Y)) 3)
    (hW : letI := (finiteBetti_abelian (A ⊗ Y)).finite 1; W.IsWeilType)
    (hJA : ∀ a, W.J (homPullback (fst A Y) 1 a) = homPullback (fst A Y) 1 (WA.J a))
    (hJY : ∀ b, W.J (homPullback (snd A Y) 1 b) = homPullback (snd A Y) 1 (WY.J b))
    (hkWA : 2 * Module.finrank ℂ ↥(WA.Vs ⊓ (abelianWeightOneHodgeStructure A).H (1, 0)) = 6) (hkWY : 2 * Module.finrank ℂ ↥(WY.Vs ⊓ (abelianWeightOneHodgeStructure Y).H (1, 0)) = 2) (hkW : 2 * Module.finrank ℂ ↥(W.Vs ⊓ (abelianWeightOneHodgeStructure (A ⊗ Y)).H (1, 0)) = 8)
    (ξ : HQ (A ⊗ Y) 8) (hξ : ξ ∈ cqa_weilAt (A ⊗ Y) W hW 8 hkW)
    (y : HQ Y 2) (hy : y ∈ cqa_weilAt Y WY hWY 2 hkWY) :
    cqa_class A Y hY ξ y ∈ cqa_weilAt A WA hWA 6 hkWA :=
  cqa_class_mem_weil_aux A Y hA hY WA hWA WY hWY W hW hJA hJY hkWA hkWY hkW ξ hξ y hy

example := @cqa_class_mem_weil

/-- Algebraicity from the displayed Theorem A and surface inputs.
Source: G34 v1.5, Theorem A and proof of Proposition 10.2; Fulton, Intersection Theory, Proposition 19.1.2. -/
theorem cqa_class_mem_algebraic (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2)
    (WA : letI := (finiteBetti_abelian A).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure A) 3)
    (hWA : letI := (finiteBetti_abelian A).finite 1; WA.IsWeilType) (WY : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hWY : letI := (finiteBetti_abelian Y).finite 1; WY.IsWeilType) (W : letI := (finiteBetti_abelian (A ⊗ Y)).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure (A ⊗ Y)) 3)
    (hW : letI := (finiteBetti_abelian (A ⊗ Y)).finite 1; W.IsWeilType)
    (hJA : ∀ a, W.J (homPullback (fst A Y) 1 a) = homPullback (fst A Y) 1 (WA.J a))
    (hJY : ∀ b, W.J (homPullback (snd A Y) 1 b) = homPullback (snd A Y) 1 (WY.J b))
    (hkWA : 2 * Module.finrank ℂ ↥(WA.Vs ⊓ (abelianWeightOneHodgeStructure A).H (1, 0)) = 6) (hkWY : 2 * Module.finrank ℂ ↥(WY.Vs ⊓ (abelianWeightOneHodgeStructure Y).H (1, 0)) = 2) (hkW : 2 * Module.finrank ℂ ↥(W.Vs ⊓ (abelianWeightOneHodgeStructure (A ⊗ Y)).H (1, 0)) = 8)
    (pol : HQ (A ⊗ Y) 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (A ⊗ Y)) pol))
    (hRos : letI := (finiteBetti_abelian (A ⊗ Y)).finite 1;
      IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf (A ⊗ Y)) pol) W.J)
    (hPos : PolarizationPositive (finiteBetti_abelian (A ⊗ Y)) (spec_bettiDeRhamIso_abelian (A ⊗ Y))
      (hodgeDecomposition_of_abelian (A ⊗ Y)) (torusCohomology_cupProductOf (A ⊗ Y)) hη)
    (hDisc : weilDatumClass (finiteBetti_abelian (A ⊗ Y)) (spec_bettiDeRhamIso_abelian (A ⊗ Y))
      (hodgeDecomposition_of_abelian (A ⊗ Y)) (torusCohomology_cupProductOf (A ⊗ Y)) W hη hRos = 1)
    (hTheoremA : G34TheoremAStatement (A ⊗ Y))
    (hSurface : ∀ z ∈ cqa_weilAt Y WY hWY 2 hkWY, z ∈ algebraicCycleClassSpan Y 1)
    (ξ : HQ (A ⊗ Y) 8) (hξ : ξ ∈ cqa_weilAt (A ⊗ Y) W hW 8 hkW)
    (y : HQ Y 2) (hy : y ∈ cqa_weilAt Y WY hWY 2 hkWY) :
    cqa_class A Y hY ξ y ∈ algebraicCycleClassSpan A 3 :=
  cqa_class_mem_algebraic_aux A Y hA hY WA hWA WY hWY W hW hJA hJY hkWA hkWY hkW pol hη hRos hPos hDisc hTheoremA hSurface ξ hξ y hy

example := @cqa_class_mem_algebraic

/-- The two rational geometric classes are independent.
Source: G34 v1.5, proof of Proposition 10.2; cq9_contract_independent. -/
theorem cqa_classes_independent (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] (E : Over (Spec ↧ℂ)) [GrpObj E] [IsCommMonObj E]
    [IsIntegral E.left] [Smooth E.hom] [IsProjective E.hom] (hE : TopologicalSpace.dim E.left = 1)
    (ρ : E ⟶ E) [IsMonHom ρ] (hρ : 𝟙 E * ρ * (ρ ≫ ρ) = 1)
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim (E ⊗ E).left = 2)
    (WA : letI := (finiteBetti_abelian A).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure A) 3)
    (hWA : letI := (finiteBetti_abelian A).finite 1; WA.IsWeilType) (WY : letI := (finiteBetti_abelian (E ⊗ E)).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure (E ⊗ E)) 3)
    (hWY : letI := (finiteBetti_abelian (E ⊗ E)).finite 1; WY.IsWeilType) (W : letI := (finiteBetti_abelian (A ⊗ (E ⊗ E))).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure (A ⊗ (E ⊗ E))) 3)
    (hW : letI := (finiteBetti_abelian (A ⊗ (E ⊗ E))).finite 1; W.IsWeilType)
    (hJA : ∀ a, W.J (homPullback (fst A (E ⊗ E)) 1 a) = homPullback (fst A (E ⊗ E)) 1 (WA.J a))
    (hJY : ∀ b, W.J (homPullback (snd A (E ⊗ E)) 1 b) = homPullback (snd A (E ⊗ E)) 1 (WY.J b))
    (hkWA : 2 * Module.finrank ℂ ↥(WA.Vs ⊓ (abelianWeightOneHodgeStructure A).H (1, 0)) = 6) (hkWY : 2 * Module.finrank ℂ ↥(WY.Vs ⊓ (abelianWeightOneHodgeStructure (E ⊗ E)).H (1, 0)) = 2) (hkW : 2 * Module.finrank ℂ ↥(W.Vs ⊓ (abelianWeightOneHodgeStructure (A ⊗ (E ⊗ E))).H (1, 0)) = 8)
    (hJ : WY.J = cp_weilOperator (E ⊗ E) (cp_conjAut E ρ))
    (ξ : HQ (A ⊗ (E ⊗ E)) 8) (hξ : ξ ∈ cqa_weilAt (A ⊗ (E ⊗ E)) W hW 8 hkW) (hξ0 : ξ ≠ 0)
    (y : HQ (E ⊗ E) 2) (hy : y ∈ cqa_weilAt (E ⊗ E) WY hWY 2 hkWY) (hy0 : y ≠ 0) :
    LinearIndependent ℚ (![cqa_class A (E ⊗ E) hY ξ y,
      cqa_class A (E ⊗ E) hY ξ (homPullback (cq8_surfaceEnd2 E ρ) 2 y)] : Fin 2 → HQ A 6) :=
  cqa_classes_independent_aux A E hE ρ hρ hA hY WA hWA WY hWY W hW hJA hJY hkWA hkWY hkW hJ ξ hξ hξ0 y hy hy0

example := @cqa_classes_independent

/-- Rank two yields algebraicity for the polarized sixfold.
Source: G34 v1.5, Proposition 10.2; cq8_weilClassOf_finrank. -/
theorem cqa_weilClassesAlgebraic (Q : g32t_Sixfold) (hQ : g32t_PolarizedWeil Q)
    (hTheoremA : ∀ (B : Over (Spec ↧ℂ)),
      [GrpObj B] → [IsCommMonObj B] → [IsIntegral B.left] →
      [Smooth B.hom] → [IsProjective B.hom] → G34TheoremAStatement B)
    (hSurface : ∀ (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (_hY : TopologicalSpace.dim Y.left = 2)
      (WY : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hWY : letI := (finiteBetti_abelian Y).finite 1; WY.IsWeilType), WeilClassesAlgebraic (finiteBetti_abelian Y) (spec_bettiDeRhamIso_abelian Y)
      (hodgeDecomposition_of_abelian Y) (torusCohomology_cupProductOf Y) WY hWY) :
    WeilClassesAlgebraic (finiteBetti_abelian Q.X) (spec_bettiDeRhamIso_abelian Q.X)
      (hodgeDecomposition_of_abelian Q.X) (torusCohomology_cupProductOf Q.X) Q.W hQ.isWeilType :=
  cqa_weilClassesAlgebraic_aux Q hQ hTheoremA hSurface

example := @cqa_weilClassesAlgebraic

/-- Chain to the consumer: surface algebraicity is available on the base, and the
remaining global input is Theorem A.
Source: G34 v1.5, Theorem B and Proposition 10.2; g34c_theoremB_of. -/
example (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (hTheoremA : ∀ (B : Over (Spec ↧ℂ)),
      [GrpObj B] → [IsCommMonObj B] → [IsIntegral B.left] →
      [Smooth B.hom] → [IsProjective B.hom] → G34TheoremAStatement B) :
    G34TheoremBStatement A := by
  apply g34c_theoremB_of A hTheoremA
  intro W hW pol hη hRos hPos hDim hThmA
  let Q : g32t_Sixfold := { X := A, W := W, pol := pol }
  have hQ : g32t_PolarizedWeil Q := ⟨hDim, hW, hη, hRos, hPos⟩
  exact cqa_weilClassesAlgebraic Q hQ hThmA
    (fun Y _ _ _ _ _ hY WY hWY =>
      cp_surface_weilClassesAlgebraic Y hY (by norm_num) WY hWY)

end HodgeLean.Foundations.Program
