module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalTensor
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalMembership
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalCompensator
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalAlgebraic
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section

/-! Final assembly auxiliary proofs. -/
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.Symplectic ComplexConjugate
attribute [local irreducible] cupProductOf algebraicCycleClassSpan WeilClassesAlgebraic weilClassOf
  HodgeLean.Foundations.Program.cqa_weilAt
namespace HodgeLean.Foundations.Program

theorem cqa_matched_coordinates_aux (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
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
        conj c • cq8_crossC A Y 6 2 (HodgeBlocks.sigmaQ (HQ A 6) u) (HodgeBlocks.sigmaQ (HQ Y 2) w) := by
  exact cqa_matched_coordinates_core A Y hA hY WA hWA WY hWY W hW hJA hJY
    hkWA hkWY hkW ξ hξ hξ0

theorem cqa_surface_coordinates_aux (E : Over (Spec ↧ℂ)) [GrpObj E] [IsCommMonObj E]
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
          conj (((1 + cp_zeta) ^ 2) * a) • (HodgeBlocks.sigmaQ (HQ (E ⊗ E) 2) w) := by
  exact cqa_surface_coordinates_core E hE ρ hρ WY hWY hJ hkWY y hy hy0

theorem cqa_projection_tensor_aux (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (t : (ℂ ⊗[ℚ] HQ A 6) ⊗[ℂ] (ℂ ⊗[ℚ] HQ Y 2))
    (y : ℂ ⊗[ℚ] HQ Y 2) :
    (cqa_projection A Y hY).baseChange ℂ
      ((cupProductOf (A ⊗ Y)).cupC rfl
        (TensorProduct.lift (cq8_crossC A Y 6 2) t)
        ((homPullback (snd A Y) 2).baseChange ℂ y)) =
      cq9_contract Y (cqa_integration Y hY).toLinearMap y t := by
  exact cqa_projection_tensor_core A Y hY t y

theorem cqa_class_mem_weil_aux (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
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
    cqa_class A Y hY ξ y ∈ cqa_weilAt A WA hWA 6 hkWA := by
  classical
  by_cases hξ0 : ξ = 0
  · subst ξ
    simp only [cqa_class, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · obtain ⟨u, w, c, hu, hw, hw0, hc, hind, hξC⟩ :=
      cqa_matched_coordinates_core A Y hA hY WA hWA WY hWY W hW hJA hJY
        hkWA hkWY hkW ξ hξ hξ0
    apply (cqa_weilAt_mem_iff A WA hWA 6 hkWA _).mpr
    rw [cqa_class_complexify_tensor A Y hY ξ c u _ w _ hξC y]
    apply cqa_contract_mem_sup Y (cqa_integration Y hY).toLinearMap
      ((1 : ℂ) ⊗ₜ[ℚ] y) w (HodgeBlocks.sigmaQ (HQ Y 2) w) c u
      (HodgeBlocks.sigmaQ (HQ A 6) u) (cqa_line A 6 WA.Vs) (cqa_line A 6 WA.Vsbar) hu
    have hs := cqa_sigma_mem_line A 6 WA.Vs u hu
    rwa [WA.map_Vs_sigmaQ] at hs

theorem cqa_class_mem_algebraic_aux (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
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
    cqa_class A Y hY ξ y ∈ algebraicCycleClassSpan A 3 := by
  have hXY : TopologicalSpace.dim (A ⊗ Y).left = 8 := by rw [cp_product_dim, hA, hY]
  have hAlg := hTheoremA W hW pol hη hRos hPos hXY hDisc
  have hξAlg : ξ ∈ algebraicCycleClassSpan (A ⊗ Y) 4 :=
    ((cqa_weilClassesAlgebraic_iff (A ⊗ Y) W hW 4 hkW).mp hAlg) hξ
  have hcup := cqa_cup_surface_algebraic A Y ξ y hξAlg (hSurface y hy)
  exact cq_span_projection_le A Y hA hY (cqa_integration Y hY) (Submodule.mem_map_of_mem hcup)

theorem cqa_classes_independent_aux (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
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
      cqa_class A (E ⊗ E) hY ξ (homPullback (cq8_surfaceEnd2 E ρ) 2 y)] : Fin 2 → HQ A 6) := by
  obtain ⟨u, w, c, hu, hw, hw0, hc, hind, hξC⟩ :=
    cqa_matched_coordinates_aux A (E ⊗ E) hA hY WA hWA WY hWY W hW hJA hJY
      hkWA hkWY hkW ξ hξ hξ0
  obtain ⟨w', a, hw', hw'0, ha, hyC, hyTw⟩ :=
    cqa_surface_coordinates_core E hE ρ hρ WY hWY hJ hkWY y hy hy0
  obtain ⟨t, ht0, ht⟩ := cqa_surface_line_multiple (E ⊗ E) hY WY w w' hw hw' hw0 hw'0
  have hyC' : (1 : ℂ) ⊗ₜ[ℚ] y = (a * t) • w +
      conj (a * t) • HodgeBlocks.sigmaQ (HQ (E ⊗ E) 2) w := by
    simpa only [← ht, map_smulₛₗ, map_mul, mul_smul] using hyC
  have hyTw' : (1 : ℂ) ⊗ₜ[ℚ] homPullback (cq8_surfaceEnd2 E ρ) 2 y =
      (((1 + cp_zeta) ^ 2) * (a * t)) • w +
      conj (((1 + cp_zeta) ^ 2) * (a * t)) • HodgeBlocks.sigmaQ (HQ (E ⊗ E) 2) w := by
    simpa only [← ht, map_smulₛₗ, map_mul, mul_smul, mul_assoc] using hyTw
  exact cqa_classes_independent_of_coordinates A (E ⊗ E) hY WY hWY ξ y
    (homPullback (cq8_surfaceEnd2 E ρ) 2 y) u w c (a * t)
    hξC hyC' hyTw' hw hw0 hind hc (mul_ne_zero ha ht0)

theorem cqa_weilClassesAlgebraic_aux (Q : g32t_Sixfold) (hQ : g32t_PolarizedWeil Q)
    (hTheoremA : ∀ (B : Over (Spec ↧ℂ)),
      [GrpObj B] → [IsCommMonObj B] → [IsIntegral B.left] →
      [Smooth B.hom] → [IsProjective B.hom] → G34TheoremAStatement B)
    (hSurface : ∀ (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (hY : TopologicalSpace.dim Y.left = 2)
      (WY : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hWY : letI := (finiteBetti_abelian Y).finite 1; WY.IsWeilType), WeilClassesAlgebraic (finiteBetti_abelian Y) (spec_bettiDeRhamIso_abelian Y)
      (hodgeDecomposition_of_abelian Y) (torusCohomology_cupProductOf Y) WY hWY) :
    WeilClassesAlgebraic (finiteBetti_abelian Q.X) (spec_bettiDeRhamIso_abelian Q.X)
      (hodgeDecomposition_of_abelian Q.X) (torusCohomology_cupProductOf Q.X) Q.W hQ.isWeilType := by
  classical
  letI := (finiteBetti_abelian Q.X).finite 1
  obtain ⟨t, ht, hDiscA⟩ := cq_sixfold_negative_class Q hQ
  obtain ⟨m, hm, hNorm, hNormProd⟩ := g34c_split_class t ht
  obtain ⟨E, G, hI, ρ, hS, hP, hE, hM, hρ, -⟩ := cp_exists_cm_curve
  letI := G
  letI := hI
  letI := hS
  letI := hP
  letI := hM
  letI : IsCommMonObj E := isCommMonObj_of_complexSelfProductIntegral E
    (complexSelfProductIntegral_of_isIntegral E)
  let Y := E ⊗ E
  letI := (finiteBetti_abelian Y).finite 1
  letI := (finiteBetti_abelian (Q.X ⊗ Y)).finite 1
  have hY : TopologicalSpace.dim Y.left = 2 := by
    change TopologicalSpace.dim (E ⊗ E).left = 2
    rw [cp_product_dim, hE]
  have hXY : TopologicalSpace.dim (Q.X ⊗ Y).left = 8 := by
    rw [cp_product_dim, hQ.dim_eq, hY]
  let WY := cp_weilAction Y (cp_conjAut E ρ)
    (cp_weilOperator_sq Y (cp_conjAut E ρ) (cp_conjAut_relation E ρ hρ))
  have hJ : WY.J = cp_weilOperator Y (cp_conjAut E ρ) := rfl
  have hWY : WY.IsWeilType := cp_cm_surface_weilType E ρ hρ WY hJ
  obtain ⟨polE, hηE, hPosE⟩ := cq_curve_polarization E hE
  let polY := cp_productPol E E polE ((m : ℚ) • polE)
  obtain ⟨hηY, hRY, hPosY, hDiscY⟩ :=
    cp_cm_surface_polarization E hE ρ hρ polE hηE hPosE m hm WY hJ
  obtain ⟨W, hJA, hJY⟩ := cp_product_weilAction Q.X Y Q.W WY
  have hW := cp_product_weilType Q.X Y Q.W hQ.isWeilType WY hWY W hJA hJY
  let pol := cp_productPol Q.X Y Q.pol polY
  obtain ⟨hη, hR, hPos, hDisc⟩ := cp_product_polarization Q.X Y Q.W Q.pol
    hQ.nondegenerate hQ.rosati hQ.positive WY polY hηY hRY hPosY W hJA hJY
  have hSplit : weilDatumClass (finiteBetti_abelian (Q.X ⊗ Y))
      (spec_bettiDeRhamIso_abelian (Q.X ⊗ Y)) (hodgeDecomposition_of_abelian (Q.X ⊗ Y))
      (torusCohomology_cupProductOf (Q.X ⊗ Y)) W hη hR = 1 := by
    rw [hDisc]
    change g32t_disc hQ * _ = 1
    rw [hDiscA, hDiscY]
    exact cqa_compensating_class t (-(m : ℚ)) (ne_of_lt ht)
      (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')) hNormProd
  have hkA : 2 * Module.finrank ℂ
      ↥(Q.W.Vs ⊓ (abelianWeightOneHodgeStructure Q.X).H (1, 0)) = 6 := by
    exact (two_mul_finrank_vs_inf_h10_eq (finiteBetti_abelian Q.X)
      (spec_bettiDeRhamIso_abelian Q.X) (hodgeDecomposition_of_abelian Q.X)
      (torusCohomology_cupProductOf Q.X) (by norm_num : (0 : ℚ) < 3) Q.W hQ.isWeilType).trans hQ.dim_eq
  have hkY : 2 * Module.finrank ℂ
      ↥(WY.Vs ⊓ (abelianWeightOneHodgeStructure Y).H (1, 0)) = 2 := by
    exact (two_mul_finrank_vs_inf_h10_eq (finiteBetti_abelian Y)
      (spec_bettiDeRhamIso_abelian Y) (hodgeDecomposition_of_abelian Y)
      (torusCohomology_cupProductOf Y) (by norm_num : (0 : ℚ) < 3) WY hWY).trans hY
  have hkW : 2 * Module.finrank ℂ
      ↥(W.Vs ⊓ (abelianWeightOneHodgeStructure (Q.X ⊗ Y)).H (1, 0)) = 8 := by
    exact (two_mul_finrank_vs_inf_h10_eq (finiteBetti_abelian (Q.X ⊗ Y))
      (spec_bettiDeRhamIso_abelian (Q.X ⊗ Y)) (hodgeDecomposition_of_abelian (Q.X ⊗ Y))
      (torusCohomology_cupProductOf (Q.X ⊗ Y)) (by norm_num : (0 : ℚ) < 3) W hW).trans hXY
  have hSurfaceY : ∀ z ∈ cqa_weilAt Y WY hWY 2 hkY, z ∈ algebraicCycleClassSpan Y 1 :=
    (cqa_weilClassesAlgebraic_iff Y WY hWY 1 hkY).mp (hSurface Y hY WY hWY)
  obtain ⟨ξ, hξ, hξ0⟩ := cqa_weilAt_exists_ne_zero (Q.X ⊗ Y) W hW 8 hkW (by rw [hXY]; norm_num)
  obtain ⟨y, hy, hy0⟩ := cqa_weilAt_exists_ne_zero Y WY hWY 2 hkY (by rw [hY]; norm_num)
  have hy1 := cqa_surfaceEnd2_weilAt E hE ρ hρ WY hJ hWY hkY y hy
  let v : Fin 2 → HQ Q.X 6 := ![cqa_class Q.X Y hY ξ y,
    cqa_class Q.X Y hY ξ (homPullback (cq8_surfaceEnd2 E ρ) 2 y)]
  have hv : ∀ i, v i ∈ cqa_weilAt Q.X Q.W hQ.isWeilType 6 hkA := by
    intro i
    fin_cases i
    · exact cqa_class_mem_weil_aux Q.X Y hQ.dim_eq hY Q.W hQ.isWeilType WY hWY W hW
        hJA hJY hkA hkY hkW ξ hξ y hy
    · exact cqa_class_mem_weil_aux Q.X Y hQ.dim_eq hY Q.W hQ.isWeilType WY hWY W hW
        hJA hJY hkA hkY hkW ξ hξ _ hy1
  have hvalg : ∀ i, v i ∈ algebraicCycleClassSpan Q.X 3 := by
    intro i
    fin_cases i
    · exact cqa_class_mem_algebraic_aux Q.X Y hQ.dim_eq hY Q.W hQ.isWeilType WY hWY W hW
        hJA hJY hkA hkY hkW pol hη hR hPos hSplit (hTheoremA (Q.X ⊗ Y)) hSurfaceY ξ hξ y hy
    · exact cqa_class_mem_algebraic_aux Q.X Y hQ.dim_eq hY Q.W hQ.isWeilType WY hWY W hW
        hJA hJY hkA hkY hkW pol hη hR hPos hSplit (hTheoremA (Q.X ⊗ Y)) hSurfaceY ξ hξ _ hy1
  have hind : LinearIndependent ℚ v := cqa_classes_independent_aux Q.X E hE ρ hρ
    hQ.dim_eq hY Q.W hQ.isWeilType WY hWY W hW hJA hJY hkA hkY hkW hJ ξ hξ hξ0 y hy hy0
  apply (cqa_weilClassesAlgebraic_iff Q.X Q.W hQ.isWeilType 3 hkA).mpr
  exact cqa_span_le_of_rank_two _ _
    (cqa_weilAt_finrank Q.X Q.W hQ.isWeilType 6 hkA (by rw [hQ.dim_eq]; norm_num)) v hv hvalg hind

end HodgeLean.Foundations.Program
