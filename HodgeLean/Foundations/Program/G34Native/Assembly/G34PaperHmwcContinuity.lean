module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityFlatTransportedSignsProofs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityProofs

/-! # Continuity suppliers for the two HMWC cores

Implication from the existing cover data to period, level and symmetric line continuity.
The scope is the clopen loci in rows 1 and 6. Existence of the comparison cover and its
origin matches remains a separate geometric input. -/

@[expose] public section

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity

/-- A1. The pointed comparison preserves the ordinary fibre group law and the framed multiplication.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 371.
-/
theorem pointedCover_multiplication : PointedCoverMultiplication :=
  G34PaperHmwcContinuityProofs.pointedCover_multiplication_aux

/-- A2. The framed line and ordered sections come from the same local universal affine family.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 371.
-/
theorem exists_classifiedAffineFamily : ClassifiedAffineFamilies :=
  G34PaperHmwcContinuityProofs.exists_classifiedAffineFamily_aux

/-- A3. A pointed comparison has a normalized group product carrying the integral periods.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 369.
-/
theorem exists_normalizedMarkedProduct : NormalizedMarkedProducts :=
  G34PaperHmwcContinuityProofs.exists_normalizedMarkedProduct_aux

/-- A4. The actual level sections have locally constant coordinates in the fixed origin torsion subgroup.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 369.
-/
theorem levelCoordinates_isLocallyConstant : LocallyConstantLevelCoordinates :=
  G34PaperHmwcContinuityProofs.levelCoordinates_isLocallyConstant_aux

/-- A5. The rational comparison identifies the integral period loops and the prescribed level coordinate.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
theorem prescribedLevelCoordinates_of_comparison : PrescribedLevelCoordinates :=
  G34PaperHmwcContinuityProofs.prescribedLevelCoordinates_of_comparison_aux

/-- B1. Chern evaluation for the actual transported universal line is locally constant on the marked periods.
Source: G34 v1.5, §2 `def:weiltype`, TeX 139–141 and §2.1 `subsec:moduli`, TeX 149–150, and §6,
proof of `lem:locus`, TeX line 359 and proof of thm:transfer, TeX line 369.
-/
theorem transportedChernPairing_isLocallyConstant : FlatTransportedChernPairing :=
  G34PaperHmwcContinuityProofs.transportedChernPairing_isLocallyConstant_aux

/-- B2. The hyperplane pullback has the graph Riemann form with its tensor cube factor.
Source: G34 v1.5, §2 `def:weiltype`, TeX 139–141 and §2.1 `subsec:moduli`, TeX 149–150, and §6,
proof of thm:transfer, TeX line 371.
-/
theorem graphCubicLine_chernPairing : CubicChernPairing :=
  G34PaperHmwcContinuityProofs.graphCubicLine_chernPairing_aux

/-- B3a.1. Fibrewise symmetry gives a symmetric closed affine restriction.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 369.
-/
theorem exists_symmetricRestriction : SymmetricRestrictions :=
  G34PaperHmwcContinuityProofs.exists_symmetricRestriction_aux

/-- B3a.2. The symmetric restriction carries a normalized relative inversion.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 369.
-/
theorem normalizedInversion_of_symmetricRestriction : RestrictedNormalizedInversions :=
  G34PaperHmwcContinuityProofs.normalizedInversion_of_symmetricRestriction_aux

/-- B3a. The lifted chart factors through a closed affine restriction with a normalized relative inversion.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 369.
-/
theorem exists_normalizedSymmetricFamily : NormalizedSymmetricFamilies := by
  intro n hn C U D hs
  obtain ⟨R⟩ := exists_symmetricRestriction C D hs
  obtain ⟨N⟩ := normalizedInversion_of_symmetricRestriction R
  exact ⟨⟨R.family, R.quotient, R.surjective, R.base_eq, R.chart_eq, R.lift_eq, R.pullback, N⟩⟩

/-- B3b.1. The relative kernel is finite étale and carries the regular normalized action.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
theorem exists_halfPeriodKernelAction : HalfPeriodKernelActions :=
  G34PaperHmwcContinuityProofs.exists_halfPeriodKernelAction_aux

/-- B3b.2. The transported graph half-periods lift continuously to the relative kernel.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
theorem exists_markedHalfPeriodLifts : ContinuousMarkedHalfPeriodLifts :=
  G34PaperHmwcContinuityProofs.exists_markedHalfPeriodLifts_aux

/-- B3b. The multiplication-by-two kernel of the symmetric affine family carries the regular action and marked lifts.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
theorem exists_finiteEtaleHalfPeriodAction : FiniteEtaleHalfPeriodActions := by
  intro n hn C P hp hP U D E
  obtain ⟨K⟩ := exists_halfPeriodKernelAction E
  obtain ⟨M⟩ := exists_markedHalfPeriodLifts C P hp hP E
  exact ⟨⟨K.finite, K.etale, K.fixed, K.action, K.action_eq, K.squares,
    M.lift, M.lift_over, M.identifies⟩⟩

/-- B4. The marked Chern pairing and normalized signs determine exact cubic-line agreement.
Source: G34 v1.5, §2 `def:weiltype`, TeX 139–141 and §2.1 `subsec:moduli`, TeX 149–150, and §6,
proof of thm:transfer, TeX lines 369–371.
-/
theorem framedCubicAt_iff_chernPairing_and_signs : CubicAgreementCriterion :=
  G34PaperHmwcContinuityProofs.framedCubicAt_iff_chernPairing_and_signs_aux

/-- B6a.1. The actual hyperplane pullback carries normalized algebraic inversion.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
theorem graphCubicLine_normalizedInversion : CubicNormalizedInversions :=
  G34PaperHmwcContinuityProofs.graphCubicLine_normalizedInversion_aux

/-- B6a.2. The normalized inversion has the stated values in the cubic graph gauge.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
theorem graphCubicLine_graphSignValues : CubicGraphSignValues :=
  G34PaperHmwcContinuityProofs.graphCubicLine_graphSignValues_aux

/-- B6a. The chart line has normalized inversion, with the cubic graph factor at each negative half-period as its sign.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
theorem graphCubicLine_halfPeriodActions : CubicHalfPeriodActions := by
  intro m
  obtain ⟨N⟩ := graphCubicLine_normalizedInversion m
  exact ⟨N, graphCubicLine_graphSignValues m N⟩

/-- B6b. Evaluating the cubic graph factor at negative half-periods gives the same function on every fibre.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
theorem graphCubicSigns_isLocallyConstant : FlatCubicSigns :=
  G34PaperHmwcContinuityProofs.graphCubicSigns_isLocallyConstant_aux

#print axioms pointedCover_multiplication
#print axioms exists_classifiedAffineFamily
#print axioms exists_normalizedMarkedProduct
#print axioms levelCoordinates_isLocallyConstant
#print axioms prescribedLevelCoordinates_of_comparison
#print axioms transportedChernPairing_isLocallyConstant
#print axioms graphCubicLine_chernPairing
#print axioms exists_symmetricRestriction
#print axioms normalizedInversion_of_symmetricRestriction
#print axioms exists_normalizedSymmetricFamily
#print axioms exists_halfPeriodKernelAction
#print axioms exists_markedHalfPeriodLifts
#print axioms exists_finiteEtaleHalfPeriodAction
#print axioms framedCubicAt_iff_chernPairing_and_signs
#print axioms graphCubicLine_normalizedInversion
#print axioms graphCubicLine_graphSignValues
#print axioms graphCubicLine_halfPeriodActions
#print axioms graphCubicSigns_isLocallyConstant

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity
