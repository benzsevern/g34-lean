module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawRelativeConeCycle
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ConcreteConeLiftClass
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawRelativeBoundary

public section

noncomputable section
open CategoryTheory CochainComplex AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The fixed raw degree-one boundary is the actual relative class of the differential of any ambient lift, with positive sign.
Source: Bredon, Sheaf Theory, III.1; rawRelativeCone_cycle and restrictionCone_cycle_lift_class. -/
theorem rawOneRelativeBoundary_of_lift (T : TopCat.{0}) {U V : Opens T} (i : U ⟶ V)
    (b : (openRawSingularCochainComplex ℚ T V).X 1)
    (z : (openRawSingularCochainComplex ℚ T U).cycles 1)
    (cr : (RelativeCochainComplex ℚ (openInclusionPair T i)).cycles 2)
    (hb : (openRawSingularRestriction ℚ T i).f 1 b =
      (openRawSingularCochainComplex ℚ T U).iCycles 1 z)
    (hd : (openRawSingularCochainComplex ℚ T V).d 1 2 b =
      (HomologicalComplex.linearDualMap (relativeChainProjection ℚ (openInclusionPair T i))).f 2
        ((RelativeCochainComplex ℚ (openInclusionPair T i)).iCycles 2 cr)) :
    rawOneRelativeBoundary T i ((openRawSingularCochainComplex ℚ T U).homologyπ 1 z) =
      (RelativeCochainComplex ℚ (openInclusionPair T i)).homologyπ 2 cr := by
  let A := openRawSingularCochainComplex ℚ T V
  let B := openRawSingularCochainComplex ℚ T U
  let φ := HomologicalComplex.extendMap (openRawSingularRestriction ℚ T i)
    ComplexShape.embeddingUpNat
  let AI := A.extend ComplexShape.embeddingUpNat
  let BI := B.extend ComplexShape.embeddingUpNat
  let C := mappingCone φ
  let bI := (A.extendXIso ComplexShape.embeddingUpNat (rfl : (1 : ℤ) = 1)).inv b
  let zc := (B.extendCyclesIso ComplexShape.embeddingUpNat (rfl : (1 : ℤ) = 1)).inv z
  let zI := BI.iCycles 1 zc
  let w := AI.d 1 2 bI
  have hzi : zI = (B.extendXIso ComplexShape.embeddingUpNat (rfl : (1 : ℤ) = 1)).inv
      (B.iCycles 1 z) := by
    exact ConcreteCategory.congr_hom (B.extendCyclesIso_inv_iCycles
      ComplexShape.embeddingUpNat (rfl : (1 : ℤ) = 1)) z
  have hbI : φ.f 1 bI = zI := by
    rw [hzi]
    dsimp only [φ, bI]
    rw [HomologicalComplex.extendMap_f _ _ (rfl : (1 : ℤ) = 1)]
    simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
    have he := ConcreteCategory.congr_hom
      (A.extendXIso ComplexShape.embeddingUpNat (rfl : (1 : ℤ) = 1)).inv_hom_id b
    change (A.extendXIso ComplexShape.embeddingUpNat (rfl : (1 : ℤ) = 1)).hom
      ((A.extendXIso ComplexShape.embeddingUpNat (rfl : (1 : ℤ) = 1)).inv b) = b at he
    change (B.extendXIso ComplexShape.embeddingUpNat (rfl : (1 : ℤ) = 1)).inv
      ((openRawSingularRestriction ℚ T i).f 1
        ((A.extendXIso ComplexShape.embeddingUpNat (rfl : (1 : ℤ) = 1)).hom
          ((A.extendXIso ComplexShape.embeddingUpNat (rfl : (1 : ℤ) = 1)).inv b))) = _
    rw [he]
    exact congrArg ((B.extendXIso ComplexShape.embeddingUpNat (rfl : (1 : ℤ) = 1)).inv) hb
  have hzI : BI.d 1 2 zI = 0 := by
    change BI.d 1 2 (BI.iCycles 1 zc) = 0
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  have hw : φ.f 2 w = 0 := by
    change φ.f 2 (AI.d 1 2 bI) = 0
    rw [← ConcreteCategory.comp_apply, ← φ.comm, ConcreteCategory.comp_apply, hbI, hzI]
  have hwd : AI.d 2 3 w = 0 := by
    change AI.d 2 3 (AI.d 1 2 bI) = 0
    rw [← ConcreteCategory.comp_apply, AI.d_comp_d]
    rfl
  obtain ⟨x, hx⟩ := HodgeLean.RealDefs.ab_exists_cycles (K := C) (i := 1)
    ((mappingCone.inl φ).v 2 1 rfl w) (by
      have h := ConcreteCategory.congr_hom (mappingCone.inl_v_d φ 2 1 3 rfl rfl) w
      refine h.trans ?_
      change (mappingCone.inr φ).f 2 (φ.f 2 w) -
        (mappingCone.inl φ).v 3 2 rfl (AI.d 2 3 w) = 0
      rw [hw, hwd, map_zero, map_zero, sub_self])
  let y := HomologicalComplex.cyclesMap (mappingCone.inr φ) 1 zc
  have hy : C.iCycles 1 y = (mappingCone.inr φ).f 1 zI :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (mappingCone.inr φ) 1) zc
  have hxy := restrictionCone_cycle_lift_class φ 1 bI zI w hbI rfl x y hx hy
  have hwE : w = (A.extendXIso ComplexShape.embeddingUpNat (rfl : (2 : ℤ) = 2)).inv
      (A.d 1 2 b) := by
    dsimp only [w, bI]
    rw [A.extend_d_eq ComplexShape.embeddingUpNat (rfl : (1 : ℤ) = 1)
      (rfl : (2 : ℤ) = 2)]
    simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  have hxR := rawRelativeCone_cycle T 2 i (A.d 1 2 b) x
    (hx.trans (congrArg ((mappingCone.inl φ).v 2 1 rfl) hwE)) cr hd.symm
  have he := ConcreteCategory.congr_hom (B.homologyπ_extendHomologyIso_inv
    ComplexShape.embeddingUpNat (rfl : (1 : ℤ) = 1)) z
  have hm := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (mappingCone.inr φ) 1) zc
  change (openRawSingularRestrictionConeCohomologyEquivRelative ℚ T i 2)
    (HomologicalComplex.homologyMap (mappingCone.inr φ) 1
      ((B.extendHomologyIso ComplexShape.embeddingUpNat (rfl : (1 : ℤ) = 1)).inv
        (B.homologyπ 1 z))) = _
  simp only [ConcreteCategory.comp_apply] at he hm
  rw [he, hm, ← hxy]
  exact hxR

#print axioms rawOneRelativeBoundary_of_lift
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
