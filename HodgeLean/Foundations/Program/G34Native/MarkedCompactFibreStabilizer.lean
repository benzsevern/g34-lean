module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreVertical
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreStabilizerProofs
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! Implication from the printed endpoint comparison to based vertical
stabilizer agreement. -/

public section

noncomputable section

open Set HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.MarkedCompactFibreProofs

open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre sheetSubgroup)

/-- Compare the two vertical stabilizers at endpoints of the same access path.
Source: `printed_fibre_path_endpoints_eq_iff` applied to the access path and its extension. -/
theorem printed_global_vertical_stabilizer
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : boundary_punctured 17)
    {s : (centreCover b).puncturedBase}
    (w : MarkedFullBaseGlobalSheet.projection ⁻¹' {includeCentre b s})
    (p : Path.Homotopic.Quotient (centreInfinity b) s)
    (hp : PathSubgroupCover.sheet sheetSubgroup
      ((infinityPath b).trans (p.map (includeCentre b))) = w.val)
    (l : Path.Homotopic.Quotient s s) :
    let C := (centreCover b).puncturedMap_isQuotientCoveringMap.isCoveringMap
    let v := C.monodromy p (Classical.choose (h b))
    C.monodromy l v = v ↔ hcover.monodromy (l.map (includeCentre b)) w = w :=
  printed_global_vertical_stabilizer_aux hcover h b w p hp l

private def circleProjection (d : ℕ) : C(UnitAddCircle, UnitAddCircle) :=
  ⟨fun x ↦ d • x, continuous_id.nsmul d⟩

private theorem circleProjection_covering (d : ℕ) [NeZero d] :
    IsCoveringMap (circleProjection d) :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) d).isCoveringMap

private def circleTurn (n : ℤ) : Path.Homotopic.Quotient (0 : UnitAddCircle) 0 :=
  .mk (AddCircle.zsmulLoop 1 0 n)

private def mapCircleLoop (l : Path.Homotopic.Quotient (0 : UnitAddCircle) 0) :
    Path.Homotopic.Quotient (0 : UnitAddCircle) 0 :=
  (l.map (circleProjection 2)).cast (nsmul_zero 2).symm (nsmul_zero 2).symm

private theorem circleTurn_double (n : ℤ) :
    mapCircleLoop (circleTurn n) = circleTurn (2 * n) := by
  let mapped := ((AddCircle.zsmulLoop 1 0 n).map (circleProjection 2).continuous).cast
    (show (0 : UnitAddCircle) = circleProjection 2 0 from (nsmul_zero 2).symm)
    (show (0 : UnitAddCircle) = circleProjection 2 0 from (nsmul_zero 2).symm)
  change Path.Homotopic.Quotient.mk mapped =
    Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 (2 * n))
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  change (2 : ℕ) • AddCircle.zsmulLoop 1 0 n t = AddCircle.zsmulLoop 1 0 (2 * n) t
  change (2 : ℕ) • ((n • ((t : ℝ) * 1) + 0 : ℝ) : UnitAddCircle) =
    (((2 * n) • ((t : ℝ) * 1) + 0 : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_nsmul]
  apply congrArg (fun x : ℝ ↦ (x : UnitAddCircle))
  simp only [nsmul_eq_mul, zsmul_eq_mul, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat]
  ring

private theorem circleTurn_endpoint (d : ℕ) [NeZero d] (a : ℝ)
    (w : circleProjection d ⁻¹' {(0 : UnitAddCircle)}) (hw : w.val = (a : UnitAddCircle))
    (n : ℤ) :
    ((circleProjection_covering d).monodromy (circleTurn n) w).val =
      ((a + (n : ℝ) / d : ℝ) : UnitAddCircle) := by
  let lift : C(unitInterval, UnitAddCircle) :=
    ⟨fun t ↦ ((a + (n : ℝ) * (t : ℝ) / d : ℝ) : UnitAddCircle), by fun_prop⟩
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hlift : circleProjection d ∘ lift = AddCircle.zsmulLoop 1 0 n := by
    funext t
    change d • ((a + (n : ℝ) * (t : ℝ) / d : ℝ) : UnitAddCircle) = _
    rw [AddCircle.coe_add, nsmul_add, ← hw]
    have hzero : d • w.val = 0 := w.property
    rw [hzero, zero_add, ← AddCircle.coe_nsmul, AddCircle.zsmulLoop_apply]
    apply congrArg (fun x : ℝ ↦ (x : UnitAddCircle))
    simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one, add_zero]
    field_simp
  have hstart : lift 0 = w.val := by
    change ((a + (n : ℝ) * 0 / d : ℝ) : UnitAddCircle) = _
    rw [mul_zero, zero_div, add_zero, hw]
  rw [circleTurn, (circleProjection_covering d).monodromy_eq_apply_one hlift hstart]
  change ((a + (n : ℝ) * 1 / d : ℝ) : UnitAddCircle) = _
  rw [mul_one]

private def circleOrigin (d : ℕ) : circleProjection d ⁻¹' {(0 : UnitAddCircle)} :=
  ⟨0, nsmul_zero d⟩

private def quarterSheet : circleProjection 4 ⁻¹' {(0 : UnitAddCircle)} :=
  ⟨((1 / 4 : ℝ) : UnitAddCircle), by
    change (4 : ℕ) • ((1 / 4 : ℝ) : UnitAddCircle) = 0
    rw [← AddCircle.coe_nsmul, show (4 : ℕ) • (1 / 4 : ℝ) = 1 by norm_num [nsmul_eq_mul]]
    exact AddCircle.coe_period (p := (1 : ℝ))⟩

private theorem circleTurn_fromOrigin (d : ℕ) [NeZero d] (n : ℤ) :
    ((circleProjection_covering d).monodromy (circleTurn n) (circleOrigin d)).val =
      (((n : ℝ) / d : ℝ) : UnitAddCircle) := by
  simpa only [zero_add] using circleTurn_endpoint d 0 (circleOrigin d) rfl n

-- The degree-four global cover is tested along a base map of degree two.
-- A positive access turn selects the half-turn sheet on both covers.
example :
    let C := circleProjection_covering 2
    let G := circleProjection_covering 4
    let access := circleTurn 1
    let v := C.monodromy access (circleOrigin 2)
    let w := G.monodromy (mapCircleLoop access) (circleOrigin 4)
    let half : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
    v.val = half ∧ w.val = half ∧
    (C.monodromy (circleTurn 1) v).val = 0 ∧
    (G.monodromy (mapCircleLoop (circleTurn 1)) w).val = 0 ∧
    (C.monodromy (circleTurn 2) v).val = half ∧
    (G.monodromy (mapCircleLoop (circleTurn 2)) w).val = half ∧
    (G.monodromy (mapCircleLoop (circleTurn 1)) quarterSheet).val =
      ((3 / 4 : ℝ) : UnitAddCircle) ∧
    (G.monodromy (mapCircleLoop (circleTurn 2)) quarterSheet).val =
      quarterSheet.val ∧
    ∀ l : Path.Homotopic.Quotient (0 : UnitAddCircle) 0,
      (G.monodromy (mapCircleLoop l) w).val ≠ quarterSheet.val := by
  dsimp only
  simp only [circleTurn_double]
  have printedAccess : ((circleProjection_covering 2).monodromy
      (circleTurn 1) (circleOrigin 2)).val = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [circleTurn_fromOrigin]
    exact congrArg (fun x : ℝ ↦ (x : UnitAddCircle)) (by norm_num)
  have globalAccess : ((circleProjection_covering 4).monodromy
      (circleTurn (2 * 1)) (circleOrigin 4)).val = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [circleTurn_fromOrigin]
    exact congrArg (fun x : ℝ ↦ (x : UnitAddCircle)) (by norm_num)
  refine ⟨printedAccess, globalAccess, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [circleTurn_endpoint 2 (1 / 2) _ printedAccess,
      show (1 / 2 : ℝ) + ((1 : ℤ) : ℝ) / (2 : ℕ) = 1 by norm_num]
    exact AddCircle.coe_period (p := (1 : ℝ))
  · rw [circleTurn_endpoint 4 (1 / 2) _ globalAccess,
      show (1 / 2 : ℝ) + ((2 * 1 : ℤ) : ℝ) / (4 : ℕ) = 1 by norm_num]
    exact AddCircle.coe_period (p := (1 : ℝ))
  · rw [circleTurn_endpoint 2 (1 / 2) _ printedAccess,
      show (((2 : ℤ) : ℝ) / (2 : ℕ)) = 1 by norm_num, AddCircle.coe_add_period]
  · rw [circleTurn_endpoint 4 (1 / 2) _ globalAccess,
      show (((2 * 2 : ℤ) : ℝ) / (4 : ℕ)) = 1 by norm_num, AddCircle.coe_add_period]
  · rw [circleTurn_endpoint 4 (1 / 4) _ rfl]
    exact congrArg (fun x : ℝ ↦ (x : UnitAddCircle)) (by norm_num)
  · rw [circleTurn_endpoint 4 (1 / 4) _ rfl,
      show (((2 * 2 : ℤ) : ℝ) / (4 : ℕ)) = 1 by norm_num, AddCircle.coe_add_period]
    rfl
  · intro l
    let n := AddCircle.windingNumber (FundamentalGroup.fromPath l)
    have hl : l = circleTurn n := by
      have h : FundamentalGroup.fromPath l = FundamentalGroup.fromPath (circleTurn n) := by
        apply (AddCircle.windingNumberIso (0 : UnitAddCircle)).injective
        change n = AddCircle.windingNumber (FundamentalGroup.fromPath (circleTurn n))
        exact (AddCircle.windingNumber_zsmulLoop (p := 1) 0 n).symm
      exact congrArg FundamentalGroup.toPath h
    rw [hl, circleTurn_double, circleTurn_endpoint 4 (1 / 2) _ globalAccess]
    intro eqQuarter
    have he := congrArg (fun x : UnitAddCircle ↦ (2 : ℕ) • x) eqQuarter
    change (2 : ℕ) • (((1 / 2 : ℝ) + ((2 * n : ℤ) : ℝ) / (4 : ℕ) : ℝ) :
      UnitAddCircle) = (2 : ℕ) • ((1 / 4 : ℝ) : UnitAddCircle) at he
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul,
      show (2 : ℕ) • ((1 / 2 : ℝ) + ((2 * n : ℤ) : ℝ) / (4 : ℕ)) = (n + 1 : ℤ) • (1 : ℝ) by
        simp only [nsmul_eq_mul, zsmul_eq_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_one]
        ring,
      show (2 : ℕ) • (1 / 4 : ℝ) = 1 / 2 by norm_num [nsmul_eq_mul],
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero] at he
    have hhalf := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
      (show (1 / 2 : ℝ) ∈ Ico 0 1 by norm_num [mem_Ico])).mp he.symm
    norm_num at hhalf

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.MarkedCompactFibreProofs
