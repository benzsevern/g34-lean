module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hurwitz.LocalPowerStabilizerDefs
import HodgeLean.Foundations.Library.Hurwitz.LocalPowerStabilizerProofs
import all HodgeLean.Foundations.Library.Hurwitz.LocalPowerStabilizerDefs
import Mathlib.Analysis.Complex.CoveringMap

/-! Implication from an injective local power chart and based access to the
winding description of the marked-sheet stabilizer. -/

public section

noncomputable section

open Set

namespace HodgeLean.Foundations.Library.Hurwitz.LocalPowerStabilizer

/-- An access path to a local power chart identifies the marked stabilizer with
the loops of winding divisible by the chart degree.
Source: Hatcher, Algebraic Topology, §1.3, lifting criterion and change of basepoint. -/
theorem based_local_power_stabilizer
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (hp : IsCoveringMap p) {r : ℝ} (f : C(PuncturedDisc r, X))
    (a : ℝ) (ha : 0 < a) (har : a ≤ r) (n : ℕ) (hn : 0 < n)
    (chart : C(PuncturedDisc 1, E)) (hinj : Function.Injective chart)
    (hchart : ∀ t, p (chart t) = f (scaledPower a ha har n hn t))
    (t : PuncturedDisc 1) {z : PuncturedDisc r} (w : p ⁻¹' {f z})
    (access : Path.Homotopic.Quotient z (scaledPower a ha har n hn t))
    (haccess : (hp.monodromy (access.map f) w).val = chart t)
    (l : Path.Homotopic.Quotient z z) :
    hp.monodromy (l.map f) w = w ↔ (n : ℤ) ∣ winding l :=
  based_local_power_stabilizer_aux hp f a ha har n hn chart hinj hchart t w access haccess l

private def squareModel : C(PuncturedDisc 1, PuncturedDisc 1) :=
  scaledPower 1 one_pos le_rfl 2 (by decide)

private theorem squareModel_covering : IsCoveringMap squareModel := by
  let U : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < 1}
  let sq : ℂ → ℂ := fun z ↦ z ^ 2
  have hpre : U = sq ⁻¹' U := by
    ext z
    change (z ≠ 0 ∧ ‖z‖ < 1) ↔ (z ^ 2 ≠ 0 ∧ ‖z ^ 2‖ < 1)
    rw [norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg z) (by decide : 2 ≠ 0)]
    simp only [ne_eq, pow_eq_zero_iff (by decide : 2 ≠ 0)]
  have hU : U ⊆ ({(0 : ℂ)} : Set ℂ)ᶜ := fun _ hz ↦ hz.1
  have punctured : IsCoveringMapOn sq ({(0 : ℂ)} : Set ℂ)ᶜ :=
    isCoveringMapOn_npow (𝕜 := ℂ) 2 (by norm_num)
  have onDisc : IsCoveringMapOn sq U := IsCoveringMapOn.mono punctured hU
  have restricted : IsCoveringMap (U.restrictPreimage sq) :=
    IsCoveringMapOn.isCoveringMap_restrictPreimage (s := U) onDisc
  have cov := IsCoveringMap.comp_homeomorph restricted (Homeomorph.setCongr hpre)
  convert cov using 1
  funext z
  apply Subtype.ext
  change ((1 : ℝ) : ℂ) * z.val ^ 2 = z.val ^ 2
  simp

private def radialPoint (q : ℝ) (hq : 0 < q) (h₁ : q < 1) :
    C(UnitAddCircle, PuncturedDisc 1) :=
  ⟨fun u ↦ ⟨(q : ℂ) * AddCircle.toCircle u,
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne') (Circle.coe_ne_zero _), by
      simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le, Circle.norm_coe,
        mul_one] using h₁⟩,
    (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)).subtype_mk _⟩

private def rootCircle := radialPoint (1 / 2) (by norm_num) (by norm_num)
private def baseCircle := radialPoint (1 / 4) (by norm_num) (by norm_num)

private theorem angle_baseCircle (u : UnitAddCircle) : angle 1 (baseCircle u) = u := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  change e.symm (direction (baseCircle u)) = u
  apply e.injective
  rw [e.apply_symm_apply]
  apply Subtype.ext
  change ((1 / 4 : ℝ) : ℂ) * (AddCircle.toCircle u : ℂ) /
      (‖((1 / 4 : ℝ) : ℂ) * (AddCircle.toCircle u : ℂ)‖ : ℂ) = (e u : ℂ)
  rw [show (e u : ℂ) = (AddCircle.toCircle u : ℂ) from
    congrArg Subtype.val (AddCircle.homeomorphCircle_apply one_ne_zero u)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
    Circle.norm_coe, mul_one, mul_div_cancel_left₀ _ (by norm_num)]

private theorem square_rootCircle (u : UnitAddCircle) :
    squareModel (rootCircle u) = baseCircle ((2 : ℕ) • u) := by
  apply Subtype.ext
  change ((1 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle u : ℂ)) ^ 2 =
    ((1 / 4 : ℝ) : ℂ) * (AddCircle.toCircle ((2 : ℕ) • u) : ℂ)
  rw [AddCircle.toCircle_nsmul, Circle.coe_pow]
  push_cast
  ring

private def squareLoop (n : ℤ) : Path (baseCircle 0) (baseCircle 0) :=
  (AddCircle.zsmulLoop 1 0 n).map baseCircle.continuous

private def startingRoot : squareModel ⁻¹' {baseCircle 0} :=
  ⟨rootCircle 0, by
    change squareModel (rootCircle 0) = baseCircle 0
    rw [square_rootCircle, nsmul_zero]⟩

private theorem squareLoop_endpoint (n : ℤ) :
    (squareModel_covering.monodromy (.mk (squareLoop n)) startingRoot).val =
      rootCircle (((n : ℝ) / 2 : ℝ) : UnitAddCircle) := by
  let lift : C(unitInterval, PuncturedDisc 1) :=
    rootCircle.comp ⟨fun t ↦ (((n : ℝ) * (t : ℝ) / 2 : ℝ) : UnitAddCircle), by fun_prop⟩
  have hlift : squareModel ∘ lift = squareLoop n := by
    funext t
    change squareModel (rootCircle (((n : ℝ) * (t : ℝ) / 2 : ℝ) : UnitAddCircle)) =
      baseCircle (AddCircle.zsmulLoop 1 0 n t)
    rw [square_rootCircle, ← AddCircle.coe_nsmul, AddCircle.zsmulLoop_apply]
    exact congrArg (fun v : ℝ ↦ baseCircle (v : UnitAddCircle)) (by
      simp only [nsmul_eq_mul, zsmul_eq_mul, Nat.cast_ofNat]
      ring)
  have hstart : lift 0 = rootCircle 0 := by
    change rootCircle (((n : ℝ) * 0 / 2 : ℝ) : UnitAddCircle) = _
    rw [mul_zero, zero_div]
    rfl
  rw [squareModel_covering.monodromy_eq_apply_one hlift hstart]
  change rootCircle (((n : ℝ) * 1 / 2 : ℝ) : UnitAddCircle) = _
  rw [mul_one]

private theorem winding_squareLoop (n : ℤ) : winding (.mk (squareLoop n)) = n := by
  have hpath : (squareLoop n).map (angle 1).continuous =
      (AddCircle.zsmulLoop 1 0 n).cast (angle_baseCircle 0) (angle_baseCircle 0) := by
    ext t
    exact angle_baseCircle (AddCircle.zsmulLoop 1 0 n t)
  unfold winding
  rw [← Path.Homotopic.Quotient.mk_map, hpath]
  have evaluate {u : UnitAddCircle} (hu : u = 0) :
      AddCircle.windingNumber
        (FundamentalGroup.fromPath (.mk ((AddCircle.zsmulLoop 1 0 n).cast hu hu))) = n := by
    subst u
    exact AddCircle.windingNumber_zsmulLoop (p := 1) 0 n
  exact evaluate (angle_baseCircle 0)

-- The identity chart and base map give the normalized square cover.
-- The reflexive access starts at the positive root over 1/4.
example :
    let f := ContinuousMap.id (PuncturedDisc 1)
    let chart := ContinuousMap.id (PuncturedDisc 1)
    let t := rootCircle 0
    let z := baseCircle 0
    let w : squareModel ⁻¹' {f z} := startingRoot
    (squareModel_covering.monodromy (.mk ((Path.refl z).map f.continuous)) w).val = chart t ∧
    (chart t).val = (1 / 2 : ℂ) ∧
    (squareModel_covering.monodromy (.mk ((squareLoop 1).map f.continuous)) w).val.val =
      (-1 / 2 : ℂ) ∧
    (squareModel_covering.monodromy (.mk ((squareLoop 2).map f.continuous)) w).val.val =
      (1 / 2 : ℂ) ∧
    winding (.mk (squareLoop 1)) = 1 ∧ winding (.mk (squareLoop 2)) = 2 := by
  dsimp only
  have mapIdentity {u v : PuncturedDisc 1} (l : Path u v) :
      l.map (ContinuousMap.id (PuncturedDisc 1)).continuous = l := by
    ext
    rfl
  simp only [mapIdentity, ContinuousMap.id_apply]
  refine ⟨?_, ?_, ?_, ?_, winding_squareLoop 1, winding_squareLoop 2⟩
  · exact congrArg Subtype.val (congrFun squareModel_covering.monodromy_refl _)
  · change ((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle (0 : UnitAddCircle) : ℂ) = _
    rw [AddCircle.toCircle_zero, Circle.coe_one, mul_one]
    norm_num
  · rw [squareLoop_endpoint]
    change ((1 / 2 : ℝ) : ℂ) *
      (AddCircle.toCircle (((1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) = _
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp,
      show 2 * Real.pi / 1 * (((1 : ℤ) : ℝ) / 2) = Real.pi by push_cast; ring,
      Complex.exp_pi_mul_I]
    norm_num
  · rw [squareLoop_endpoint]
    rw [show (((2 : ℤ) : ℝ) / 2) = 1 by norm_num, AddCircle.coe_period]
    change ((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle (0 : UnitAddCircle) : ℂ) = _
    rw [AddCircle.toCircle_zero, Circle.coe_one, mul_one]
    norm_num

end HodgeLean.Foundations.Library.Hurwitz.LocalPowerStabilizer
