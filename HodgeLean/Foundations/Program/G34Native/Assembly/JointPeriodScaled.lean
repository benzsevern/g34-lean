module

public import HodgeLean.Foundations.Program.G34Native.Assembly.RetainedMarkNonchoice
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodGraphCoordinates

/-! # The retained period of the scale-`c` joint marking

`jointPeriodScaled hc hcells` is the normalized positive slit period
(`marked_normalized_positive_slit_period`) of the scale-`c` joint retained marking
`G34RetainedMarkNonchoice.jointRetainedMarkScaled hc`, taken with that marking's two laws
(`jointRetainedMarkScaled_quadratic`, and `jointRetainedMarkScaled_polarization` under the premise
`CellsReadsSlitForm jointAppendixCells c`). Its two projections are the Top binders `mapsTo`
(`jointPeriodScaled_mapsTo`) and `filtration_eq` (`jointPeriodScaled_filtration`) at
`retainedMark := jointRetainedMarkScaled hc`.

`period_eq_of_respectsFiltration`: two period maps that respect the filtration for the same
marking agree at every retained point. So the `period` binder is determined by the marking, and
`jointPeriodScaled` does not depend on the choice made inside
`marked_normalized_positive_slit_period` (from `weil_period_F_injective`, the injectivity of
`wtr_toMat`, and the injectivity of `Submodule.map` along an injective linear map).

Parametric in `c` and `hcells`; it does not depend on the FM-0 ruling.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open Set
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.G34JointPeriodScaled

open G34RetainedMarkNonchoice

local notation "Base" => (Fin 17 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Win" => (marked_smoothing_domain retainedSmoothingW)

/-! ### Uniqueness of the period for a fixed marking -/

/-- The coordinates `ℂ^{16} ≅ M₄(ℂ)` are injective.
Source: `wtr_toMat` (`finProdFinEquiv` is a bijection). -/
theorem wtr_toMat_injective (n : ℕ) : Function.Injective (wtr_toMat n) := by
  intro z z' h
  funext k
  have hk := congrFun (congrFun h ((finProdFinEquiv.symm (Fin.cast (sq n) k)).1))
    ((finProdFinEquiv.symm (Fin.cast (sq n) k)).2)
  simp only [wtr_toMat, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply,
    Fin.cast_cast, Fin.cast_eq_self] at hk
  exact hk

set_option maxHeartbeats 400000 in
/-- Two period maps respecting the filtration for the same retained marking agree at every retained
point. Source: uniqueness of graph coordinates, van Geemen, LNM 1594, §§5.7–5.10 (citation not
checked against the text), through `weil_period_F_injective`. -/
theorem period_eq_of_respectsFiltration {seed : wtr_Domain 4}
    {m : G34RetainedPeriodPin.Marking seed} {p p' : Base → Period}
    (hp : G34RetainedPeriodPin.RespectsFiltration m p)
    (hp' : G34RetainedPeriodPin.RespectsFiltration m p') :
    ∀ t : Win, p t = p' t := by
  intro t
  have hmap := (hp t).trans (hp' t).symm
  have hinj : Function.Injective
      ((m t).toLinearMap.baseChange ℂ ∘ₗ
        (weil_period_homologyEquiv 3 1 (by norm_num) seed).toLinearMap) := by
    have hbc : Function.Injective ((m t).toLinearMap.baseChange ℂ) := by
      have he : (m t).toLinearMap.baseChange ℂ =
          ((m t).baseChange ℚ ℂ _ _).toLinearMap := rfl
      rw [he]
      exact ((m t).baseChange ℚ ℂ _ _).injective
    exact hbc.comp (weil_period_homologyEquiv 3 1 (by norm_num) seed).injective
  have hF := Submodule.map_injective_of_injective hinj hmap
  exact wtr_toMat_injective 4
    (weil_period_F_injective _ (weil_period_normalization_ne 3 1 (by norm_num)) hF)

/-! ### The period of the scale-`c` joint marking -/

set_option maxHeartbeats 400000 in
/-- The normalized positive slit period of the scale-`c` joint retained marking, with its two laws.
Source: `marked_normalized_positive_slit_period`, `jointRetainedMarkScaled_quadratic`,
`jointRetainedMarkScaled_polarization`. -/
def jointPeriodScaledPoint {c : ℚ} (hc : c ≠ 0)
    (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c) :=
  marked_normalized_positive_slit_period retainedSmoothingW retainedSmoothingSelector
    G34ActualPins.retainedSeed (jointRetainedMarkScaled hc) (jointRetainedMarkScaled_quadratic hc)
    (jointRetainedMarkScaled_polarization hc hcells)

/-- The retained period map of the scale-`c` joint marking. Source:
`marked_normalized_positive_slit_period` at `jointRetainedMarkScaled hc`. -/
def jointPeriodScaled {c : ℚ} (hc : c ≠ 0)
    (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c) : Base → Period :=
  (jointPeriodScaledPoint hc hcells).val

/-- The binder `mapsTo` for `jointPeriodScaled`.
Source: `marked_normalized_positive_slit_period` (first property). -/
theorem jointPeriodScaled_mapsTo {c : ℚ} (hc : c ≠ 0)
    (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c) :
    MapsTo (jointPeriodScaled hc hcells) (marked_smoothing_domain retainedSmoothingW : Set Base)
      (wtr_Domain 4 : Set Period) :=
  (jointPeriodScaledPoint hc hcells).property.1

/-- The binder `filtration_eq` for `jointPeriodScaled` at `retainedMark := jointRetainedMarkScaled hc`.
Source: `marked_normalized_positive_slit_period` (second property). -/
theorem jointPeriodScaled_filtration {c : ℚ} (hc : c ≠ 0)
    (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c) :
    G34RetainedPeriodPin.RespectsFiltration (jointRetainedMarkScaled hc)
      (jointPeriodScaled hc hcells) :=
  (jointPeriodScaledPoint hc hcells).property.2

/-- `jointPeriodScaled` is the only period map respecting the filtration for
`jointRetainedMarkScaled hc` on the retained window.
Source: `period_eq_of_respectsFiltration`, `jointPeriodScaled_filtration`. -/
theorem jointPeriodScaled_unique {c : ℚ} (hc : c ≠ 0)
    (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c) {p : Base → Period}
    (hp : G34RetainedPeriodPin.RespectsFiltration (jointRetainedMarkScaled hc) p) :
    ∀ t : Win, p t = jointPeriodScaled hc hcells t :=
  period_eq_of_respectsFiltration hp (jointPeriodScaled_filtration hc hcells)

#print axioms wtr_toMat_injective
#print axioms period_eq_of_respectsFiltration
#print axioms jointPeriodScaled
#print axioms jointPeriodScaled_mapsTo
#print axioms jointPeriodScaled_filtration
#print axioms jointPeriodScaled_unique

end HodgeLean.Foundations.Program.G34Native.G34JointPeriodScaled
