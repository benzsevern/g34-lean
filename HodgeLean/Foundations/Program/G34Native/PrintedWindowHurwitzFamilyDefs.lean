module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PrintedWindowHolomorphicFamilyDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseChartDefs
public import HodgeLean.Foundations.Program.HurwitzFamilyAtlasDefs

@[expose] public section

noncomputable section

open scoped Manifold ContDiff
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas

namespace HodgeLean.Foundations.Program.G34Native.PrintedWindowHurwitzFamily

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily
  printedCommonWindow)
open MarkedFullBaseGlobalSheet (centreCover)
open PrintedWindowHolomorphicFamily (windowTotal windowProjection windowFibre)

/-- The twenty printed branch positions as a polynomial map on all of `ℂ ^ 17`: the formula of
`MarkedFullBaseChart.position`, read for every `u : Fin 17 → ℂ` and not only on the punctured base.
Source: `MarkedFullBaseChart.position` (`MarkedFullBaseChartDefs.lean`); weil-qsqrt3 v1.5,
Lemma 8.2 and Appendix A (plumbing coordinates). -/
def positionPoly (u : Fin 17 → ℂ) (j : Fin 20) : ℂ :=
  MarkedPlumbingAtlasDefs.plumbingPosition
    (fun k ↦ ((markedRootPlumbingRadius : ℂ) * u k) ^ markedRootPlumbingExponent k)
    j.val (MarkedPlumbingAtlasDefs.plumbingChain j)

example (b : boundary_punctured 17) (j : Fin 20) :
    positionPoly b.val j = MarkedFullBaseChart.position b j := rfl

/-- The affine chains of the plumbing positions are analytic in the scales.
Source: `MarkedPlumbingAtlasDefs.plumbingPosition` (a composite of affine maps); Mathlib
`AnalyticAt.add`, `AnalyticAt.mul`. -/
theorem plumbingPosition_analyticAt (leaf : ℂ) (chain : List (Fin 17)) (q : Fin 17 → ℂ) :
    AnalyticAt ℂ (fun q ↦ MarkedPlumbingAtlasDefs.plumbingPosition q leaf chain) q := by
  induction chain with
  | nil => exact analyticAt_const
  | cons j tail ih =>
    exact analyticAt_const.add
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 17 ↦ ℂ) j).analyticAt q).mul
        (ih.sub analyticAt_const))

example (q : Fin 17 → ℂ) :
    AnalyticAt ℂ (fun q ↦ MarkedPlumbingAtlasDefs.plumbingPosition q 0 []) q :=
  plumbingPosition_analyticAt 0 [] q

/-- **The branch positions are analytic** (the field `branch_analytic` of the G34 instance).
Source: `plumbingPosition_analyticAt`; Mathlib `analyticAt_pi_iff`. -/
theorem positionPoly_analyticOnNhd : AnalyticOnNhd ℂ positionPoly Set.univ := by
  intro u _
  rw [analyticAt_pi_iff]
  intro j
  have hscale : AnalyticAt ℂ (fun u : Fin 17 → ℂ ↦ fun k ↦
      ((markedRootPlumbingRadius : ℂ) * u k) ^ markedRootPlumbingExponent k) u := by
    rw [analyticAt_pi_iff]
    intro k
    exact (analyticAt_const.mul
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 17 ↦ ℂ) k).analyticAt u)).pow _
  exact (plumbingPosition_analyticAt _ _ _).comp hscale

example (u : Fin 17 → ℂ) : AnalyticAt ℂ positionPoly u :=
  positionPoly_analyticOnNhd u (Set.mem_univ u)

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)

local notation "F" => printedCommonWindowFamily hcover hmono

/-- **A Hurwitz family over a window.** For every `c` there is an open simply connected `U ⊆ W c`
containing `c` whose window total carries a Hurwitz family atlas (`HurwitzFamilyAtlas`) with base
coordinate `b ↦ b.val.val`, fibres `C_b = centreCover b`, sphere map the printed sphere map
`(F).sphere`, cover maps `(centreCover b).map`, and the twenty branch positions `positionPoly`. It
refines `HasPrintedWindowHolomorphicFamilies` (`printed_window_holomorphic_families_of_hurwitz`).
Source: Fulton, Ann. of Math. 90 (1969), 542–575 (citation not checked against the text); Forster,
*Lectures on Riemann Surfaces*, GTM 81 (1981), §2 Thm 2.1, §§4, 8 (citation not checked against the
text); weil-qsqrt3 v1.5, §3.1, TeX l. 165 (Hurwitz space finite étale over the configuration space;
checked against source), §8.1, proof of Lemma `lem:gm`, TeX l. 472 (local form `z ↦ z ^ e` near a
branch point) and Lemma 8.2 (§8.1, TeX l. 475). -/
def HasPrintedWindowHurwitzFamilies : Prop :=
  ∀ c : boundary_punctured 17, ∃ U : Set (boundary_punctured 17),
    IsOpen U ∧ IsSimplyConnected U ∧ c ∈ U ∧ U ⊆ printedCommonWindow c ∧
      Nonempty (HurwitzFamilyAtlas (Fin 17 → ℂ) (fun b : U ↦ b.val.val)
        (windowProjection hcover hmono U) (fun b : U ↦ (centreCover b.val).C)
        (windowFibre hcover hmono U) 20 (fun b : U ↦ (centreCover b.val).map)
        (fun y : windowTotal hcover hmono U ↦ (F).sphere y.val) positionPoly)

example (h : HasPrintedWindowHurwitzFamilies hcover hmono) (c : boundary_punctured 17) :
    ∃ U : Set (boundary_punctured 17), c ∈ U ∧ U ⊆ printedCommonWindow c := by
  obtain ⟨U, _, _, hc, hsub, _⟩ := h c
  exact ⟨U, hc, hsub⟩

end

end HodgeLean.Foundations.Program.G34Native.PrintedWindowHurwitzFamily
