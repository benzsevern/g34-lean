module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseIntersectionActualChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport

noncomputable section
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped CategoryTheory.MonObj UpperHalfPlane TensorProduct Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparison

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (global_projection_isCoveringMap)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)
open MarkedPrintedUnitSlit (point select)

local notation "hcoverActual" => global_projection_isCoveringMap
local notation "hmonoActual" => printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual

local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor
local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily

local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual

/-- Change coordinates on the rational dual by precomposition with the inverse mark.
Source: Mathlib, AddMonoidHom.comp and AddEquiv.symm. -/
@[expose] public def precomposeMark {T S : Type} [AddCommGroup T] [AddCommGroup S]
    (mark : T ≃+ S) : b2b_dual T ≃ₗ[ℚ] (S →+ ℚ) where
  toFun x := x.toAddMonoidHom.comp mark.symm.toAddMonoidHom
  invFun y := (y.comp mark.toAddMonoidHom).toIntLinearMap
  left_inv x := LinearMap.ext fun l ↦ congrArg x (mark.symm_apply_apply l)
  right_inv y := AddMonoidHom.ext fun l ↦ congrArg y (mark.apply_symm_apply l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 400000 in
/-- Mark the saturated periods by the selected Prym lattice on the printed positive slit.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), v1.5, §3.2 Lemmas 3.3 and 3.5, §7 Proposition 7.1, and §8 Lemma 8.2 (checked against source).
The proof of Lemma 3.3 identifies rational homology. Lemma 3.5 gives discriminant
constancy, Proposition 7.1 compares the Hermitian and parabolic forms up to rational
scaling and possible conjugation, and Lemma 8.2 supplies the local base-change context.
The exact comparison uses the repository construction on the selected printed slit. -/
@[expose] public def actualPeriodMark
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    let k := select (point b hb)
    (ActualPeriods).fiber b ≃+ (Factor k).lattice (Cover k) :=
  let k := select (point b hb)
  let P := Factor k
  let L := fullBasePeriods hcoverActual hmonoActual walksActual
  let a := MarkedFullBasePrymTransport.numerator hcoverActual hmonoActual walksActual
  let sat := MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual
  let ambient := MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual
  have ha (x : (fullBasePeriods hcoverActual hmonoActual walksActual).fiber b) :
      ambient b hb (a b x) = b4_groupEnd ℂ P.coefficient (ambient b hb x) := by
    let k₀ := fullBaseIndex b
    have compat (k' : PrintedCoverIndex) (e : k₀ = k') :
        let m : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover k').C :=
          e ▸ (LinearEquiv.refl ℤ _ : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover k₀).C)
        m (a b x) = b4_groupEnd ℂ (Factor k').coefficient (m x) := by
      cases e
      rfl
    exact compat _ (MarkedPrintedBaseComparison.fullBaseIndex_eq_slit b hb)
  (sat b).trans (saturatedProjectorMarkOfAmbient (a b)
    (b4_groupEnd ℂ (C := (Cover k).C) P.coefficient)
    P.denominator P.denominator_ne_zero P.projector_sq (ambient b hb) ha).toAddEquiv

set_option maxHeartbeats 400000 in
/-- Recover rational cohomology from its values on the marked Prym periods.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), v1.5, §3.2 Lemmas 3.3 and 3.5, §7 Proposition 7.1, and §8 Lemma 8.2 (checked against source).
The proof of Lemma 3.3 identifies rational homology. Lemma 3.5 gives discriminant
constancy, Proposition 7.1 compares the Hermitian and parabolic forms up to rational
scaling and possible conjugation, and Lemma 8.2 supplies the local base-change context.
The exact comparison uses the repository construction on the selected printed slit. -/
@[expose] public def actualPeriodDualComparison
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    b2b_dual ((ActualPeriods).fiber b) ≃ₗ[ℚ] HQ ((Family).fiber (select (point b hb))).X 1 :=
  let k := select (point b hb)
  (precomposeMark (actualPeriodMark b hb)).trans ((Factor k).h1 (Cover k)).symm

end HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparison
