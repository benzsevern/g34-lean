module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparisonDefs

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportPaper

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

private theorem comparison_eval_of_mark
    {T S W : Type} [AddCommGroup T] [AddCommGroup S] [AddCommGroup W] [Module ℚ W]
    (m : T ≃+ S) (e : W ≃ₗ[ℚ] (S →+ ℚ)) (x : b2b_dual T) (l : T) :
    e ((precomposeMark m).trans e.symm x) (m l) = x l := by
  change e (e.symm (precomposeMark m x)) (m l) = x l
  rw [e.apply_symm_apply]
  exact congrArg x (m.symm_apply_apply l)

set_option maxHeartbeats 400000 in
/-- Evaluate the rational comparison on the same marked integral period.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), v1.5, §3.2 Lemmas 3.3 and 3.5, §7 Proposition 7.1, and §8 Lemma 8.2 (checked against source).
The proof of Lemma 3.3 identifies rational homology. Lemma 3.5 gives discriminant
constancy, Proposition 7.1 compares the Hermitian and parabolic forms up to rational
scaling and possible conjugation, and Lemma 8.2 supplies the local base-change context.
The exact comparison uses the repository construction on the selected printed slit. -/
public theorem actualPeriodDualComparison_eval_aux
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : b2b_dual ((ActualPeriods).fiber b)) (l : (ActualPeriods).fiber b) :
    let k := select (point b hb)
    (Factor k).h1 (Cover k) (actualPeriodDualComparison b hb x) (actualPeriodMark b hb l) =
      x l := by
  exact comparison_eval_of_mark (actualPeriodMark b hb)
    ((Factor (select (point b hb))).h1 (Cover (select (point b hb)))) x l

set_option maxHeartbeats 400000 in
/-- Apply the selected-factor comparison to the actual marked periods and their rational dual.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), v1.5, §3.2 Lemma 3.3 (TeX label `lem:weiltype`), §7 Proposition 7.1, and §8.1 Lemma 8.2 (checked against source).
Lemma 3.3 identifies the factor's rational homology. Proposition 7.1 compares the
Hermitian and parabolic forms up to rational scaling and possible conjugation,
and Lemma 8.2 supplies the local base-change context.
The exact comparison uses the repository construction on the selected printed slit. -/
public theorem actual_selectedFactor_vhs_comparisons_aux
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) ActualPeriods
      (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
      (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual)) :
    let V := b2b_vhs (Fin 17 → ℂ) ActualPeriods
      (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
      (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual) h
    (∀ b hb, (V.F 1 b).map ((actualPeriodDualComparison b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((Family).fiber (select (point b hb)))) ∧
    (∀ b hb x y,
      let k := select (point b hb)
      V.Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
          ((Family).nondegenerate k) (actualPeriodDualComparison b hb x)
          (actualPeriodDualComparison b hb y)) := by
  let s := select
  let hmem := fun b hb ↦ (point b hb).property
  let H := ActualPeriods
  let F := MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual
  let L := fullBasePeriods hcoverActual hmonoActual walksActual
  let ambient := MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual
  let a := MarkedFullBasePrymTransport.numerator hcoverActual hmonoActual walksActual
  let sat := MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual
  let ha : ∀ b hb x, ambient b hb (a b x) =
    b4_groupEnd ℂ (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x) := by
      intro b hb x
      let k := fullBaseIndex b
      have compat (k' : PrintedCoverIndex) (e : k = k') :
          let m : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover k').C :=
            e ▸ (LinearEquiv.refl ℤ _ : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover k).C)
          m (a b x) = b4_groupEnd ℂ (Factor k').coefficient (m x) := by
        cases e
        rfl
      exact compat _ (MarkedPrintedBaseComparison.fullBaseIndex_eq_slit b hb)
  let mark : ∀ b hb, H.fiber b ≃+
      (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)) :=
    fun b hb ↦
      let k := s ⟨_, hmem b hb⟩
      let P := Factor k
      (sat b).trans (saturatedProjectorMarkOfAmbient (a b)
        (b4_groupEnd ℂ (C := (Cover k).C) P.coefficient)
        P.denominator P.denominator_ne_zero P.projector_sq (ambient b hb) (ha b hb)).toAddEquiv
  let i := MarkedFullBasePrymTransport.inclusion hcoverActual hmonoActual walksActual
  let FL := CommonPrymVariation.filtration fullBaseIndex
  have hinclude (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) (x : H.fiber b) :
      ambient b hb (i b x) = (mark b hb x : _) := by
    let k := s ⟨_, hmem b hb⟩
    let P := Factor k
    exact (saturatedProjectorMarkOfAmbient_apply_coe (a b)
      (b4_groupEnd ℂ (C := (Cover k).C) P.coefficient) P.denominator
      P.denominator_ne_zero P.projector_sq (ambient b hb) (ha b hb) (sat b x)).symm
  have hFL (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
      FL b = (b3_periodF ℂ (Cover (s ⟨_, hmem b hb⟩)).C).comap
        (b2_cplxMap (ambient b hb).toAddEquiv.toAddMonoidHom) := by
    let k := fullBaseIndex b
    have compat (k' : PrintedCoverIndex) (e : k = k') :
        let m : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover k').C :=
          e ▸ (LinearEquiv.refl ℤ _ : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover k).C)
        FL b = (b3_periodF ℂ (Cover k').C).comap
          (b2_cplxMap m.toAddEquiv.toAddMonoidHom) := by
      cases e
      change FL b = (b3_periodF ℂ (Cover k).C).comap (b2_cplxMap (AddMonoidHom.id _))
      rw [b2_cplxMap_id, Submodule.comap_id] <;> rfl
    exact compat _ (MarkedPrintedBaseComparison.fullBaseIndex_eq_slit b hb)
  have hFpull := marked_selectedFactor_filtration_pullback
    s markedRootPlumbingRadius hmem L H i ambient mark hinclude FL hFL
  exact MarkedFullBaseIntersection.selectedFactor_vhs_comparisons_of_printed_fullBase_intersection
    (H := H) (F := F) a sat ha h hFpull actualPeriodDualComparison
    actualPeriodDualComparison_eval_aux

set_option maxHeartbeats 400000 in
/-- Pull back the selected Prym lattice filtration along the actual period mark on the
positive slit in the radius-one normalization of the Kummer root chart.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), v1.5 §3.2 Lemma 3.3 and §8.1 Lemma 8.2 (checked against source).
Lemma 3.3 supplies the Hodge-theoretic setting and Lemma 8.2 the local Kummer base change.
The exact marked equality specializes `marked_selectedFactor_filtration_pullback`. -/
public theorem actual_selectedFactor_filtrationPullback_aux
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    let k := select (point b hb)
    MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual b =
      ((Factor k).filtration (Cover k)).comap
        (b2_cplxMap (actualPeriodMark b hb).toAddMonoidHom) := by
  let s := select
  let hmem := fun b hb ↦ (point b hb).property
  let H := ActualPeriods
  let L := fullBasePeriods hcoverActual hmonoActual walksActual
  let ambient := MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual
  let a := MarkedFullBasePrymTransport.numerator hcoverActual hmonoActual walksActual
  let sat := MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual
  let ha : ∀ b hb x, ambient b hb (a b x) =
    b4_groupEnd ℂ (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x) := by
      intro b hb x
      let k := fullBaseIndex b
      have compat (k' : PrintedCoverIndex) (e : k = k') :
          let m : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover k').C :=
            e ▸ (LinearEquiv.refl ℤ _ : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover k).C)
          m (a b x) = b4_groupEnd ℂ (Factor k').coefficient (m x) := by
        cases e
        rfl
      exact compat _ (MarkedPrintedBaseComparison.fullBaseIndex_eq_slit b hb)
  let mark : ∀ b hb, H.fiber b ≃+
      (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)) :=
    fun b hb ↦
      let k := s ⟨_, hmem b hb⟩
      let P := Factor k
      (sat b).trans (saturatedProjectorMarkOfAmbient (a b)
        (b4_groupEnd ℂ (C := (Cover k).C) P.coefficient)
        P.denominator P.denominator_ne_zero P.projector_sq (ambient b hb) (ha b hb)).toAddEquiv
  let i := MarkedFullBasePrymTransport.inclusion hcoverActual hmonoActual walksActual
  let FL := CommonPrymVariation.filtration fullBaseIndex
  have hinclude (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) (x : H.fiber b) :
      ambient b hb (i b x) = (mark b hb x : _) := by
    let k := s ⟨_, hmem b hb⟩
    let P := Factor k
    exact (saturatedProjectorMarkOfAmbient_apply_coe (a b)
      (b4_groupEnd ℂ (C := (Cover k).C) P.coefficient) P.denominator
      P.denominator_ne_zero P.projector_sq (ambient b hb) (ha b hb) (sat b x)).symm
  have hFL (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
      FL b = (b3_periodF ℂ (Cover (s ⟨_, hmem b hb⟩)).C).comap
        (b2_cplxMap (ambient b hb).toAddEquiv.toAddMonoidHom) := by
    let k := fullBaseIndex b
    have compat (k' : PrintedCoverIndex) (e : k = k') :
        let m : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover k').C :=
          e ▸ (LinearEquiv.refl ℤ _ : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover k).C)
        FL b = (b3_periodF ℂ (Cover k').C).comap
          (b2_cplxMap m.toAddEquiv.toAddMonoidHom) := by
      cases e
      change FL b = (b3_periodF ℂ (Cover k).C).comap (b2_cplxMap (AddMonoidHom.id _))
      rw [b2_cplxMap_id, Submodule.comap_id] <;> rfl
    exact compat _ (MarkedPrintedBaseComparison.fullBaseIndex_eq_slit b hb)
  exact marked_selectedFactor_filtration_pullback
    s markedRootPlumbingRadius hmem L H i ambient mark hinclude FL hFL b hb

#print axioms actual_selectedFactor_filtrationPullback_aux

#print axioms actualPeriodDualComparison_eval_aux
#print axioms actual_selectedFactor_vhs_comparisons_aux

end HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparison
