module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5DenseCharts
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5PrimeNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductCup
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5SchemeProductCharts
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5EnlargedNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ExteriorSupportEq
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5SmoothPairs
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductCycle
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ChartOffSupport
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ChartZero
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ChartDimension
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Inverse
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Image

@[expose] public section

/-! # Exterior product normalization comparison
-/
noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

theorem a3b5_holChart_coclass_eq_aux
    {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType q] [QuasiCompact q]
    [IsSeparated q] {r r' c : ℕ}
    (e : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin r → ℂ) × (Fin c → ℂ)))
    (e' : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin r' → ℂ) × (Fin c → ℂ)))
    (S : Set (ComplexPoint (Over.mk q)))
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) (hS' : ∀ y ∈ e'.source, y ∈ S ↔ (e' y).2 = 0)
    (he : a3b4_IsHolChart q e) (he' : a3b4_IsHolChart q e')
    (x : ComplexPoint (Over.mk q)) (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    ∃ (W : Set (ComplexPoint (Over.mk q))) (hW : W ⊆ e.source) (hW' : W ⊆ e'.source),
      IsOpen W ∧ x ∈ W ∧
        chartNormalProjectionCoclass (Fin r → ℂ) c e S hS W hW =
          chartNormalProjectionCoclass (Fin r' → ℂ) c e' S hS' W hW' := by
  by_cases hc : c = 0
  · subst c
    exact ⟨e.source ∩ e'.source, Set.inter_subset_left, Set.inter_subset_right,
      e.open_source.inter e'.open_source, ⟨hx, hx'⟩,
      a3b5_chartCoclass_eq_zero e e' S hS hS' _ _ _⟩
  by_cases hxS : x ∈ S
  · haveI : LocallyOfFiniteType (Over.mk q).hom := ‹LocallyOfFiniteType q›
    haveI : QuasiCompact (Over.mk q).hom := ‹QuasiCompact q›
    haveI : IsSeparated (Over.mk q).hom := ‹IsSeparated q›
    letI := (HodgeLean.Foundations.Analytic.f4_analytification (Over.mk q)).t2Space
    have hr := a3b5_split_chart_dimension_eq r r' c e e' x hx hx'
    subst r'
    let A := HodgeLean.Foundations.Analytic.f4_analytification (Over.mk q)
    let i := A.atlas.chartAt x
    have hi : x ∈ (A.atlas.chart i).dom := A.atlas.mem_chartAt x
    have hInv := a3b5_holSplit_inverse_analytic A e he.1 he.2 x hx i hi
    have hInv' := a3b5_holSplit_inverse_analytic A e' he'.1 he'.2 x hx' i hi
    have ht := a3b5_holChart_transition_of_inverse (Over.mk q) e e' he' x hx hx' i hi hInv
    have hti₀ := a3b5_holChart_transition_of_inverse (Over.mk q) e' e he x hx' hx i hi hInv'
    have hti : AnalyticAt ℂ (e.symm.trans e').symm ((e.symm.trans e') (e x)) := by
      change AnalyticAt ℂ (e'.symm.trans e) (e' (e.symm (e x)))
      rw [e.left_inv hx]
      exact hti₀
    obtain ⟨W, hW, hW', hxW, heq⟩ := exists_open_chartNormalProjectionCoclass_eq
      c e e' S hS hS' x hx ((hS x hx).mp hxS) hx' ht hti
    exact ⟨W, hW, hW', W.isOpen, hxW, heq⟩
  · exact a3b5_chartCoclass_eq_off_support c e e' S hS hS' x hx hx' hxS

end HodgeLean.Adapters
