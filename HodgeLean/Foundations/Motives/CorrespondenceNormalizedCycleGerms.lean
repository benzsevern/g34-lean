module

public import HodgeLean.Foundations.Motives.CorrespondenceCycleClassGerms
public import HodgeLean.Adapters.NormalConeB4aClassMultiplicity
public import HodgeLean.Adapters.NormalConeB4aClassRegularBoundaryCharts

@[expose] public section

/-! # Comparing normalized cycle classes along separated smooth components
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace Classical
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- At a separated smooth component, a normalized cycle class has the germ
of that component with the original cycle coefficient. -/
theorem normalized_cycle_germ_eq_component
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (γ : AlgebraicCycle X.left ℚ) (c : ℕ) (x : X.left)
    (hcoeff : γ x ≠ 0) (hx : Order.coheight x = c)
    (a : ComplexPoint X) (ha : a ∈ cycleComponentSmoothSupportAmbientOpen X x)
    (haS : a ∈ cycleComponentSupport X x)
    (hother : ∀ y, γ y ≠ 0 → y ≠ x → a.underlying ∉ closure ({y} : Set X.left))
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (a3b4_cycleSupport X.hom γ)ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass X.hom γ c β) :
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      (rationalCycleClosedSupport X γ) (2 * c) ⊤ a (by trivial)
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_neighborhoodPairMap Set.univ (a3b4_cycleSupport X.hom γ)) β) =
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      (rationalCycleClosedSupport X γ) (2 * c) ⊤ a (by trivial)
      (rationalCycleSupportedSummand X c γ ⟨x, hx⟩) := by
  obtain ⟨e, hS, hae, hehol, W, haW, hWe, hclass⟩ :=
    component_class_holomorphic_normal_chart X c x hx a ha haS
  obtain ⟨U₀, _, haU, hU⟩ := a3b4a_classSupport_local_eq_component X.hom γ x hcoeff a
    hother ⊤ (by trivial)
  let U : Opens (ComplexPoint X) := U₀
  let d := e.restrOpen U U.isOpen
  have hD : ∀ y ∈ d.source, y ∈ a3b4_cycleSupport X.hom γ ↔ (d y).2 = 0 :=
    fun y hy => (hU y hy.2).trans (hS y hy.1)
  have hsource : d.source ⊆ e.source := by
    change (e.restrOpen U U.isOpen).source ⊆ e.source
    rw [e.restrOpen_source]
    exact Set.inter_subset_left
  have hdhol : a3b4_IsHolChart X.hom d := by
    constructor <;> intro j
    · exact anrem_isHolFun_restrict (f4_analytification X) hsource (hehol.1 j)
    · exact anrem_isHolFun_restrict (f4_analytification X) hsource (hehol.2 j)
  have haγ : a ∈ a3b4_cycleSupport X.hom γ :=
    (component_le_rationalCycleClosedSupport X γ x hcoeff) haS
  obtain ⟨V, hVd, hVo, haV, hnorm⟩ := hβ _ d hD a ⟨hae, haU⟩ haγ hdhol
  rw [a3b4a_classMultiplicity_eq_component X.hom γ x hcoeff a haS hother] at hnorm
  have hnorm' := (a3b4a_classLocal_restriction_comp (a3b4_cycleSupport X.hom γ)
    (Set.subset_univ V) (2 * c) β).trans hnorm
  have hleft := germ_eq_chart_normal_germ (TopCat.of (ComplexPoint X)) _ c d
    (a3b4_cycleSupport X.hom γ) hD ⟨V, hVo⟩ hVd a haV (γ x) _ hnorm'
  let u := supportedSingularClass X (cycleComponentAnalyticClosedSupport X x) (2 * c)
    (cycleComponentSupportedInjectiveClass X x hx)
  have hu : relativeCohomologyMap ℚ (2 * c)
      (neighborhoodSupportInclusionPairMap (Set.subset_univ (W : Set (ComplexPoint X)))
        (cycleComponentSupport X x)) (γ x • u) =
      γ x • chartNormalProjectionCoclass (Fin (dim X.left - c) → ℂ) c e
        (cycleComponentSupport X x) hS W hWe := by
    rw [map_smul]
    exact congrArg (fun v => γ x • v) hclass
  have hterm := ambient_chart_normalization_enlarge_on_open _ c e
    (cycleComponentSupport X x) (a3b4_cycleSupport X.hom γ)
    (SetLike.coe_subset_coe.mpr (component_le_rationalCycleClosedSupport X γ x hcoeff))
    hS U W hU hWe (γ x) (γ x • u) hu
  dsimp only at hterm
  rw [map_smul] at hterm
  have hterm' : relativeCohomologyMap ℚ (2 * c)
      (neighborhoodSupportInclusionPairMap
        (Set.subset_univ ((W ⊓ U : Opens (ComplexPoint X)) : Set (ComplexPoint X)))
        (a3b4_cycleSupport X.hom γ)) (rationalCycleSupportedSummand X c γ ⟨x, hx⟩) =
      γ x • chartNormalProjectionCoclass (Fin (dim X.left - c) → ℂ) c d
        (a3b4_cycleSupport X.hom γ) hD (W ⊓ U : Opens (ComplexPoint X))
        (fun y hy => ⟨hWe hy.1, hy.2⟩) := by
    unfold rationalCycleSupportedSummand
    rw [dite_eq_right hcoeff]
    convert hterm using 1 <;> rfl
  have hright := germ_eq_chart_normal_germ (TopCat.of (ComplexPoint X)) _ c d
    (a3b4_cycleSupport X.hom γ) hD (W ⊓ U) (fun y hy => ⟨hWe hy.1, hy.2⟩)
    a ⟨haW, haU⟩ (γ x) _ hterm'
  exact hleft.trans hright.symm

end HodgeLean.Foundations.Motives
