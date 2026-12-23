module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.AbsoluteNormalizedClass
public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.AbsoluteGermTools

@[expose] public section

/-! # Normalized classes of cycles with components of several codimensions

For a cycle `γ` on a smooth projective integral complex `X` all of whose components have
codimension at least `k`, a normalized class of `γ` in codimension `k` (`a3b4_IsCycleClass`) is the
supported comparison of the codimension-`k` component classes, weighted by the coefficients of `γ`
and enlarged to the support of `γ` (`normalized_eq_mixedWeightedClass`); the components of larger
codimension contribute nothing. This generalizes `AlgebraicGeometry.SingularCycles.
normalized_eq_weightedSupportedClass` (every component of codimension exactly `k`) by the same germ
argument: off the regular boundary of `γ`, whose points have codimension at least `k + 1`, the
support of `γ` is locally one smooth codimension-`k` component.
-/

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open AlgebraicGeometry.SingularCycles
open scoped Classical

namespace HodgeLean.Foundations.Library.Hilbert.MixedCodimensionCycleClass

/-- The closed support of a rational cycle among the complex points.
Source: `a3b4_cycleSupport`, `a3b4a_classSupport_isClosed`; Fulton, *Intersection Theory*, 2nd ed.
(1998), §1.5 (the support `|α|`), citation not checked against the text. -/
def cycleClosedSupport (X : Over (Spec (CommRingCat.of ℂ))) [Smooth X.hom] [IsProjective X.hom]
    (γ : AlgebraicCycle X.left ℚ) : Closeds (ComplexPoint X) :=
  ⟨a3b4_cycleSupport X.hom γ, a3b4a_classSupport_isClosed X.hom γ⟩

/-- The analytic support of a component of a cycle lies in the support of the cycle.
Source: definition of `a3b4_cycleSupport`. -/
theorem component_le_cycleClosedSupport (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (γ : AlgebraicCycle X.left ℚ)
    (x : X.left) (hx : x ∈ γ.support) :
    cycleComponentAnalyticClosedSupport X x ≤ cycleClosedSupport X γ := by
  intro a ha
  exact Set.mem_iUnion₂.mpr ⟨x, hx, ha⟩

set_option maxRecDepth 2048 in
/-- At a smooth point of a codimension-`k` component `ξ` of `γ` that lies on no other component, the
germ of a normalized class of `γ` is `γ ξ` times the germ of the component class of `ξ`. Source:
`AlgebraicGeometry.SingularCycles.normalized_component_germ` (the same argument for an arbitrary
cycle); Fulton, *Intersection Theory*, 2nd ed. (1998), §19.1, citation not checked against the text.
-/
theorem normalized_component_germ_of_cycle
    (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (γ : AlgebraicCycle X.left ℚ) (k : ℕ)
    (c : CohomologyWithSupport ℚ (a3b4_an X.hom) (a3b4_cycleSupport X.hom γ) (2 * k))
    (hc : a3b4_IsCycleClass X.hom γ k c)
    (ξ : X.left) (hξ : ξ ∈ γ.support) (hξk : Order.coheight ξ = k) (a : ComplexPoint X)
    (haξ : a ∈ cycleComponentSupport X ξ)
    (hreg : a ∈ cycleComponentSmoothSupportAmbientOpen X ξ)
    (hother : ∀ η ∈ γ.support, η ≠ ξ → a.underlying ∉ closure ({η} : Set X.left)) :
    supportRelativeCohomologyGerm (a3b4_an X.hom)
      (a3b4_cycleSupport X.hom γ) (2 * k) ⊤ a (by trivial)
      (relativeCohomologyMap ℚ (2 * k)
        (a3b4_neighborhoodPairMap Set.univ (a3b4_cycleSupport X.hom γ)) c) =
    ccm5_supportGerm X (cycleClosedSupport X γ) (2 * k) a
      (γ ξ • supportEnlarge X (component_le_cycleClosedSupport X γ ξ hξ) (2 * k)
        (cycleComponentSupportedInjectiveClass X ξ hξk)) := by
  have haS : a ∈ a3b4_cycleSupport X.hom γ :=
    Set.mem_iUnion₂.mpr ⟨ξ, hξ, haξ⟩
  obtain ⟨e, he, hae, hehol, W, haW, hWe, hW⟩ :=
    componentClass_holomorphic_normalChart X k ξ hξk a hreg haξ
  obtain ⟨U₀, _, haU, hU⟩ := a3b4a_classSupport_local_eq_component
    X.hom γ ξ hξ a hother ⊤ (by trivial)
  let U : Opens (ComplexPoint X) := U₀
  let d := e.restrOpen U U.isOpen
  have hd : ∀ y ∈ d.source, y ∈ a3b4_cycleSupport X.hom γ ↔
      (d y).2 = 0 := fun y hy => (hU y hy.2).trans (he y hy.1)
  have hdSource : d.source ⊆ e.source := fun _ h => h.1
  have hdhol : a3b4_IsHolChart X.hom d := by
    constructor
    · intro j
      exact HodgeLean.Foundations.Analytic.anrem_isHolFun_restrict
        (HodgeLean.Foundations.Analytic.f4_analytification X) hdSource (hehol.1 j)
    · intro j
      exact HodgeLean.Foundations.Analytic.anrem_isHolFun_restrict
        (HodgeLean.Foundations.Analytic.f4_analytification X) hdSource (hehol.2 j)
  have hm : a3b4_multiplicity X.hom γ a = γ ξ :=
    a3b4a_classMultiplicity_eq_component X.hom γ ξ hξ a haξ hother
  obtain ⟨N, hN, hNo, haN, hn⟩ := hc (dim X.left - k) d hd a ⟨hae, haU⟩ haS hdhol
  have hg : supportRelativeCohomologyGerm (a3b4_an X.hom)
      (a3b4_cycleSupport X.hom γ) (2 * k) ⊤ a (by trivial)
      (relativeCohomologyMap ℚ (2 * k)
        (a3b4_neighborhoodPairMap Set.univ (a3b4_cycleSupport X.hom γ)) c) =
      supportRelativeCohomologyGerm (a3b4_an X.hom)
        (a3b4_cycleSupport X.hom γ) (2 * k)
        ⟨d.source, d.open_source⟩ a ⟨hae, haU⟩
        (γ ξ • chartNormalProjectionCoclass (Fin (dim X.left - k) → ℂ) k d
          (a3b4_cycleSupport X.hom γ) hd d.source (le_refl _)) := by
    refine supportRelativeCohomologyGerm_eq_of_restrict_eq (a3b4_an X.hom)
      (a3b4_cycleSupport X.hom γ) (2 * k)
      (U := ⊤) (V := ⟨d.source, d.open_source⟩) (W := ⟨N, hNo⟩)
      le_top hN a haN _ _ ?_
    rw [hm] at hn
    have hright : relativeCohomologyMap ℚ (2 * k)
        (neighborhoodSupportInclusionPairMap hN (a3b4_cycleSupport X.hom γ))
        (γ ξ • chartNormalProjectionCoclass (Fin (dim X.left - k) → ℂ) k d
          (a3b4_cycleSupport X.hom γ) hd d.source (le_refl _)) =
        γ ξ • chartNormalProjectionCoclass (Fin (dim X.left - k) → ℂ) k d
          (a3b4_cycleSupport X.hom γ) hd N hN := by
      rw [map_smul]
      exact congrArg (γ ξ • ·) (chartNormalProjectionCoclass_restrict
        (Fin (dim X.left - k) → ℂ) k d (a3b4_cycleSupport X.hom γ)
        hd hN (le_refl _))
    exact (a3b4a_classLocal_restriction_comp
      (a3b4_cycleSupport X.hom γ) (Set.subset_univ N) (2 * k) c).trans
      (hn.trans hright.symm)
  have hu : relativeCohomologyMap ℚ (2 * k)
      (neighborhoodSupportInclusionPairMap (Set.subset_univ (W : Set (ComplexPoint X)))
        (cycleComponentSupport X ξ))
      (supportedSingularClass X (cycleComponentAnalyticClosedSupport X ξ) (2 * k)
        (γ ξ • cycleComponentSupportedInjectiveClass X ξ hξk)) =
      γ ξ • chartNormalProjectionCoclass (Fin (dim X.left - k) → ℂ) k e
        (cycleComponentSupport X ξ) he W hWe := by
    rw [map_rat_smul, map_smul, hW]
  have hen := enlarge_germ_normalChart X (component_le_cycleClosedSupport X γ ξ hξ)
    k (γ ξ) (Fin (dim X.left - k) → ℂ) e he U hU W hWe
    (γ ξ • cycleComponentSupportedInjectiveClass X ξ hξk) hu a haW haU
  rw [map_rat_smul] at hen
  exact hg.trans hen.symm

attribute [local irreducible] ccm4_supportHModule

/-- The component classes of the points of `b`, enlarged to the support of `γ`, weighted by `b`.
Source: `AlgebraicGeometry.SingularCycles.weightedSupportedClass` (enlarged to `|γ|` instead of
`|b|`); Fulton, *Intersection Theory*, 2nd ed. (1998), §§19.1–19.2, citation not checked against the
text. -/
def mixedWeightedClass (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (γ : AlgebraicCycle X.left ℚ)
    (b : X.left →₀ ℚ) (k : ℕ) (hb : ∀ x ∈ b.support, Order.coheight x = k)
    (hbγ : ∀ x ∈ b.support, x ∈ γ.support) :
    H_[cycleClosedSupport X γ]^(2 * k)(X; ℚ) :=
  ∑ x : b.support, b x • supportEnlarge X (component_le_cycleClosedSupport X γ x (hbγ x x.2))
    (2 * k) (cycleComponentSupportedInjectiveClass X x (hb x x.2))

/-- Forgetting support, the mixed weighted class is the weighted sum of the component classes.
Source: `AlgebraicGeometry.SingularCycles.weightedSupportedClass_forget` (same proof);
`forgetSupport_restrict`. -/
theorem mixedWeightedClass_forget (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (γ : AlgebraicCycle X.left ℚ)
    (b : X.left →₀ ℚ) (k : ℕ) (hb : ∀ x ∈ b.support, Order.coheight x = k)
    (hbγ : ∀ x ∈ b.support, x ∈ γ.support) :
    ComplexPoint.forgetSupport ℚ X (cycleClosedSupport X γ) (2 * k)
      (mixedWeightedClass X γ b k hb hbγ) =
      ∑ x : b.support, b x • cycleComponentSheafClass X x (hb x x.2) := by
  rw [mixedWeightedClass, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_rat_smul, ← forgetSupport_restrict]
  rfl

/-- Near a point on only one component `ξ` of `b`, the germ of the mixed weighted class is that
of the class of `ξ` with its coefficient.
Source: `AlgebraicGeometry.SingularCycles.weightedSupportedClass_germ` (same proof);
`enlargedClass_germ_zero`. -/
theorem mixedWeightedClass_germ (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (γ : AlgebraicCycle X.left ℚ)
    (b : X.left →₀ ℚ) (k : ℕ) (hb : ∀ x ∈ b.support, Order.coheight x = k)
    (hbγ : ∀ x ∈ b.support, x ∈ γ.support) (ξ : b.support) (a : ComplexPoint X)
    (hother : ∀ η ∈ b.support, η ≠ ξ → a.underlying ∉ closure ({η} : Set X.left)) :
    ccm5_supportGerm X (cycleClosedSupport X γ) (2 * k) a (mixedWeightedClass X γ b k hb hbγ) =
      ccm5_supportGerm X (cycleClosedSupport X γ) (2 * k) a
        (b ξ • supportEnlarge X (component_le_cycleClosedSupport X γ ξ (hbγ ξ ξ.2)) (2 * k)
          (cycleComponentSupportedInjectiveClass X ξ (hb ξ ξ.2))) := by
  rw [mixedWeightedClass, map_sum]
  apply Finset.sum_eq_single ξ
  · intro η _ hη
    have hnot : a ∉ cycleComponentAnalyticClosedSupport X η :=
      hother η η.2 (fun he => hη (Subtype.ext he))
    rw [← map_rat_smul (supportEnlarge X (component_le_cycleClosedSupport X γ η (hbγ η η.2))
      (2 * k))]
    exact enlargedClass_germ_zero X (component_le_cycleClosedSupport X γ η (hbγ η η.2)) (2 * k)
      a hnot (b η • cycleComponentSupportedInjectiveClass X η (hb η η.2))
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

attribute [local irreducible] ccm16_supportedComparison mixedWeightedClass

set_option maxRecDepth 2048 in
/-- **Normalized classes of mixed-codimension cycles.** If every component of `γ` has codimension at
least `k` and `b` has, at the points of codimension `k`, the coefficients of `γ` (and is supported
there), every normalized class of `γ` in codimension `k` is the supported comparison of the mixed
weighted class of `b`. Source: Fulton, *Intersection Theory*, 2nd ed. (1998), §19.1 (the class is
supported on the components; components of codimension larger than `k` carry no class in degree
`2k`), citation not checked against the text; the pure case
`AlgebraicGeometry.SingularCycles.normalized_eq_weightedSupportedClass`, with
`boundary_eq_of_supported_germs` and `a3b4a_classRegularBoundary_unique_component`. -/
theorem normalized_eq_mixedWeightedClass (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (γ : AlgebraicCycle X.left ℚ)
    (k : ℕ) (hγ : ∀ ξ ∈ γ.support, (k : ℕ∞) ≤ Order.coheight ξ)
    (b : X.left →₀ ℚ) (hb : ∀ x ∈ b.support, Order.coheight x = k)
    (hbγ : ∀ x ∈ b.support, x ∈ γ.support) (hbv : ∀ x, Order.coheight x = k → b x = γ x)
    (c : CohomologyWithSupport ℚ (TopCat.of (ComplexPoint X))
      (a3b4_cycleSupport X.hom γ) (2 * k))
    (hc : a3b4_IsCycleClass X.hom γ k c) :
    c = ccm16_supportedComparison X (cycleClosedSupport X γ) (2 * k)
      (mixedWeightedClass X γ b k hb hbγ) := by
  let S := cycleClosedSupport X γ
  let B := a3b4a_classRegularBoundary X.hom γ k
  have hB : ∀ x ∈ B, ((k + 1 : ℕ) : ℕ∞) ≤ Order.coheight x :=
    a3b4a_classRegularBoundary_coheight X.hom γ k hγ
  let β := ccm16_supportedComparison X S (2 * k) (mixedWeightedClass X γ b k hb hbγ)
  change c = β
  apply boundary_eq_of_supported_germs X.hom γ k hγ B
    (a3b4a_classRegularBoundary_le X.hom γ k) hB
  intro a haB
  by_cases haS : a ∈ S
  · obtain ⟨ξ, hξ, hξk, haξ, hreg, hother⟩ :=
      a3b4a_classRegularBoundary_unique_component X.hom γ k hγ a.underlying haS haB
    have hbξ : ξ ∈ b.support := by
      rw [Finsupp.mem_support_iff, hbv ξ hξk]
      exact hξ
    let ξ' : b.support := ⟨ξ, hbξ⟩
    have hareg : a ∈ cycleComponentSmoothSupportAmbientOpen X ξ := hreg
    have hg := normalized_component_germ_of_cycle X γ k c hc ξ hξ hξk a haξ hareg hother
    have hsum := mixedWeightedClass_germ X γ b k hb hbγ ξ' a
      (fun η hη hne => hother η (hbγ η hη) hne)
    have hβ := supportedComparison_germ X S (2 * k) a (mixedWeightedClass X γ b k hb hbγ)
    have hval : b ξ = γ ξ := hbv ξ hξk
    refine hg.trans (Eq.trans ?_ (hsum.symm.trans hβ.symm))
    change _ = ccm5_supportGerm X S (2 * k) a (b ξ • _)
    rw [hval]
  · have hz (v : RelativeCohomology ℚ (neighborhoodSupportComplementPair
        (Set.univ : Set (ComplexPoint X)) (S : Set (ComplexPoint X))) (2 * k)) :
        supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X)) S (2 * k) ⊤ a
          (by trivial) v = 0 :=
      supportRelativeCohomologyGerm_eq_zero_of_not_mem (TopCat.of (ComplexPoint X)) S (2 * k)
        S.isClosed ⊤ a (by trivial) haS v
    exact (hz _).trans (hz _).symm

end HodgeLean.Foundations.Library.Hilbert.MixedCodimensionCycleClass
