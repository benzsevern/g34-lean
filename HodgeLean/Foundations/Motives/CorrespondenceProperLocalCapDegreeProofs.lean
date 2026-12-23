module

public import HodgeLean.Foundations.Motives.CorrespondenceFourthSplitChecks
public import HodgeLean.Foundations.Motives.CorrespondencePrimePushTraceTop
public import HodgeLean.Foundations.Motives.CorrespondencePrimePushGeometry
public import HodgeLean.Foundations.Motives.CorrespondencePrimeSupportedChartCapDetection
public import HodgeLean.Foundations.Motives.CorrespondenceIntegration
public import HodgeLean.Foundations.Motives.CorrespondenceGysinIso
public import HodgeLean.Foundations.Motives.CorrespondencePrimeIntegrationEtaleZero
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalProjectionLocalDegree
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalPrimeIntegrationLift

@[expose] public section


/-! # Proper degree on supported normal-chart caps
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Proper integration has a supported lift whose smooth-image normal caps
are the sum of the orientation-preserving sheets of the generic covering.
The coefficient is the original residue degree, without a smooth-image premise.
Source: Fulton, Intersection Theory, §§1.4, 19.1; de Cataldo--Migliorini,
The Chow motive of semismall resolutions, Math. Res. Lett. 11 (2004), §2. -/
theorem proper_prime_local_cap_degree_aux (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hp : p ≤ nX) (hq : q ≤ nY) (hd : p + nY = q + nX)
    (f : X ⟶ Y) [IsProper f.left] (z : X.left) (hz : Order.coheight z = p)
    (hdeg : a1p_degree f.left z ≠ 0)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint Y))
        (a3b4_cycleSupport Y.hom
          (Function.locallyFinsuppWithin.single (f.left z) (1 : ℚ)))ᶜ) (2 * q))
    (hβ : a3b4_IsCycleClass Y.hom
      (Function.locallyFinsuppWithin.single (f.left z) (1 : ℚ)) q β) :
    ∃ α : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint Y))
        (a3b4_cycleSupport Y.hom
          (Function.locallyFinsuppWithin.single (f.left z) (1 : ℚ)))ᶜ) (2 * q),
      relativeCohomologyToAbsolute ℚ _ (2 * q) α =
        cupComparison Y (2 * q)
          (gysin f nX nY p q hq hd (cycleComponentSheafClass X z hz)) ∧
      ∀ (x : ComplexPoint Y), x ∈ cycleComponentSmoothSupportAmbientOpen Y (f.left z) →
      ∀ (hxS : x ∈ a3b4_cycleSupport Y.hom
        (Function.locallyFinsuppWithin.single (f.left z) (1 : ℚ))),
      ∃ (e : OpenPartialHomeomorph (ComplexPoint Y)
          ((Fin (nY - q) → ℂ) × (Fin q → ℂ)))
        (hx : x ∈ e.source)
        (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport Y.hom
          (Function.locallyFinsuppWithin.single (f.left z) (1 : ℚ)) ↔ (e y).2 = 0),
        a3b4_IsHolChart Y.hom e ∧
        let W := flattenedSupportNeighborhood (Fin (nY - q) → ℂ) q e x hx
        let L := ambientChartCanonicalCapLinear Y q (nY - q) (by omega) e x hx
          ((hS x hx).mp hxS)
          (a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single (f.left z) (1 : ℚ)))
          hS W (flattenedSupportNeighborhood_subset_source (Fin (nY - q) → ℂ) q e x hx)
          W.isOpen (mem_flattenedSupportNeighborhood (Fin (nY - q) → ℂ) q e x hx)
        L α = (a1p_degree f.left z : ℚ) • L β := by
  by_cases htop : p = nX
  · subst p
    have hqtop : q = nY := by omega
    subst q
    have hy := prime_push_nonzero_degree_coheight X Y nX nY nX nY hX hY hp hq hd f z hz hdeg
    have hg : gysin f nX nY nX nY hq hd (cycleComponentSheafClass X z hz) =
        (a1p_degree f.left z : ℚ) • cycleComponentSheafClass Y (f.left z) hy := by
      symm
      apply integration_eq_of_pairing f nX nY nX nY hY hq hd
      intro b
      have ht := prime_pushforward_trace_top X Y nX nY hX hY f z hz b
      rw [prime_pushforward_cycleClass_formula X Y nX nY nX nY hX hY hp hq hd f z hz,
        dif_pos hy] at ht
      exact ht
    refine ⟨(a1p_degree f.left z : ℚ) • β, ?_, ?_⟩
    · have hb : relativeCohomologyToAbsolute ℚ _ (2 * nY) β =
          cupComparison Y (2 * nY) (cycleComponentSheafClass Y (f.left z) hy) := by
        let (U : Opens (ComplexPoint Y)) : ParacompactSpace U := openParacompactSpace Y U
        apply (spec_singularToFieldCohomology_bijective ℚ Y (2 * nY)).injective
        rw [singularToFieldCohomology_cupComparison]
        exact normalized_prime_absolute_field_comparison Y nY (f.left z) hy β hβ
      rw [map_smul, hb, hg, map_smul]
    · intro x hx hxS
      have hxS' : x ∈ cycleComponentSupport Y (f.left z) := by
        rw [← prime_cycle_analytic_support]
        exact hxS
      obtain ⟨e, he, hS, hhol, _⟩ := normalized_prime_flattened_chart_cap
        Y nY (nY - nY) (by omega) (f.left z) hy β hβ x hx hxS'
      exact ⟨e, he, hS, hhol, map_smul _ _ _⟩
  · by_cases hzero : p = 0 ∧ nX = nY
    · obtain ⟨rfl, hn⟩ := hzero
      cases hn
      have hqzero : q = 0 := by omega
      subst q
      have hy := prime_push_nonzero_degree_coheight X Y nX nX 0 0 hX hY hp hq hd f z hz hdeg
      have hg := prime_integration_proper_zero X Y nX hX hY f z hz hdeg
      refine ⟨(a1p_degree f.left z : ℚ) • β, ?_, ?_⟩
      · have hb : relativeCohomologyToAbsolute ℚ _ (2 * 0) β =
            cupComparison Y (2 * 0) (cycleComponentSheafClass Y (f.left z) hy) := by
          let (U : Opens (ComplexPoint Y)) : ParacompactSpace U := openParacompactSpace Y U
          apply (spec_singularToFieldCohomology_bijective ℚ Y (2 * 0)).injective
          rw [singularToFieldCohomology_cupComparison]
          exact normalized_prime_absolute_field_comparison Y 0 (f.left z) hy β hβ
        rw [map_smul, hb, hg, map_smul]
      · intro x hx hxS
        have hxS' : x ∈ cycleComponentSupport Y (f.left z) := by
          rw [← prime_cycle_analytic_support]
          exact hxS
        obtain ⟨e, he, hS, hhol, _⟩ := normalized_prime_flattened_chart_cap
          Y 0 (nX - 0) (by omega) (f.left z) hy β hβ x hx hxS'
        exact ⟨e, he, hS, hhol, map_smul _ _ _⟩
    · by_cases hf : IsIso f
      · letI : IsIso f := hf
        letI : IsIso f.left := by
          change IsIso ((Over.forget (Spec ↧ℂ)).map f)
          infer_instance
        have hdim : dim X.left = dim Y.left := by
          unfold TopologicalSpace.dim
          rw [IsHomeomorph.topologicalKrullDim_eq f.left f.left.homeomorph.isHomeomorph]
        have hn : nX = nY := hX.symm.trans (hdim.trans hY)
        cases hn
        have hpq : p = q := by omega
        cases hpq
        have hy : Order.coheight (f.left z) = p :=
          (coheight_eq_of_isOpenImmersion f.left).trans hz
        have hdegree : a1p_degree f.left z = 1 :=
          (a2g_degree_eq_one_of_retraction f.left (inv f.left) (IsIso.hom_inv_id _) z).1
        have hg : gysin f nX nX p p hq hd (cycleComponentSheafClass X z hz) =
            (a1p_degree f.left z : ℚ) • cycleComponentSheafClass Y (f.left z) hy := by
          rw [gysin_iso_eq_inverse_pullback f nX p hX hY hp,
            component_class_iso_inverse f p z hz hy, hdegree, Nat.cast_one, one_smul]
        refine ⟨(a1p_degree f.left z : ℚ) • β, ?_, ?_⟩
        · have hb : relativeCohomologyToAbsolute ℚ _ (2 * p) β =
              cupComparison Y (2 * p) (cycleComponentSheafClass Y (f.left z) hy) := by
            let (U : Opens (ComplexPoint Y)) : ParacompactSpace U := openParacompactSpace Y U
            apply (spec_singularToFieldCohomology_bijective ℚ Y (2 * p)).injective
            rw [singularToFieldCohomology_cupComparison]
            exact normalized_prime_absolute_field_comparison Y p (f.left z) hy β hβ
          rw [map_smul, hb, hg, map_smul]
        · intro x hx hxS
          have hxS' : x ∈ cycleComponentSupport Y (f.left z) := by
            rw [← prime_cycle_analytic_support]
            exact hxS
          obtain ⟨e, he, hS, hhol, _⟩ := normalized_prime_flattened_chart_cap
            Y p (nX - p) (by omega) (f.left z) hy β hβ x hx hxS'
          exact ⟨e, he, hS, hhol, map_smul _ _ _⟩
      · have hnX : 0 < nX := by omega
        obtain ⟨δ, hδ, hTS, habs⟩ := prime_integration_canonical_graph_lift
          X Y nX nY p q hX hY hp hq hnX hd f z hz
        refine ⟨_, habs, ?_⟩
        let s : gagam_product X Y ⟶ Y := CartesianMonoidalCategory.snd X Y
        let w : (gagam_product X Y).left := (a2_graph f).left z
        have hpoint : s.left w = f.left z :=
          congrArg (fun t : X ⟶ Y => t.left z) (CartesianMonoidalCategory.lift_snd _ _)
        have hdegree : a1p_degree s.left w = a1p_degree f.left z := by
          have h := a1p_degree_comp (a2_graph f).left s.left z
          have hone := (a2g_degree_eq_one_of_retraction (a2_graph f).left
            (a2g_fst X Y) (a2g_graph_fst f) z).1
          have hgsOver : a2_graph f ≫ s = f := CartesianMonoidalCategory.lift_snd _ _
          have hgs : (a2_graph f).left ≫ s.left = f.left :=
            congrArg (fun t : X ⟶ Y => t.left) hgsOver
          rw [hgs, hone, mul_one] at h
          exact h.symm
        have hw : Order.coheight w = nX + q := by
          have h : Order.coheight w = ((p + nY : ℕ) : ℕ∞) := by
            simpa only [w, hz, Nat.cast_add] using
              graph_coheight_apply X Y nX nY hX hY f z
          rw [show p + nY = nX + q by omega] at h
          exact h
        have hc := canonical_prime_projection_local_degree_aux X Y nX nY q hX hY hnX hq
          w hw (by rwa [hdegree])
        dsimp only at hc
        erw [hpoint, hdegree] at hc
        intro x hx hxS
        have hy := prime_push_nonzero_degree_coheight X Y nX nY p q hX hY hp hq hd f z hz hdeg
        have hxcomp : x ∈ cycleComponentSupport Y (f.left z) := by
          rw [← prime_cycle_analytic_support]
          exact hxS
        obtain ⟨e, he, hS, hhol, hβcap⟩ := normalized_prime_flattened_chart_cap
          Y q (nY - q) (by omega) (f.left z) hy β hβ x hx hxcomp
        refine ⟨e, he, hS, hhol, ?_⟩
        dsimp only at hβcap ⊢
        rw [hβcap]
        exact hc δ hδ hTS x hx hxS e he hS hhol

example := FourthSplitChecks.proper_prime_local_cap_degree_aux_scale_mutation

end HodgeLean.Foundations.Motives
