module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionPrimeNormalCharts
public import HodgeLean.Foundations.Motives.CorrespondenceProjectionSliceTransversality
public import HodgeLean.Foundations.Motives.CorrespondenceProjectionSliceSourceAnalytic
public import HodgeLean.Foundations.Motives.CorrespondenceCompressedNormalDiskCenter
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalFiniteTransverseEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceSupportedRealization

@[expose] public section

/-! # Actual finite slice evaluations for original projection primes -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

/-- The literal compressed slice of an original prime evaluates on the
original canonical cross to the cardinality of its actual finite support.
Source: Fulton, Intersection Theory, §§1.4, 7.1, 8.2; Griffiths--Harris, §0.4. -/
theorem projection_prime_compressed_slice_evaluation_off_boundary
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n q : ℕ) [SmoothOfRelativeDimension n X.hom] (hX : dim X.left = n) (hn : 0 < n)
    (w : (gagam_product X Y).left)
    (hdeg : 0 < a1p_degree (CartesianMonoidalCategory.snd X Y).left w) :
    ∃ B : Closeds Y.left,
      (B : Set Y.left) ⊆ closure ({(CartesianMonoidalCategory.snd X Y).left w} : Set Y.left) ∧
      (CartesianMonoidalCategory.snd X Y).left w ∉ B ∧
      ∀ (x : ComplexPoint Y), x ∈ cycleComponentSupport Y ((CartesianMonoidalCategory.snd X Y).left w) →
      x.underlying ∉ B → ∀ (r : ℕ)
      (e : OpenPartialHomeomorph (ComplexPoint Y) ((Fin r → ℂ) × (Fin (q + 1) → ℂ)))
      (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport Y.hom
        (Function.locallyFinsuppWithin.single ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ)) ↔ (e y).2 = 0),
      a3b4_IsHolChart Y.hom e → ∀ (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
      (V : Set (Fin (q + 1) → ℂ)) (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target)
      (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.ball (0 : Fin (q + 1) → ℂ) ρ ⊆ V),
      let D := compressedNormalDiskMap r (q + 1) e
        (a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ)))
        hS x V hV ρ hρ hball
      let F : C(ComplexPoint X × (Fin (q + 1) → ℂ), ComplexPoint (gagam_product X Y)) :=
        ⟨fun z => (complexPointProdHomeomorph X Y).symm (z.1, D z.2),
          (complexPointProdHomeomorph X Y).symm.continuous.comp
            (continuous_fst.prodMk (D.continuous.comp continuous_snd))⟩
      ∀ (S : Finset (ComplexPoint X × (Fin (q + 1) → ℂ)))
      (hS0 : ∀ z ∈ S, z.2 ∈ ({0} : Set (Fin (q + 1) → ℂ)))
      (hF : ∀ z, F z ∈ a3b4_cycleSupport (gagam_product X Y).hom
        (Function.locallyFinsuppWithin.single w (1 : ℚ)) ↔ z ∈ S)
      (l : S → OpenPartialHomeomorph (ComplexPoint X) (Fin n → ℂ))
      (hl : ∀ z : S, ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (l z) (l z).source)
      (hlhol : ∀ z : S, ∀ j, (f4_analytification X).IsHolFun (fun a : (l z).source => l z a.1 j))
      (hxl : ∀ z : S, z.1.1 ∈ (l z).source)
      (β : RelativeCohomology ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint (gagam_product X Y)))
          (a3b4_cycleSupport (gagam_product X Y).hom (Function.locallyFinsuppWithin.single w (1 : ℚ)))ᶜ)
          (2 * (n + (q + 1))))
      (hβ : a3b4_IsCycleClass (gagam_product X Y).hom
        (Function.locallyFinsuppWithin.single w (1 : ℚ)) (n + (q + 1)) β),
      let k := 2 * n + ((2 * q + 1) + 1)
      let R := productSupportEnlargement (TopCat.of (ComplexPoint X)) (TopCat.of (Fin (q + 1) → ℂ))
        (S : Set (ComplexPoint X × (Fin (q + 1) → ℂ))) {0} hS0
      let v := rightRelativeCrossHomologyPositive (TopCat.of (ComplexPoint X)) (puncturedPair ℂ (q + 1))
        (2 * n) (2 * q + 1) ⟨n, by omega⟩ (by omega)
        (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX)
        (by convert standardComplexLocalClass ℚ (q + 1) using 1 <;> omega)
      relativeCohomologyEquivDualHomology ℚ _ (2 * (n + (q + 1)))
        (relativeCohomologyMap ℚ (2 * (n + (q + 1)))
          (a3b4_supportPairMap (TopCat.ofHom F) (S : Set (ComplexPoint X × (Fin (q + 1) → ℂ)))
            (a3b4_cycleSupport (gagam_product X Y).hom (Function.locallyFinsuppWithin.single w (1 : ℚ)))
            (fun z hz => (hF z).mp hz)) β)
        ((show k = 2 * (n + (q + 1)) by dsimp [k]; omega) ▸ relativeHomologyMap ℚ k R v) = (S.card : ℚ) := by
  obtain ⟨B, hB, hwB, hnormal⟩ := projection_prime_normal_charts_off_boundary X Y w hdeg
  refine ⟨B, hB, hwB, ?_⟩
  intro x hxS hxB r e hS he hx hx0 V hV ρ hρ hball
  dsimp only
  intro S hS0 hF l hl hlhol hxl β hβ
  let D := compressedNormalDiskMap r (q + 1) e
    (a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ)))
    hS x V hV ρ hρ hball
  let F : C(ComplexPoint X × (Fin (q + 1) → ℂ), ComplexPoint (gagam_product X Y)) :=
    ⟨fun z => (complexPointProdHomeomorph X Y).symm (z.1, D z.2),
      (complexPointProdHomeomorph X Y).symm.continuous.comp
        (continuous_fst.prodMk (D.continuous.comp continuous_snd))⟩
  have hD0 : D 0 = x := compressedNormalDiskMap_zero r (q + 1) e _ hS x hx hx0 V hV ρ hρ hball
  have hzero (z : S) : z.1.2 = 0 := hS0 z.1 z.2
  have hpoint (z : S) : F z.1 = (complexPointProdHomeomorph X Y).symm (z.1.1, x) := by
    change (complexPointProdHomeomorph X Y).symm (z.1.1, D z.1.2) = _
    rw [hzero z, hD0]
  have hsupport (z : S) : (complexPointProdHomeomorph X Y).symm (z.1.1, x) ∈
      cycleComponentSupport (gagam_product X Y) w := by
    rw [← prime_cycle_analytic_support]
    rw [← hpoint z]
    exact (hF z.1).mpr z.2
  have hex := fun z : S => hnormal x hxS hxB n r (q + 1) (l z) (hlhol z)
    e hS he hx hx0 z.1.1 (hxl z) (hsupport z)
  choose C hC htrans using hex
  let L := fun z : S => projectionSliceSourceChart n (q + 1) (l z)
  have hL (z : S) : ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (q + 1) → ℂ))
      𝓘(ℂ, Fin (n + (q + 1)) → ℂ) ω (L z) (L z).source :=
    projectionSliceSourceChart_contMDiffOn n (q + 1) (l z) (hl z)
  have hxL (z : S) : z.1 ∈ (L z).source := ⟨⟨hxl z, trivial⟩, trivial⟩
  have hder (z : S) : ∃ A : Matrix (Fin (n + (q + 1))) (Fin (n + (q + 1))) ℂ,
      A.det ≠ 0 ∧ HasFDerivAt
        (fun v => ((C z).chart (F (chartModelEmbedding (n + (q + 1)) (L z) z.1 (hxL z) v))).2)
        (A.mulVecLin.toContinuousLinearMap : (Fin (n + (q + 1)) → ℂ) →L[ℂ] (Fin (n + (q + 1)) → ℂ)) 0 := by
    rcases z with ⟨⟨a, b⟩, hz⟩
    have hb : b = 0 := hS0 (a, b) hz
    subst b
    exact projection_slice_normal_derivative (complexPointProdHomeomorph X Y) n r (q + 1)
      (C ⟨(a, 0), hz⟩).tangentDim (l ⟨(a, 0), hz⟩) e (C ⟨(a, 0), hz⟩).chart
      _ hS x V hV ρ hρ hball a (hxL ⟨(a, 0), hz⟩) (htrans ⟨(a, 0), hz⟩)
  choose A hA hd using hder
  have hCp (z : S) : F z.1 = (C z).point := (hpoint z).trans (hC z).symm
  have hev := canonical_cross_finite_transverse_evaluation X n q hX hn
    (Z := (gagam_product X Y).left) (s := (gagam_product X Y).hom)
    (Function.locallyFinsuppWithin.single w (1 : ℚ)) F S hS0 hF L hL hxL C hCp A hA hd β hβ
  have hmult (z : S) : a3b4_multiplicity (gagam_product X Y).hom
      (Function.locallyFinsuppWithin.single w (1 : ℚ)) (F z.1) = 1 := by
    apply prime_cycle_analytic_multiplicity
    rw [← prime_cycle_analytic_support]
    exact (hF z.1).mpr z.2
  have hsum : (∑ z : S, a3b4_multiplicity (gagam_product X Y).hom
      (Function.locallyFinsuppWithin.single w (1 : ℚ)) (F z.1)) = (S.card : ℚ) := by
    calc
      _ = ∑ _z : S, (1 : ℚ) := Finset.sum_congr rfl (fun z _ => hmult z)
      _ = _ := by simp
  exact hev.trans hsum

end HodgeLean.Foundations.Motives
