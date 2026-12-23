module

public import HodgeLean.Foundations.Motives.CorrespondenceCompressedTraceChartCap
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSupportedTraceDegreePositive
public import HodgeLean.Foundations.Motives.CorrespondenceLocalChartCoordinates
public import HodgeLean.Foundations.Motives.CorrespondenceProjectionPrimeSliceDegree
public import HodgeLean.Foundations.Motives.CorrespondenceProjectionSliceFiniteSupport
public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportComparisonPair
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCohomologyDegreeTransport

@[expose] public section

/-! # Actual positive-degree projection caps away from the algebraic boundary
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Away from an algebraic boundary omitting the image generic point, the
original supported projection trace has the residue-degree coefficient in
every specified positive-codimension holomorphic chart cap.
Source: Fulton, Intersection Theory, Proposition 7.1 and Example 7.1.10; §1.4;
Hatcher, Algebraic Topology, §3.2. -/
theorem canonical_prime_projection_positive_cap_off_boundary
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n q : ℕ) [SmoothOfRelativeDimension n X.hom]
    (hX : dim X.left = n) (hn : 0 < n)
    (w : (gagam_product X Y).left)
    (hdeg : a1p_degree (CartesianMonoidalCategory.snd X Y).left w ≠ 0) :
    let Γ := a3b4_cycleSupport (gagam_product X Y).hom
      (Function.locallyFinsuppWithin.single w (1 : ℚ))
    let T := (complexPointProdHomeomorph X Y) '' Γ
    let S := a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single
      ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ))
    ∃ B : Closeds Y.left,
      (B : Set Y.left) ⊆ closure ({(CartesianMonoidalCategory.snd X Y).left w} : Set Y.left) ∧
      (CartesianMonoidalCategory.snd X Y).left w ∉ B ∧
      ∀ (δ : RelativeCohomology ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint (gagam_product X Y))) Γᶜ)
        (2 * (n + (q + 1)))),
      a3b4_IsCycleClass (gagam_product X Y).hom
        (Function.locallyFinsuppWithin.single w (1 : ℚ)) (n + (q + 1)) δ →
      ∀ (hTS : ∀ a ∈ T, a.2 ∈ S) (x : ComplexPoint Y),
      ∀ (hxS : x ∈ cycleComponentSupport Y ((CartesianMonoidalCategory.snd X Y).left w)),
      x.underlying ∉ B → ∀ (r : ℕ) (hY : dim Y.left = (q + 1) + r)
      (e : OpenPartialHomeomorph (ComplexPoint Y) ((Fin r → ℂ) × (Fin (q + 1) → ℂ)))
      (hx : x ∈ e.source)
      (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0),
      a3b4_IsHolChart Y.hom e →
      let W := flattenedSupportNeighborhood (Fin r → ℂ) (q + 1) e x hx
      ambientChartCanonicalCapLinear Y (q + 1) r hY e x hx
        ((hS x hx).mp (by
          change x ∈ a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single
            ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ))
          rwa [prime_cycle_analytic_support])) S hS W
        (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) (q + 1) e x hx)
        W.isOpen (mem_flattenedSupportNeighborhood (Fin r → ℂ) (q + 1) e x hx)
        (canonicalSupportedProductTraceDegree X n hX hn (TopCat.of (ComplexPoint Y))
          T S hTS (2 * (q + 1)) (2 * (n + (q + 1))) (by omega)
          (relativeCohomologyMap ℚ (2 * (n + (q + 1)))
            (productSupportComparisonPair X Y Γ) δ)) =
        (a1p_degree (CartesianMonoidalCategory.snd X Y).left w : ℚ) •
          standardComplexLocalClass ℚ r := by
  dsimp only
  obtain ⟨B₁, hB₁, hwB₁, hev⟩ :=
    projection_prime_compressed_slice_degree_off_boundary X Y n q hX hn w (Nat.pos_of_ne_zero hdeg)
  obtain ⟨B₂, hB₂, hwB₂, hfinite⟩ :=
    projection_prime_compressed_slice_finite_support_off_boundary X Y w hdeg
  refine ⟨B₁ ⊔ B₂, ?_, ?_, ?_⟩
  · intro y hy
    rcases hy with hy | hy
    · exact hB₁ hy
    · exact hB₂ hy
  · intro hy
    rcases hy with hy | hy
    · exact hwB₁ hy
    · exact hwB₂ hy
  intro δ hδ hTS x hxS hxB r hY e hx hS he
  let Γ := a3b4_cycleSupport (gagam_product X Y).hom
    (Function.locallyFinsuppWithin.single w (1 : ℚ))
  let T := (complexPointProdHomeomorph X Y) '' Γ
  let S := a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single
    ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ))
  have hxS' : x ∈ S := by
    change x ∈ a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single
      ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ))
    rwa [prime_cycle_analytic_support]
  have hx0 : (e x).2 = 0 := (hS x hx).mp hxS'
  let W := flattenedSupportNeighborhood (Fin r → ℂ) (q + 1) e x hx
  obtain ⟨V, hV, hVo, h0V, _, _⟩ := a3b4a_gysin_normalClass_from_small_disk
    e S hS x hx hx0 W W.isOpen (mem_flattenedSupportNeighborhood (Fin r → ℂ) (q + 1) e x hx)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hVo 0 h0V
  have hxB₁ : x.underlying ∉ B₁ := fun h => hxB (Or.inl h)
  have hxB₂ : x.underlying ∉ B₂ := fun h => hxB (Or.inr h)
  obtain ⟨A, hFA, hA0, _⟩ := hfinite hTS x hxS' hxB₂ r (q + 1) e hS hx hx0 V
    (fun v hv => (hV v hv).1) ρ hρ hball
  let l := fun z : A => localChart X n z.1.1
  have hl (z : A) : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (l z) (l z).source :=
    contMDiffOn_chart (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) (x := z.1.1)
  have hlhol (z : A) (j : Fin n) : (f4_analytification X).IsHolFun
      (fun a : (l z).source => l z a.1 j) := localChart_holomorphic_coordinates X n z.1.1 j
  have hxl (z : A) : z.1.1 ∈ (l z).source := mem_localChart_source X n z.1.1
  have hvalue := hev x hxS hxB₁ r e hS he hx hx0 V
    (fun v hv => (hV v hv).1) ρ hρ hball A hA0 hFA l hl hlhol hxl δ hδ
  let D := compressedNormalDiskPair r (q + 1) e S hS x V
    (fun v hv => (hV v hv).1) ρ hρ hball
  let F : C(ComplexPoint X × (Fin (q + 1) → ℂ), ComplexPoint X × ComplexPoint Y) :=
    ⟨fun z => (z.1, D.hom.right z.2),
      continuous_fst.prodMk (D.hom.right.hom.continuous.comp continuous_snd)⟩
  let F' : C(ComplexPoint X × (Fin (q + 1) → ℂ), ComplexPoint (gagam_product X Y)) :=
    ⟨fun z => (complexPointProdHomeomorph X Y).symm (z.1, D.hom.right z.2),
      (complexPointProdHomeomorph X Y).symm.continuous.comp F.continuous⟩
  have hFprod : ∀ z, F z ∈ T → z ∈ (A : Set (ComplexPoint X × (Fin (q + 1) → ℂ))) := by
    intro z hz
    apply (hFA z).mp
    exact (Set.mem_image_equiv (f := (complexPointProdHomeomorph X Y).toEquiv)).mp hz
  let J := a3b4_supportPairMap (TopCat.ofHom F) (A : Set _) T hFprod
  let J' := a3b4_supportPairMap (TopCat.ofHom F') (A : Set _) Γ (fun z hz => (hFA z).mp hz)
  have hpair : J ≫ productSupportComparisonPair X Y Γ = J' := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext z
      apply Subtype.ext
      rfl
    · ext z
      rfl
  let k := 2 * n + ((2 * q + 1) + 1)
  let m := 2 * (n + (q + 1))
  have hm : k = m := by dsimp [k, m]; omega
  let β := relativeCohomologyMap ℚ m (productSupportComparisonPair X Y Γ) δ
  let βk : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × ComplexPoint Y)) Tᶜ) k :=
    hm.symm ▸ β
  have hβ : relativeCohomologyMap ℚ k J βk = hm.symm ▸ relativeCohomologyMap ℚ m J' δ := by
    dsimp only [βk]
    rw [relativeCohomologyMap_degree_transport]
    congr 1
    dsimp only [β]
    rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hpair]
  have hcap := canonicalSupportedProductTracePositive_compressed_chart_cap
    X Y n q r hX hn hY T S hTS βk e x hx hx0 hS he V hV ρ hρ hball
    (A : Set (ComplexPoint X × (Fin (q + 1) → ℂ))) hA0 (by
      intro z hz
      exact hFprod z hz)
  dsimp only at hcap
  change _ = (relativeCohomologyEquivDualHomology ℚ _ k
    (relativeCohomologyMap ℚ k J βk) _) • standardComplexLocalClass ℚ r at hcap
  rw [hβ, relativePairing_degree_transport_left _ k m hm] at hcap
  let L := ambientChartCanonicalCapLinear Y (q + 1) r hY e x hx hx0 S hS W
    (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) (q + 1) e x hx)
    W.isOpen (mem_flattenedSupportNeighborhood (Fin r → ℂ) (q + 1) e x hx)
  have htrace := canonicalSupportedProductTraceDegree_positive X n hX hn
    (TopCat.of (ComplexPoint Y)) T S hTS (2 * q + 1) m hm β
  exact (congrArg (fun a => L a) htrace).trans
    (hcap.trans (congrArg (fun a : ℚ => a • standardComplexLocalClass ℚ r) hvalue))

example := canonical_top_cross_disk_local_orientation_aux_scale_mutation

end HodgeLean.Foundations.Motives
