module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionPrimeSliceEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceProjectionSupportFibreCardinality
public import HodgeLean.Foundations.Motives.CorrespondenceFiniteSliceFibreCardinality

@[expose] public section

/-! # Original transverse prime slices have their original residue degree
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

/-- The original canonical cross evaluates the original prime coclass to
its residue degree on every actual transverse compressed slice off a boundary.
Source: Fulton, Intersection Theory, Proposition 7.1 and Example 7.1.10; §1.4. -/
theorem projection_prime_compressed_slice_degree_off_boundary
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
        ((show k = 2 * (n + (q + 1)) by dsimp [k]; omega) ▸ relativeHomologyMap ℚ k R v) = (a1p_degree (CartesianMonoidalCategory.snd X Y).left w : ℚ) := by
  obtain ⟨B₁, hB₁, hwB₁, hev⟩ :=
    projection_prime_compressed_slice_evaluation_off_boundary X Y n q hX hn w hdeg
  obtain ⟨B₂, hB₂, hwB₂, hcard⟩ :=
    projection_prime_support_fibre_cardinality_off_boundary X Y w (Nat.ne_of_gt hdeg)
  refine ⟨B₁ ⊔ B₂, ?_, ?_, ?_⟩
  · intro y hy
    rcases hy with hy | hy
    · exact hB₁ hy
    · exact hB₂ hy
  · intro hy
    rcases hy with hy | hy
    · exact hwB₁ hy
    · exact hwB₂ hy
  intro x hxS hxB r e hS he hx hx0 V hV ρ hρ hball
  dsimp only
  intro S hS0 hF l hl hlhol hxl β hβ
  have hxB₁ : x.underlying ∉ B₁ := fun h => hxB (Or.inl h)
  have hxB₂ : x.underlying ∉ B₂ := fun h => hxB (Or.inr h)
  have hev' := hev x hxS hxB₁ r e hS he hx hx0 V hV ρ hρ hball
    S hS0 hF l hl hlhol hxl β hβ
  let D := compressedNormalDiskMap r (q + 1) e
    (a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single
      ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ)))
    hS x V hV ρ hρ hball
  let F : ComplexPoint X × (Fin (q + 1) → ℂ) → ComplexPoint (gagam_product X Y) :=
    fun z => (complexPointProdHomeomorph X Y).symm (z.1, D z.2)
  let Γ := a3b4_cycleSupport (gagam_product X Y).hom
    (Function.locallyFinsuppWithin.single w (1 : ℚ))
  have hD0 : D 0 = x := compressedNormalDiskMap_zero r (q + 1) e _ hS x hx hx0 V hV ρ hρ hball
  have hfin := finite_slice_fibre_cardinality (0 : Fin (q + 1) → ℂ) F Γ S
    (fun z hz => hS0 z hz) hF
  have hsets : {a : ComplexPoint X | F (a, 0) ∈ Γ} =
      {a : ComplexPoint X | (a, x) ∈ (complexPointProdHomeomorph X Y) '' Γ} := by
    ext a
    change (complexPointProdHomeomorph X Y).symm (a, D 0) ∈ Γ ↔ _
    rw [hD0]
    exact (Set.mem_image_equiv (f := (complexPointProdHomeomorph X Y).toEquiv)).symm
  rw [hsets] at hfin
  have hxS' : x ∈ a3b4_cycleSupport Y.hom
      (Function.locallyFinsuppWithin.single ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ)) := by
    rwa [prime_cycle_analytic_support]
  have hdegcard : S.card = a1p_degree (CartesianMonoidalCategory.snd X Y).left w :=
    hfin.trans (hcard x hxS' hxB₂)
  exact hev'.trans (congrArg (fun k : ℕ => (k : ℚ)) hdegcard)

-- Independent scale test for the original nonzero canonical cross used above.
example := canonical_top_cross_disk_local_orientation_aux_scale_mutation

end HodgeLean.Foundations.Motives
