module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalFiniteCrossOrientation
public import HodgeLean.Foundations.Motives.CorrespondenceManifoldTransverseFiniteEvaluation

@[expose] public section

/-! # Finite transverse evaluation of the original canonical top cross -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular HodgeLean.Adapters HodgeLean.RealDefs
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original canonical top cross has one contribution from each actual
transverse point of a finite zero-normal support.
Source: Fulton, Intersection Theory, §§7.1, 8.2; Hatcher, Algebraic Topology, §3.3. -/
theorem canonical_cross_finite_transverse_evaluation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n q : ℕ) [SmoothOfRelativeDimension n X.hom] (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    {Z : Scheme.{0}} {s : Z ⟶ Spec (CommRingCat.of ℂ)}
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (γ : AlgebraicCycle Z ℚ)
    (F : C(ComplexPoint X × (Fin (q + 1) → ℂ), ComplexPoint (Over.mk s)))
    (S : Finset (ComplexPoint X × (Fin (q + 1) → ℂ)))
    (hS : ∀ y ∈ S, y.2 ∈ ({0} : Set (Fin (q + 1) → ℂ)))
    (hF : ∀ y, F y ∈ a3b4_cycleSupport s γ ↔ y ∈ S)
    (l : S → OpenPartialHomeomorph (ComplexPoint X × (Fin (q + 1) → ℂ)) (Fin (n + (q + 1)) → ℂ))
    (hl : ∀ y : S, ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (q + 1) → ℂ))
      𝓘(ℂ, Fin (n + (q + 1)) → ℂ) ω (l y) (l y).source)
    (hx : ∀ y : S, y.1 ∈ (l y).source)
    (C : S → A3b4aGysinNormalChart s γ (n + (q + 1)))
    (hC : ∀ y : S, F y.1 = (C y).point)
    (A : S → Matrix (Fin (n + (q + 1))) (Fin (n + (q + 1))) ℂ)
    (hA : ∀ y, (A y).det ≠ 0)
    (hderiv : ∀ y : S, HasFDerivAt
      (fun v => ((C y).chart (F (chartModelEmbedding (n + (q + 1)) (l y) y.1 (hx y) v))).2)
      ((A y).mulVecLin.toContinuousLinearMap : (Fin (n + (q + 1)) → ℂ) →L[ℂ] (Fin (n + (q + 1)) → ℂ)) 0)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := a3b4_an s) (a3b4_cycleSupport s γ)ᶜ) (2 * (n + (q + 1))))
    (hβ : a3b4_IsCycleClass s γ (n + (q + 1)) β) :
    let k := 2 * n + ((2 * q + 1) + 1)
    let R := productSupportEnlargement (TopCat.of (ComplexPoint X)) (TopCat.of (Fin (q + 1) → ℂ))
      (S : Set (ComplexPoint X × (Fin (q + 1) → ℂ))) {0} hS
    let v := rightRelativeCrossHomologyPositive (TopCat.of (ComplexPoint X)) (puncturedPair ℂ (q + 1))
      (2 * n) (2 * q + 1) ⟨n, by omega⟩ (by omega)
      (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX)
      (by convert standardComplexLocalClass ℚ (q + 1) using 1 <;> omega)
    relativeCohomologyEquivDualHomology ℚ _ (2 * (n + (q + 1)))
      (relativeCohomologyMap ℚ (2 * (n + (q + 1)))
        (a3b4_supportPairMap (TopCat.ofHom F) (S : Set (ComplexPoint X × (Fin (q + 1) → ℂ)))
          (a3b4_cycleSupport s γ) (fun y hy => (hF y).mp hy)) β)
      ((show k = 2 * (n + (q + 1)) by dsimp [k]; omega) ▸ relativeHomologyMap ℚ k R v) =
        ∑ y : S, a3b4_multiplicity s γ (F y.1) := by
  classical
  letI : ChartedSpace ((Fin n → ℂ) × (Fin (q + 1) → ℂ)) (ComplexPoint X × (Fin (q + 1) → ℂ)) :=
    prodChartedSpace (Fin n → ℂ) (ComplexPoint X) (Fin (q + 1) → ℂ) (Fin (q + 1) → ℂ)
  have hdim : Module.finrank ℝ ((Fin n → ℂ) × (Fin (q + 1) → ℂ)) = 2 * (n + (q + 1)) := by
    simp only [Module.finrank_prod, finrank_real_of_complex, Module.finrank_pi, Fintype.card_fin]
    omega
  have ho := canonicalTopCycleChain_finite_cross_point_orientation X n q hX hn S hS l hl hx
  have he := manifold_transverse_finite_pullback_evaluation hdim F S hF l hx C hC A hA hderiv
    (fun _ => (1 : ℚ)) _ (fun y => by simpa only [one_smul] using ho y) β hβ
  simpa only [one_mul] using he

end HodgeLean.Foundations.Motives
