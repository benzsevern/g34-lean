module

public import HodgeLean.Foundations.Motives.CorrespondenceManifoldTransversePoint
public import HodgeLean.Foundations.Motives.CorrespondenceManifoldFiniteSupportEvaluation

@[expose] public section

/-! # Actual transverse finite evaluations on arbitrary manifold sources -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A finite transverse pullback on an arbitrary manifold evaluates the
original cycle coclass as the sum of its actual local multiplicities.
Source: Fulton, Intersection Theory, §§7.1, 8.2; Hatcher, Algebraic Topology, Lemma 3.27. -/
theorem manifold_transverse_finite_pullback_evaluation
    {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    {γ : AlgebraicCycle Z ℚ} {c : ℕ}
    {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (hdim : Module.finrank ℝ E = 2 * c)
    (F : C(M, ComplexPoint (Over.mk q))) (S : Finset M)
    (hS : ∀ y, F y ∈ a3b4_cycleSupport q γ ↔ y ∈ S)
    (l : S → OpenPartialHomeomorph M (Fin c → ℂ)) (hl : ∀ x : S, x.1 ∈ (l x).source)
    (C : S → A3b4aGysinNormalChart q γ c) (hC : ∀ x : S, F x.1 = (C x).point)
    (A : S → Matrix (Fin c) (Fin c) ℂ) (hA : ∀ x, (A x).det ≠ 0)
    (hderiv : ∀ x : S, HasFDerivAt
      (fun v => ((C x).chart (F (chartModelEmbedding c (l x) x.1 (hl x) v))).2)
      ((A x).mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0)
    (w : S → ℚ)
    (α : RelativeHomology ℚ (TopPair.ofSubset (X := TopCat.of M) (S : Set M)ᶜ) (2 * c))
    (hα : ∀ x : S, relativeHomologyMap ℚ (2 * c)
      (supportInclusionPairMap (TopCat.of M) (Set.singleton_subset_iff.mpr x.2)) α =
        w x • localClassOfChart c (l x) x.1 (hl x))
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := a3b4_an q) (a3b4_cycleSupport q γ)ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q γ c β) :
    relativeCohomologyEquivDualHomology ℚ _ (2 * c)
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap (TopCat.ofHom F) (S : Set M) (a3b4_cycleSupport q γ)
          (fun y hy => (hS y).mp hy)) β) α =
      ∑ x : S, w x * a3b4_multiplicity q γ (F x.1) := by
  classical
  have hex := fun x : S => manifold_transverse_point_normalCycle F S hS x
    (l x) (hl x) (C x) (hC x) (A x) (hA x) (hderiv x)
  choose z hz hzother hzmap using hex
  let G := a3b4_supportPairMap (TopCat.ofHom F) (S : Set M) (a3b4_cycleSupport q γ)
    (fun y hy => (hS y).mp hy)
  have he := manifold_finite_support_map_evaluation (E := E) (2 * c) hdim S _ G
    (fun x => localClassOfChart c (l x) x.1 (hl x)) z hz hzother
    (fun x => a3b4a_gysin_normalCycle (C x)) hzmap w α hα β
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap]
  refine he.trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [a3b4a_gysin_normalCycle_pairing (C x) β hβ, hC x]

end HodgeLean.Foundations.Motives
