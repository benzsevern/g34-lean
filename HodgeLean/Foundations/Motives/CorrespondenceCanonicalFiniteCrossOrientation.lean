module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalCrossLocalOrientation
public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportEnlargement
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeHomologyDegreeTransport

@[expose] public section

/-! # Point coefficients of the original canonical cross on a finite support -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restricting the original canonical top cross to any finite zero-normal
support retains coefficient one in every analytic chart at every support point.
Source: Griffiths--Harris, Principles of Algebraic Geometry, §0.4; Hatcher, Algebraic Topology, §3.3. -/
theorem canonicalTopCycleChain_finite_cross_point_orientation
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n q : ℕ) [SmoothOfRelativeDimension n X.hom] (hX : dim X.left = n) (hn : 0 < n)
    (S : Finset (ComplexPoint X × (Fin (q + 1) → ℂ)))
    (hS : ∀ y ∈ S, y.2 ∈ ({0} : Set (Fin (q + 1) → ℂ)))
    (e : S → OpenPartialHomeomorph (ComplexPoint X × (Fin (q + 1) → ℂ)) (Fin (n + (q + 1)) → ℂ))
    (he : ∀ y : S, ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (q + 1) → ℂ))
      𝓘(ℂ, Fin (n + (q + 1)) → ℂ) ω (e y) (e y).source)
    (hx : ∀ y : S, y.1 ∈ (e y).source) :
    let A := TopCat.of (ComplexPoint X)
    let V := TopCat.of (Fin (q + 1) → ℂ)
    let k := 2 * n + ((2 * q + 1) + 1)
    let R := productSupportEnlargement A V (S : Set (ComplexPoint X × (Fin (q + 1) → ℂ))) {0} hS
    let v := rightRelativeCrossHomologyPositive A (puncturedPair ℂ (q + 1)) (2 * n) (2 * q + 1)
      ⟨n, by omega⟩ (by omega) (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX)
      (by convert standardComplexLocalClass ℚ (q + 1) using 1 <;> omega)
    ∀ y : S, relativeHomologyMap ℚ (2 * (n + (q + 1)))
      (supportInclusionPairMap (TopCat.of (ComplexPoint X × (Fin (q + 1) → ℂ)))
        (Set.singleton_subset_iff.mpr y.2))
      ((show k = 2 * (n + (q + 1)) by dsimp [k]; omega) ▸ relativeHomologyMap ℚ k R v) =
        localClassOfChart (n + (q + 1)) (e y) y.1 (hx y) := by
  dsimp only
  intro y
  rcases y with ⟨⟨a, b⟩, hy⟩
  have hb : b = 0 := hS (a, b) hy
  subst b
  let A := TopCat.of (ComplexPoint X)
  let V := TopCat.of (Fin (q + 1) → ℂ)
  let k := 2 * n + ((2 * q + 1) + 1)
  let hd : k = 2 * (n + (q + 1)) := by dsimp [k]; omega
  let R := productSupportEnlargement A V (S : Set (ComplexPoint X × (Fin (q + 1) → ℂ))) {0} hS
  let J := supportInclusionPairMap (TopCat.of (ComplexPoint X × (Fin (q + 1) → ℂ)))
    (Set.singleton_subset_iff.mpr hy)
  let R₀ : rightProductPair A (puncturedPair ℂ (q + 1)) ⟶ pointComplementPair (a, (0 : Fin (q + 1) → ℂ)) :=
    (rightProductPairSubsetIso A V ({0}ᶜ)).hom ≫
      TopPair.ofSubsetHom (𝟙 _) (by
        intro y hy hpoint
        have hy0 : y.2 ≠ 0 := hy
        exact hy0 (congrArg Prod.snd hpoint))
  let v := rightRelativeCrossHomologyPositive A (puncturedPair ℂ (q + 1)) (2 * n) (2 * q + 1)
    ⟨n, by omega⟩ (by omega) (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX)
    (by convert standardComplexLocalClass ℚ (q + 1) using 1 <;> omega)
  have hpair : R ≫ J = R₀ := by
    apply MorphismProperty.Arrow.Hom.ext <;> ext z <;> rfl
  have hpoint : relativeHomologyMap ℚ k J (relativeHomologyMap ℚ k R v) =
      relativeHomologyMap ℚ k R₀ v := by
    have hh := congrArg (fun f => relativeHomologyMap ℚ k f v) hpair
    simp only [relativeHomologyMap_comp, LinearMap.comp_apply] at hh
    with_unfolding_all exact hh
  have hnat := relativeHomologyMap_degree_transport _ _ J k (2 * (n + (q + 1))) hd
    (relativeHomologyMap ℚ k R v)
  have hpoint' := congrArg (fun z : RelativeHomology ℚ (pointComplementPair (a, (0 : Fin (q + 1) → ℂ))) k => hd ▸ z) hpoint
  exact hnat.trans (hpoint'.trans (canonical_top_cross_disk_local_orientation_aux X n q
    (n + (q + 1)) hX hn rfl a (e ⟨(a, 0), hy⟩) (he ⟨(a, 0), hy⟩) (hx ⟨(a, 0), hy⟩)))

end HodgeLean.Foundations.Motives
