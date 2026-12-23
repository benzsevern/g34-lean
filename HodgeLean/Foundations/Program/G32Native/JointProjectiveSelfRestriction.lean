module

public import HodgeLean.Foundations.Program.G32Native.JointProjectiveTubeConsumers
public import HodgeLean.Foundations.Program.SchoenCycleIntersectionDefs

@[expose] public section

/-! # Supported self-restriction on the retained immersion

The oriented tubular comparison is supplied by the selected projective presentation. The supported
class and the analytic dual conormal belong to the same immersion.
-/

open HodgeLean.Foundations.TubularEuler HodgeLean.Foundations.BundleThom
open scoped Manifold ContDiff

noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular Bundle TopologicalSpace
open HodgeLean.Foundations.Program HodgeLean.Adapters
namespace HodgeLean.Foundations.BundleThom

private theorem joint_projective_relativeToAbsolute_naturality
    {A B : TopPair} (f : A ⟶ B) (n : ℕ) (u : RelativeCohomology ℚ B n) :
    relativeCohomologyToAbsolute ℚ A n (relativeCohomologyMap ℚ n f u) =
      cohomologyMap ℚ n (TopPair.Hom.fst f) (relativeCohomologyToAbsolute ℚ B n u) := by
  have hdual := congrArg HomologicalComplex.linearDualMap
    (TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ) f)
  rw [HomologicalComplex.linearDualMap_comp, HomologicalComplex.linearDualMap_comp] at hdual
  have hhom := congrArg (fun a => HomologicalComplex.homologyMap a n) hdual
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hhom
  exact ConcreteCategory.congr_hom hhom u

#print axioms joint_projective_relativeToAbsolute_naturality

private theorem joint_projective_pullback_of_relative_eq
    {A B C : TopPair} {X : TopCat} (n : ℕ)
    (f : A ⟶ B) (g : A ⟶ C) (z : X ⟶ A.fst)
    (l : X ⟶ B.fst) (r : X ⟶ C.fst)
    (hl : z ≫ TopPair.Hom.fst f = l) (hr : z ≫ TopPair.Hom.fst g = r)
    (u : RelativeCohomology ℚ B n) (v : RelativeCohomology ℚ C n)
    (h : relativeCohomologyMap ℚ n f u = relativeCohomologyMap ℚ n g v) :
    cohomologyMap ℚ n l (relativeCohomologyToAbsolute ℚ B n u) =
      cohomologyMap ℚ n r (relativeCohomologyToAbsolute ℚ C n v) := by
  have heq := congrArg (fun a =>
    cohomologyMap ℚ n z (relativeCohomologyToAbsolute ℚ A n a)) h
  rw [joint_projective_relativeToAbsolute_naturality f,
    joint_projective_relativeToAbsolute_naturality g] at heq
  have hleft := LinearMap.congr_fun (cohomologyMap_comp ℚ n z (TopPair.Hom.fst f))
    (relativeCohomologyToAbsolute ℚ B n u)
  have hright := LinearMap.congr_fun (cohomologyMap_comp ℚ n z (TopPair.Hom.fst g))
    (relativeCohomologyToAbsolute ℚ C n v)
  rw [hl] at hleft
  rw [hr] at hright
  exact hleft.trans (heq.trans hright.symm)

set_option maxRecDepth 4000 in
/-- Self-restriction of the supplied normalized class equals the independent normal Euler.
Source: Bott–Tu, Differential Forms in Algebraic Topology, §6; Fulton,
Intersection Theory, §6.3, Corollary 6.3, algebraic analogue. -/
theorem joint_projective_selfRestriction_eq_bundleEuler
    (hNormalField : ∀ {Q W : Over (Spec ↧ℂ)} [IsIntegral Q.left]
      [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] [IsSeparated Q.hom]
      [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
      (ι : Q ⟶ W) [IsClosedImmersion ι.left] (k : ℕ)
      {V : Scheme} (v : V ⟶ W.left) [IsOpenImmersion v]
      (j : Q.left ⟶ V) [IsClosedImmersion j] (hj : j ≫ v = ι.left)
      [SmoothOfRelativeDimension k Q.hom]
      [SmoothOfRelativeDimension (k + k) (v ≫ W.hom)],
    letI : IsClosedImmersion (i1_smoothLift ι v j hj).left := by
      change IsClosedImmersion j
      infer_instance
    letI : SmoothOfRelativeDimension (k + k) (Over.mk (v ≫ W.hom)).hom :=
      ‹SmoothOfRelativeDimension (k + k) (v ≫ W.hom)›
    ∀ (hD : ∀ (A : V.Opens) (hA : IsAffineOpen A) (x : ComplexPoint Q)
      (hx : x ∈ Point.overOpen (j ⁻¹ᵁ A)) (z : ComplexPoint (Over.mk (v ≫ W.hom)))
      (hz : Point.map (i1_smoothLift ι v j hj) x ∈ (chartAt (Fin (k + k) → ℂ) z).source),
      Function.Injective (retainedAffineConormalDifferential (Over.mk (v ≫ W.hom)) Q (i1_smoothLift ι v j hj) (k + k) A hA x hx z hz) ∧
      Module.finrank ℂ (LinearMap.range
        (retainedAffineConormalDifferential (Over.mk (v ≫ W.hom)) Q (i1_smoothLift ι v j hj) (k + k) A hA x hx z hz)) = k)
    (g : ChartHermitianMetric (ComplexPoint (Over.mk (v ≫ W.hom))) (k + k)) (n : ℕ)
    (emb : ComplexPoint (Over.mk (v ≫ W.hom)) → EuclideanSpace ℝ (Fin n))
    (hemb : ContMDiff 𝓘(ℝ, Fin (k + k) → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ω emb),
    Nonempty (RetainedEuclideanNormalField ι k v j hj n emb g))
    {Q W : Over (Spec ↧ℂ)} [IsIntegral Q.left]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
    (ι : Q ⟶ W) [IsClosedImmersion ι.left] (k : ℕ)
    (c : s2e_supportedClass W (s2e_componentCycle ι ℚ) k)
    (hc : a3b4_IsCycleClass W.hom (s2e_componentCycle ι ℚ) k c)
    (V : Scheme) (v : V ⟶ W.left) [IsOpenImmersion v]
    (j : Q.left ⟶ V) [IsClosedImmersion j] (hj : j ≫ v = ι.left)
    [SmoothOfRelativeDimension k Q.hom]
    [SmoothOfRelativeDimension (k + k) (v ≫ W.hom)]
    [CompactSpace (ComplexPoint Q)] [T2Space (ComplexPoint Q)]
    [IsProjective W.hom] :
    s2e_normalEuler ι k c =
      i1_normalBundleEuler j k (v ≫ W.hom) (Over.w (i1_smoothLift ι v j hj)) := by
  have hcomparison := TubularEuler.joint_projective_support_comparison ι k v j hj
    -- Transfer only the conormal-rank predicate across the two instance proofs.
    (by
        intro Q W _ _ _ _ _ _ _ ι _ k V v _ j _ hj _ _ hD g n emb hemb
        exact hNormalField ι k v j hj
          (JointProjectiveNormalGerms.prop_args_transfer
            (fun (c : IsClosedImmersion (i1_smoothLift ι v j hj).left)
                (s : SmoothOfRelativeDimension (k + k) (Over.mk (v ≫ W.hom)).hom) =>
              ∀ (A : V.Opens) (hA : IsAffineOpen A) (x : ComplexPoint Q)
                (hx : x ∈ Point.overOpen (j ⁻¹ᵁ A)) (z : ComplexPoint (Over.mk (v ≫ W.hom)))
                (hz : Point.map (i1_smoothLift ι v j hj) x ∈ (chartAt (Fin (k + k) → ℂ) z).source),
                Function.Injective (retainedAffineConormalDifferential (Over.mk (v ≫ W.hom)) Q
                  (i1_smoothLift ι v j hj) (k + k) A hA x hx z hz) ∧
                Module.finrank ℂ (LinearMap.range (retainedAffineConormalDifferential
                  (Over.mk (v ≫ W.hom)) Q (i1_smoothLift ι v j hj) (k + k) A hA x hx z hz)) = k)
            _ _ _ _ hD) g n emb hemb) c hc
  letI (x : ComplexPoint Q) : TopologicalSpace (i1_normalFibre j x) :=
    i1_normalFibreTopology j x
  letI : TopologicalSpace (TotalSpace (Fin k → ℂ) (i1_normalFibre j)) :=
    i1_normalTotalTopology j k
  let N := i1_analyticNormal j k (v ≫ W.hom) (Over.w (i1_smoothLift ι v j hj))
  letI := N.fiberBundle
  letI := N.vectorBundle
  obtain ⟨U, T, h, hU, hzero, hs, hclass⟩ :=
    hcomparison
  let z : C(ComplexPoint Q, U) :=
    ⟨fun x => ⟨zeroSection (Fin k → ℂ) (i1_normalFibre j) x, hU x⟩,
      (i1_zeroSection k (i1_normalFibre j)).continuous.subtype_mk _⟩
  let f := i1_neighbourhoodPairMap k (i1_normalFibre j) U
    (X := TopCat.of (ComplexPoint W))
    (a3b4_cycleSupport W.hom (s2e_componentCycle ι ℚ))
    (i1_tubularAmbientMap v j k U T h) (fun a ha hm => ha ((hs a).mp hm))
  have hfac : i1_smoothLift ι v j hj ≫ Over.homMk v rfl = ι := by
    apply Over.OverMorphism.ext
    exact hj
  have hleft : TopCat.ofHom z ≫ TopPair.Hom.fst f =
      TopCat.ofHom (Point.continuousMap ι) := by
    apply ConcreteCategory.hom_ext
    intro x
    change Point.map (Over.homMk v rfl) (h (z x)).1 = Point.map ι x
    change Point.map (Over.homMk v rfl)
      (h ⟨zeroSection (Fin k → ℂ) (i1_normalFibre j) x, hU x⟩).1 = _
    rw [hzero x (hU x)]
    change Point.map (i1_smoothLift ι v j hj ≫ Over.homMk v rfl) x = _
    rw [hfac]
  have hright : TopCat.ofHom z ≫
      TopPair.Hom.fst (i1_neighbourhoodInclusion k (i1_normalFibre j) U) =
      TopCat.ofHom (i1_zeroSection k (i1_normalFibre j)) := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  exact joint_projective_pullback_of_relative_eq (2 * k) f
    (i1_neighbourhoodInclusion k (i1_normalFibre j) U) (TopCat.ofHom z)
    (TopCat.ofHom (Point.continuousMap ι)) (TopCat.ofHom (i1_zeroSection k (i1_normalFibre j)))
    hleft hright c (i1_bundleThom k (i1_normalFibre j)) hclass

#print axioms joint_projective_selfRestriction_eq_bundleEuler

end HodgeLean.Foundations.BundleThom
