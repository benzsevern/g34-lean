module

public import HodgeLean.Foundations.Program.G32Native.JointProjectiveSelfRestriction
public import HodgeLean.Foundations.Program.G32Native.RetainedEuclideanNormalField

/-!
# The retained normal field in the self-restriction binder

Step 1a of the split proof of `supplierTowerZero_normalEuler_comparison`:
`TubularEuler.retained_euclidean_normal_field_aux` fills the normal-field hypothesis of
`BundleThom.joint_projective_selfRestriction_eq_bundleEuler`; and the analytic normal Euler class depends on the
structure map only through its value. Nothing about a tower is used.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular Bundle
open scoped Manifold ContDiff
open HodgeLean.Adapters HodgeLean.RealDefs
open HodgeLean.Foundations.TubularEuler HodgeLean.Foundations.BundleThom

namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

set_option maxRecDepth 4000 in
/-- **The retained normal field inhabits the self-restriction binder.** The `hNormalField`
hypothesis of `BundleThom.joint_projective_selfRestriction_eq_bundleEuler` holds for every closed
immersion, by `TubularEuler.retained_euclidean_normal_field_aux` (the conormal-rank predicate is
moved across the two instance proofs of the binder). Source: Lee, Introduction to Smooth Manifolds,
2nd ed. (2013), Thm. 6.24 (normal bundle, citation not checked against the text); Hirsch,
Differential Topology (1976), Ch. 4 §5 (tubular neighbourhoods, citation not checked against the
text). -/
theorem supplierTowerZero_retained_normal_field :
    ∀ {Q W : Over (Spec ↧ℂ)} [IsIntegral Q.left]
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
      Function.Injective (retainedAffineConormalDifferential (Over.mk (v ≫ W.hom)) Q
        (i1_smoothLift ι v j hj) (k + k) A hA x hx z hz) ∧
      Module.finrank ℂ (LinearMap.range (retainedAffineConormalDifferential
        (Over.mk (v ≫ W.hom)) Q (i1_smoothLift ι v j hj) (k + k) A hA x hx z hz)) = k)
    (g : ChartHermitianMetric (ComplexPoint (Over.mk (v ≫ W.hom))) (k + k)) (n : ℕ)
    (emb : ComplexPoint (Over.mk (v ≫ W.hom)) → EuclideanSpace ℝ (Fin n))
    (hemb : ContMDiff 𝓘(ℝ, Fin (k + k) → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ω emb),
    Nonempty (TubularEuler.RetainedEuclideanNormalField ι k v j hj n emb g) := by
  intro Q W _ _ _ _ _ _ _ ι _ k V v _ j _ hj _ _ hD g n emb hemb
  exact TubularEuler.retained_euclidean_normal_field_aux ι k v j hj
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
      _ _ _ _ hD) g n emb hemb

#print axioms supplierTowerZero_retained_normal_field

/-- The Euler class of the analytic normal bundle of `j` depends on the structure map of the target only through
its value: equal structure maps give equal Euler classes. Source: Bott–Tu, Differential Forms in Algebraic
Topology (1982), §6 (Euler class of a vector bundle, citation not checked against the text). -/
theorem supplierTowerZero_normalBundleEuler_base_congr {Q : Over (Spec ↧ℂ)} {V : Scheme}
    (j : Q.left ⟶ V) (k : ℕ) [IsClosedImmersion j] [SmoothOfRelativeDimension k Q.hom]
    {s t : V ⟶ Spec ↧ℂ} (hst : s = t)
    [SmoothOfRelativeDimension (k + k) s] [SmoothOfRelativeDimension (k + k) t]
    (hs : j ≫ s = Q.hom) (ht : j ≫ t = Q.hom)
    [CompactSpace (ComplexPoint Q)] [T2Space (ComplexPoint Q)] :
    i1_normalBundleEuler j k s hs = i1_normalBundleEuler j k t ht := by
  subst hst
  rfl

#print axioms supplierTowerZero_normalBundleEuler_base_congr


end HodgeLean.Foundations.Program.SupplierTower
