module

public import HodgeLean.Foundations.Program.SupplierTower.SupplierTowerZeroNormalField

/-!
# Self-restriction on a closed component, from the retained normal field

Step 1b of the split proof of `supplierTowerZero_normalEuler_comparison`:
`TubularEuler.retained_euclidean_normal_field_aux` fills the normal-field hypothesis of
`BundleThom.joint_projective_selfRestriction_eq_bundleEuler` in place (as in step 1a's
`supplierTowerZero_retained_normal_field`, but against the binder's own elaboration, which the kernel needs), and with
step 1a's base congruence, at the identity chart `V = W` the normal Euler class of a supported class equals the bundle
Euler class of the analytic normal bundle. Stated for any closed component `ι : Q → W`; nothing about a tower is used.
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
/-- **Self-restriction on a closed component.** For a closed component `ι : Q → W` of a projective `W`, smooth of
relative dimensions `k` and `k + k`, and a supported cycle class `c` of `ι`, the normal Euler class of `c` is the
bundle Euler class of the analytic normal bundle of `ι`. Source: Bott–Tu, Differential Forms in Algebraic
Topology (1982), §6 (Thom class and Euler class, citation not checked against the text); Fulton, Intersection
Theory, 2nd ed. (1998), §6.3, Cor. 6.3 (self-intersection formula, citation not checked against the text). -/
theorem supplierTowerZero_component_selfRestriction
    {Q W : Over (Spec ↧ℂ)} [IsIntegral Q.left]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
    (ι : Q ⟶ W) [IsClosedImmersion ι.left] (k : ℕ)
    (c : s2e_supportedClass W (s2e_componentCycle ι ℚ) k)
    (hc : a3b4_IsCycleClass W.hom (s2e_componentCycle ι ℚ) k c)
    [SmoothOfRelativeDimension k Q.hom] [SmoothOfRelativeDimension (k + k) W.hom]
    [CompactSpace (ComplexPoint Q)] [T2Space (ComplexPoint Q)] [IsProjective W.hom] :
    s2e_normalEuler ι k c = i1_normalBundleEuler ι.left k W.hom (Over.w ι) := by
  haveI : SmoothOfRelativeDimension (k + k) (𝟙 W.left ≫ W.hom) := by
    rw [Category.id_comp]
    infer_instance
  -- The binder is filled by `retained_euclidean_normal_field_aux`, moving only the conormal-rank predicate
  -- across the binder's two instance proofs (the pattern of `joint_projective_selfRestriction_eq_bundleEuler`
  -- itself). Passing `supplierTowerZero_retained_normal_field` instead, whole or pointwise, makes the kernel
  -- compare the two elaborations of the binder.
  have hself := BundleThom.joint_projective_selfRestriction_eq_bundleEuler
    (by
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
          _ _ _ _ hD) g n emb hemb) ι k c hc W.left (𝟙 W.left) ι.left (Category.comp_id ι.left)
  have hbase := supplierTowerZero_normalBundleEuler_base_congr ι.left k (Category.id_comp W.hom)
    (Over.w (i1_smoothLift ι (𝟙 W.left) ι.left (Category.comp_id ι.left))) (Over.w ι)
  exact hself.trans hbase

#print axioms supplierTowerZero_component_selfRestriction

end HodgeLean.Foundations.Program.SupplierTower
