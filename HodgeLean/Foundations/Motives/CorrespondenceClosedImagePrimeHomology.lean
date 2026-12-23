module

public import HodgeLean.Foundations.Motives.CorrespondenceComplexPointHomology
public import HodgeLean.Foundations.Motives.CorrespondencePrimeCappedSupport
public import Other.AlgebraicGeometry.ComplexPoint.ClosedImmersion

@[expose] public section

/-! # Actual capped prime transport to a closed image point
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual capped class of a positive-dimensional prime pushes to zero
when its image point is closed. Its homology lift on the original reduced
component is retained, including singular source components.
Source: Fulton, Intersection Theory, §1.4 and §19.1; Hatcher, §2.1. -/
theorem primeCappedClass_pushforward_eq_zero_of_closed_image
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n p k : ℕ) (hX : dim X.left = n) (hpk : p + k = n) (hk : 0 < k)
    (f : X ⟶ Y) (z : X.left) (hz : Order.coheight z = p)
    (hclosed : IsClosed ({f.left z} : Set Y.left)) :
    homologyMap ℚ (2 * k) (TopCat.ofHom (Point.continuousMap f))
      (rationalCycleHomologyClass X n p k hX hpk
        (Function.locallyFinsuppWithin.single z (1 : ℚ))) = 0 := by
  let Z := Over.mk (cycleComponentι X.left z ≫ X.hom)
  let i : Z ⟶ X := Over.homMk (cycleComponentι X.left z) rfl
  let y : ComplexPoint Y := Over.homMk
    (pointOfClosedPoint Y.hom (f.left z) hclosed) (by simp)
  have hy : y.underlying = f.left z := pointOfClosedPoint_apply Y.hom (f.left z) hclosed _
  let g := TopCat.ofHom (Point.continuousMap (i ≫ f))
  have hg : ∀ u, g u = y := by
    intro u
    apply underlying_injective_of_locallyOfFiniteType
    change f.left (cycleComponentι X.left z u.underlying) = y.underlying
    rw [hy]
    have hu : cycleComponentι X.left z u.underlying ∈ closure ({z} : Set X.left) := by
      rw [← range_cycleComponentι]
      exact ⟨u.underlying, rfl⟩
    have him : closure ({z} : Set X.left) ⊆ f.left ⁻¹' {f.left z} :=
      closure_minimal (Set.singleton_subset_iff.mpr rfl) (hclosed.preimage f.left.continuous)
    exact him hu
  obtain ⟨v, hv⟩ := primeCappedClass_supported X n p k hX hpk z hz
  rw [← hv]
  change homologyMap ℚ (2 * k) (TopCat.ofHom (Point.continuousMap f))
    (homologyMap ℚ (2 * k) (TopCat.ofHom (Point.continuousMap i)) v) = 0
  have he : TopCat.ofHom (Point.continuousMap i) ≫
      TopCat.ofHom (Point.continuousMap f) = g := by
    apply TopCat.ext
    intro u
    change (u ≫ i) ≫ f = u ≫ (i ≫ f)
    exact Category.assoc u i f
  rw [← LinearMap.comp_apply, ← homologyMap_comp, he]
  exact homologyMap_eq_zero_of_constant g y hg (2 * k) (by omega) v

#print axioms primeCappedClass_pushforward_eq_zero_of_closed_image
end HodgeLean.Foundations.Motives
