module

public import HodgeLean.Foundations.Motives.CorrespondenceFlatIsolatedLocalDegree
public import HodgeLean.Foundations.Motives.CorrespondenceUnramifiedPointLength
public import HodgeLean.Foundations.Motives.CorrespondencePreferredPointChartHolomorphic
public import HodgeLean.Foundations.Motives.CorrespondenceFiniteSupportEmbedding

@[expose] public section

/-! # Original complex local orientations under injective etale maps
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular AlgebraicGeometry.SingularCycles HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An injective etale map carries the original complex local orientation
with coefficient one, including algebraic open immersions.
Source: Borel--Haefliger (1961), §2; Hatcher, Proposition 2.30. -/
theorem injective_etale_complexLocalOrientation
    (X Y : Over (Spec ↧ℂ))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [Smooth X.hom] [Smooth Y.hom] [T1Space (ComplexPoint X)]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] [SmoothOfRelativeDimension n Y.hom]
    (f : X ⟶ Y) [Etale f.left] (hf : Function.Injective (Point.map f)) (x : ComplexPoint X) :
    relativeHomologyMap ℚ (2 * n)
      (injectivePointPairMap (TopCat.ofHom (Point.continuousMap f)) hf x)
        (complexLocalOrientation X n x) = complexLocalOrientation Y n (Point.map f x) := by
  have hx : x ∈ (pointChart (preferredPointNormalChart X n x)).source := by
    rw [pointChart_preferredPointNormalChart]
    exact mem_localChart_source X n x
  have hy : Point.map f x ∈
      (pointChart (preferredPointNormalChart Y n (Point.map f x))).source := by
    rw [pointChart_preferredPointNormalChart]
    exact mem_localChart_source Y n (Point.map f x)
  let hisol : ∀ z ∈ (Set.univ : Set (ComplexPoint X)),
      Point.map f z = Point.map f x → z = x := fun z _ hz => hf hz
  have h := flat_isolated_local_degree f n x
    (preferredPointNormalChart X n x) (preferredPointNormalChart Y n (Point.map f x))
    (preferredPointNormalChart_isHolChart X n x)
    (preferredPointNormalChart_isHolChart Y n (Point.map f x)) hx hy
    Set.univ isOpen_univ (Set.mem_univ x) hisol 1
    (unramified_pointFibreLength_eq_one f.left x.underlying)
  have he : neighborhoodPointComplementPairMap (Set.univ : Set (ComplexPoint X)) x ≫
      injectivePointPairMap (TopCat.ofHom (Point.continuousMap f)) hf x =
      isolatedPairMap (TopCat.ofHom (Point.continuousMap f)) Set.univ x hisol := by
    apply MorphismProperty.Arrow.Hom.ext <;> rfl
  rw [← he, relativeHomologyMap_comp, LinearMap.comp_apply] at h
  have hsource : relativeHomologyMap ℚ (2 * n)
      (neighborhoodPointComplementPairMap (Set.univ : Set (ComplexPoint X)) x)
      (neighborhoodOrientation n (pointChart (preferredPointNormalChart X n x)) x hx
        Set.univ isOpen_univ (Set.mem_univ x)) =
      localClassOfChart n (pointChart (preferredPointNormalChart X n x)) x hx := by
    exact ConcreteCategory.congr_hom
      (Iso.inv_hom_id (neighborhoodPointComplementRelativeHomologyIso
        (Set.univ : Set (ComplexPoint X)) x isOpen_univ (Set.mem_univ x) (2 * n))) _
  rw [hsource, Nat.cast_one, one_smul, preferredPointNormalChart_localClass,
    preferredPointNormalChart_localClass] at h
  exact h

end HodgeLean.Foundations.Motives
