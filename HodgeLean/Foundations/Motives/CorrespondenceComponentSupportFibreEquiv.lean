module

public import HodgeLean.Foundations.Motives.CorrespondencePrimePushGenericDegree
public import HodgeLean.RealDefs.Port.AlgebraicGeometry.Cycle.Support

@[expose] public section

/-! # Original component fibres in their original ambient analytic support -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A component morphism retains the actual ambient supported fibre, by
its original closed component inclusion.
Source: Fulton, Intersection Theory, §1.4; Hartshorne, Algebraic Geometry, II.3. -/
def componentSupportComplexFibreEquiv
    {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (w : X.left)
    (h : a2r_component X w ⟶ a2r_component Y (f.left w))
    (hcomm : h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left)
    (y : ComplexPoint (a2r_component Y (f.left w))) :
    (Point.map h) ⁻¹' ({y} : Set (ComplexPoint (a2r_component Y (f.left w)))) ≃
      {z : ComplexPoint X | z ∈ cycleComponentSupport X w ∧
        Point.map f z = cycleComponentMap Y (f.left w) y} := by
  have hpoint (u : ComplexPoint (a2r_component X w)) :
      Point.map f (cycleComponentMap X w u) = cycleComponentMap Y (f.left w) (Point.map h u) := by
    apply Over.OverMorphism.ext
    change (u.left ≫ cycleComponentι X.left w) ≫ f.left =
      (u.left ≫ h.left) ≫ cycleComponentι Y.left (f.left w)
    simpa only [Category.assoc] using congrArg (u.left ≫ ·) hcomm.symm
  let φ : (Point.map h) ⁻¹' ({y} : Set (ComplexPoint (a2r_component Y (f.left w)))) →
      {z : ComplexPoint X | z ∈ cycleComponentSupport X w ∧
        Point.map f z = cycleComponentMap Y (f.left w) y} := fun u =>
    ⟨cycleComponentMap X w u.1, range_cycleComponentMap_subset X w ⟨u.1, rfl⟩,
      (hpoint u.1).trans (congrArg (cycleComponentMap Y (f.left w)) u.2)⟩
  apply Equiv.ofBijective φ
  constructor
  · intro a b hab
    apply Subtype.ext
    exact cycleComponentMap_injective X w (congrArg Subtype.val hab)
  · intro z
    let u := cycleComponentComplexPointLift X w z.1 z.2.1
    have hu : cycleComponentMap X w u = z.1 := cycleComponentMap_lift X w z.1 z.2.1
    have hhu : Point.map h u = y := by
      apply cycleComponentMap_injective Y (f.left w)
      exact (hpoint u).symm.trans ((congrArg (Point.map f) hu).trans z.2.2)
    exact ⟨⟨u, hhu⟩, Subtype.ext hu⟩

end HodgeLean.Foundations.Motives
