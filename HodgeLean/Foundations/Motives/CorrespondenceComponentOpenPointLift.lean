module

public import HodgeLean.Foundations.Motives.CorrespondenceComponentDoubleOpenEmbedding
public import HodgeLean.Foundations.Motives.CorrespondencePrimeAmbientFibreCardinality

@[expose] public section

/-! # Original component points lifted through the actual two covering opens -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every original component point off the specified boundary lifts to
its actual two-open component neighbourhood.
Source: Fulton, Intersection Theory, §1.4; Serre, GAGA, §2. -/
theorem component_double_open_point_lift_off_boundary
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (z : Y.left) (V : (a2r_component Y z).left.Opens) (U : V.toScheme.Opens)
    (B : Closeds Y.left)
    (heB : ∀ y : cycleComponent Y.left z,
      cycleComponentι Y.left z y ∉ B ↔ y ∈ V.ι ''ᵁ U)
    (x : ComplexPoint Y) (hx : x ∈ cycleComponentSupport Y z) (hxB : x.underlying ∉ B) :
    ∃ u : ComplexPoint (openScheme (openScheme (a2r_component Y z) V) U),
      Point.map (componentDoubleOpenInclusion Y z V U) u = x := by
  let D := a2r_component Y z
  let DV := openScheme D V
  let y := cycleComponentComplexPointLift Y z x hx
  have hy : cycleComponentMap Y z y = x := cycleComponentMap_lift Y z x hx
  have hyB : cycleComponentι Y.left z y.underlying ∉ B := by
    have he := congrArg Point.underlying hy
    change cycleComponentι Y.left z y.underlying = x.underlying at he
    exact he.symm ▸ hxB
  have hyOpen : y.underlying ∈ V.ι ''ᵁ U := (heB y.underlying).mp hyB
  change y.underlying ∈ V.ι '' (U : Set V.toScheme) at hyOpen
  obtain ⟨u, huU, huy⟩ := hyOpen
  have hyV : y ∈ Point.overOpen V := by
    change y.underlying ∈ V
    rw [← huy]
    exact u.property
  let yV := (openEquiv D V).symm ⟨y, hyV⟩
  have hyVmap : Point.map (openInclusion D V) yV = y :=
    congrArg Subtype.val ((openEquiv D V).apply_symm_apply ⟨y, hyV⟩)
  have hyVU : yV ∈ Point.overOpen U := by
    change yV.underlying ∈ U
    have he : yV.underlying = u := by
      apply Subtype.ext
      exact (congrArg Point.underlying hyVmap).trans huy.symm
    exact he.symm ▸ huU
  let yU := (openEquiv DV U).symm ⟨yV, hyVU⟩
  have hyUmap : Point.map (openInclusion DV U) yU = yV :=
    congrArg Subtype.val ((openEquiv DV U).apply_symm_apply ⟨yV, hyVU⟩)
  refine ⟨yU, ?_⟩
  simp only [componentDoubleOpenInclusion, Point.map_comp_apply]
  rw [hyUmap, hyVmap]
  exact hy

end HodgeLean.Foundations.Motives
