module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrameMaps
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.AddCommGrpCat

@[expose] public section

/-! # The kernel of the local frame extension presheaf -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Intersecting the chosen frame neighbourhoods with an open gives a cover of that open. -/
theorem frameIntersections_cover (L : AnalyticLine X)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) :
    U ≤ ⨆ x : ComplexPoint X, U ⊓ frameOpen L x := by
  intro z hz
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hz, (L.trivial z).choose_spec.1⟩

/-- Zero-integer frame coordinates arise from a unique global kernel section. -/
theorem zero_coordinate_glue (L : AnalyticLine X)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (c : sectionGroup L U) (hc : c.1.1 = 0) :
    ∃! a : (kernelSheaf X).obj.obj (Opposite.op U), inclusionSection L U a = c := by
  have hcompat : TopCat.Presheaf.IsCompatible (kernelSheaf X).obj
      (fun x : ComplexPoint X ↦ U ⊓ frameOpen L x) (fun x ↦ c.1.2 x) := by
    intro x y
    have h := c.2 x y ((U ⊓ frameOpen L x) ⊓ (U ⊓ frameOpen L y))
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
      (inf_le_right.trans inf_le_right)
    rw [hc, zero_zsmul, add_zero] at h
    exact h.symm
  obtain ⟨a, ha, huniq⟩ := (kernelSheaf X).existsUnique_gluing'
    (fun x : ComplexPoint X ↦ U ⊓ frameOpen L x) U
    (fun _ ↦ homOfLE inf_le_left) (frameIntersections_cover L U)
    (fun x ↦ c.1.2 x) hcompat
  refine ⟨a, ?_, ?_⟩
  · apply Subtype.ext
    apply Prod.ext
    · exact hc.symm
    · exact funext ha
  · intro b hb
    apply huniq b
    intro x
    exact congrArg (fun d : sectionGroup L U ↦ d.1.2 x) hb

/-- The sectionwise kernel inclusion is injective. -/
theorem inclusionSection_injective (L : AnalyticLine X)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) :
    Function.Injective (inclusionSection L U) := by
  intro a b hab
  obtain ⟨d, hd, huniq⟩ := zero_coordinate_glue L U (inclusionSection L U a) rfl
  exact (huniq a rfl).trans (huniq b hab.symm).symm

/-- The coordinate inclusion and projection as a presheaf short complex. -/
def coordinateComplex (L : AnalyticLine X) :
    ShortComplex (TopCat.Presheaf AddCommGrpCat (TopCat.of (ComplexPoint X))) :=
  ShortComplex.mk (inclusion L) (projection L) (inclusion_projection L)

/-- The coordinate complex is exact at its middle presheaf. -/
theorem coordinateComplex_exact (L : AnalyticLine X) : (coordinateComplex L).Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  apply CategoryTheory.Functor.isZero
  intro U
  let ev := (CategoryTheory.evaluation _ AddCommGrpCat).obj U
  haveI : ev.Additive := by dsimp [ev]; infer_instance
  haveI : Limits.PreservesFiniteLimits ev := by dsimp [ev]; infer_instance
  haveI : Limits.PreservesFiniteColimits ev := by dsimp [ev]; infer_instance
  have h : ((coordinateComplex L).map ev).Exact := by
    rw [ShortComplex.ab_exact_iff]
    intro s hs
    have hs0 : s.1.1 = 0 := congrArg ULift.down hs
    obtain ⟨a, ha, _⟩ := zero_coordinate_glue L U.unop s hs0
    exact ⟨a, ha⟩
  exact ((ShortComplex.exact_iff_isZero_homology _).mp h).of_iso
    (ShortComplex.mapHomologyIso (coordinateComplex L) ev).symm

/-- The kernel inclusion is a monomorphism of presheaves. -/
theorem inclusion_mono (L : AnalyticLine X) : Mono (inclusion L) := by
  haveI : ∀ U, Mono ((inclusion L).app U) := fun U ↦
    (AddCommGrpCat.mono_iff_injective _).mpr (inclusionSection_injective L U.unop)
  exact NatTrans.mono_of_mono_app (inclusion L)

#print axioms inclusion_mono
#print axioms coordinateComplex_exact
#print axioms inclusionSection_injective
#print axioms zero_coordinate_glue
#print axioms frameIntersections_cover
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
