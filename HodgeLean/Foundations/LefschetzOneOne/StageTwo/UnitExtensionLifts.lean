module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrameSheaf
public import Mathlib.Topology.Sheaves.AddCommGrpCat

@[expose] public section

/-! # Local integer-generator lifts in actual extensions of analytic unit sheaves -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitExtension
open SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The fixed integer sheaf in the coefficient universe used by analytic Picard classes. -/
abbrev integers (X : Over (Spec ↧ℂ)) :=
  (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
    (AddCommGrpCat.of (ULift ℤ))

/-- The actual constant integer-generator section on an analytic open. -/
def generator (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) :
    (integers X).obj.obj (Opposite.op U) :=
  (toSheafify (site X) (constantIntegers X)).app (Opposite.op U) ⟨1⟩

/-- Integer-generator sections restrict to integer-generator sections. -/
theorem generator_restrict
    {U V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))} (h : V ≤ U) :
    (integers X).obj.map (homOfLE h).op (generator U) = generator V := by
  exact (NatTrans.naturality_apply (toSheafify (site X) (constantIntegers X))
    (homOfLE h).op (⟨1⟩ : ULift ℤ)).symm

variable {E : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))}
    (π : E ⟶ integers X) [Epi π]

/-- Epimorphisms onto the integer sheaf have actual local lifts of its generator. -/
theorem localLift_exists (x : ComplexPoint X) :
    ∃ U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)), x ∈ U ∧
      ∃ s : E.obj.obj (Opposite.op U), π.hom.app (Opposite.op U) s = generator U := by
  have hs := (TopCat.Sheaf.isLocallySurjective_iff_epi π).mpr inferInstance
  obtain ⟨U, hU, ⟨s, hs⟩, hx⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff π.hom).mp hs ⊤ (generator ⊤) x trivial
  refine ⟨U, hx, s, ?_⟩
  exact hs.trans (generator_restrict hU)

/-- A chosen neighbourhood carrying a genuine local integer-generator lift. -/
def liftOpen (x : ComplexPoint X) : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)) :=
  (localLift_exists π x).choose

/-- Every point lies in its chosen lift neighbourhood. -/
theorem mem_liftOpen (x : ComplexPoint X) : x ∈ liftOpen π x :=
  (localLift_exists π x).choose_spec.1

/-- The retained local section over the chosen neighbourhood. -/
def lift (x : ComplexPoint X) : E.obj.obj (Opposite.op (liftOpen π x)) :=
  (localLift_exists π x).choose_spec.2.choose

/-- The chosen local section has the fixed integer generator as its image. -/
theorem lift_generator (x : ComplexPoint X) :
    π.hom.app (Opposite.op (liftOpen π x)) (lift π x) = generator (liftOpen π x) :=
  (localLift_exists π x).choose_spec.2.choose_spec

/-- The chosen lift opens form an actual open cover of the analytic space. -/
theorem liftOpen_cover : (⨆ x : ComplexPoint X, liftOpen π x) = ⊤ := by
  apply top_unique
  intro x _
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem_liftOpen π x⟩

/-- Every restriction of a chosen lift has the generator of its subordinate open as image. -/
theorem lift_projection (x : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (h : W ≤ liftOpen π x) :
    π.hom.app (Opposite.op W) (E.obj.map (homOfLE h).op (lift π x)) = generator W := by
  rw [NatTrans.naturality_apply, lift_generator, generator_restrict]

#print axioms generator_restrict
#print axioms localLift_exists
#print axioms mem_liftOpen
#print axioms lift_generator
#print axioms liftOpen_cover
#print axioms lift_projection
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitExtension
