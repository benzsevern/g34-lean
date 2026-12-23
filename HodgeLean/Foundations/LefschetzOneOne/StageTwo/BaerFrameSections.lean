module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.BaerFrameLiftChange
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.BaerFrameLiftRestriction

/-! Actual Baer-extension sections attached to pairs of open frames. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.BaerFrames
open SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {L M : AnalyticLine X} (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))

/-- The actual local integer-generator lift determined by two open frames.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
def lift (e : Frame L U) (f : Frame M U) :
    (analyticBaerSequence L M).X₂.obj.obj (Opposite.op U) :=
  Sheaf.freeAbelianSheafHomAddEquiv U (analyticBaerSequence L M).X₂ (liftHom U e f)

/-- The local Baer section projects to the fixed integer-generator section.
Source: Weibel, An Introduction to Homological Algebra, §3.4, Baer addition. -/
theorem lift_projection (e : Frame L U) (f : Frame M U) :
    (analyticBaerSequence L M).g.hom.app (Opposite.op U) (lift U e f) =
      UnitExtension.generator U := by
  let toSection := Sheaf.freeAbelianSheafHomAddEquiv U (analyticBaerSequence L M).X₃
  exact (Sheaf.freeAbelianSheafHomAddEquiv_comp
    (liftHom U e f) (analyticBaerSequence L M).g).symm.trans
    ((congrArg toSection (liftHom_projection U e f)).trans
      (toSection.apply_symm_apply _))

/-- The actual Baer section of two frames restricts to the section of their restrictions.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
theorem lift_restrict {V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e : Frame L U) (f : Frame M U) (k : V ≤ U) :
    (analyticBaerSequence L M).X₂.obj.map (homOfLE k).op (lift U e f) =
      lift V (restrictFrame (homOfLE k) e) (restrictFrame (homOfLE k) f) := by
  have h := congrArg (Sheaf.freeAbelianSheafHomAddEquiv V (analyticBaerSequence L M).X₂)
    (liftHom_restrict e f k)
  rw [Sheaf.freeAbelianSheafHomAddEquiv_map_comp] at h
  exact h

/-- Changing two frames changes the actual Baer section by the sum of their transition sections.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
theorem lift_sub (e e' : Frame L U) (f f' : Frame M U) :
    lift U e f - lift U e' f' =
      (analyticBaerSequence L M).f.hom.app (Opposite.op U)
        (openFrameChangeSection e e' U le_rfl + openFrameChangeSection f f' U le_rfl) := by
  let S := analyticBaerSequence L M
  let toSection := Sheaf.freeAbelianSheafHomAddEquiv U S.X₂
  let toKernelSection := Sheaf.freeAbelianSheafHomAddEquiv U (kernelSheaf X)
  let a := openFrameChangeHom U e e'
  let b := openFrameChangeHom U f f'
  refine (toSection.map_sub _ _).symm.trans ?_
  refine (congrArg toSection (liftHom_sub U e e' f f')).trans ?_
  refine (Sheaf.freeAbelianSheafHomAddEquiv_comp (a + b) S.f).trans ?_
  apply congrArg (fun x => S.f.hom.app (Opposite.op U) x)
  exact (toKernelSection.map_add a b).trans
    (congrArg₂ (· + ·) (toKernelSection.apply_symm_apply _) (toKernelSection.apply_symm_apply _))

#print axioms lift_sub
#print axioms lift_projection
#print axioms lift_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.BaerFrames
