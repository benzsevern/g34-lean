module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramedMatchingCoordinates

@[expose] public section

/-! # Identifying an actual framed analytic module with its matching sheaf -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {L : AnalyticLine X} (c : Cocycle X) (e : ∀ i : c.I, Frame L (c.opens i))
    (ht : ∀ i j W (hi : W ≤ c.opens i) (hj : W ≤ c.opens j),
      transitionUnit (restrictFrame (homOfLE hi) (e i))
        (restrictFrame (homOfLE hj) (e j)) W le_rfl = c.value i j W hi hj)

/-- The supplied frame cover covers every subordinate analytic open. -/
theorem frameIntersections_cover (U : Open X) : U ≤ ⨆ i : c.I, U ⊓ c.opens i := by
  intro x hx
  obtain ⟨i, hi⟩ := c.covers x
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hx, hi⟩

/-- Actual module sections are determined by their matching frame coordinates. -/
theorem sectionCoordinates_injective (U : Open X) :
    Function.Injective (sectionCoordinates c e ht U) := by
  intro s t h
  apply TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf (analyticRing X)).obj L.module)
    (fun i : c.I ↦ U ⊓ c.opens i) U (fun _ ↦ homOfLE inf_le_left)
    (frameIntersections_cover c U)
  intro i
  apply (frameComponent (e i) (U ⊓ c.opens i) inf_le_right).injective
  exact congrArg (fun a : Matching c U ↦ a.value i) h

/-- Every compatible matching coordinate system glues to an actual module section. -/
theorem sectionCoordinates_surjective (U : Open X) :
    Function.Surjective (sectionCoordinates c e ht U) := by
  intro s
  obtain ⟨t, ht', _⟩ := TopCat.Sheaf.existsUnique_gluing'
    ((SheafOfModules.toSheaf (analyticRing X)).obj L.module)
    (fun i : c.I ↦ U ⊓ c.opens i) U (fun _ ↦ homOfLE inf_le_left)
    (frameIntersections_cover c U) (matchingLocal c e U s) (matchingLocal_compatible c e ht U s)
  refine ⟨t, ?_⟩
  apply Matching.ext
  intro i
  change frameComponent (e i) (U ⊓ c.opens i) inf_le_right
    (L.module.val.map (homOfLE inf_le_left).op t) = s.value i
  exact (congrArg (frameComponent (e i) (U ⊓ c.opens i) inf_le_right) (ht' i)).trans
    (LinearEquiv.apply_symm_apply _ _)

/-- Actual frame coordinates form a linear equivalence with the matching module. -/
def sectionEquiv (U : Open X) :
    L.module.val.obj (Opposite.op U) ≃ₗ[Section X U] Matching c U where
  toEquiv := Equiv.ofBijective (sectionCoordinates c e ht U)
    ⟨sectionCoordinates_injective c e ht U, sectionCoordinates_surjective c e ht U⟩
  map_add' s t := by
    apply Matching.ext
    intro i
    change frameComponent (e i) (U ⊓ c.opens i) inf_le_right
        (L.module.val.map (homOfLE inf_le_left).op (s + t)) =
      frameComponent (e i) (U ⊓ c.opens i) inf_le_right
        (L.module.val.map (homOfLE inf_le_left).op s) +
      frameComponent (e i) (U ⊓ c.opens i) inf_le_right
        (L.module.val.map (homOfLE inf_le_left).op t)
    rw [map_add, map_add]
  map_smul' a s := by
    apply Matching.ext
    intro i
    change frameComponent (e i) (U ⊓ c.opens i) inf_le_right
        (L.module.val.map (homOfLE inf_le_left).op (a • s)) =
      (analyticRing X).obj.map (homOfLE inf_le_left).op a *
        frameComponent (e i) (U ⊓ c.opens i) inf_le_right
          (L.module.val.map (homOfLE inf_le_left).op s)
    rw [PresheafOfModules.map_smul, map_smul]
    rfl

/-- The actual module sheaf is isomorphic to the matching sheaf of its supplied frame data. -/
def framedMatchingIso : L.module ≅ Matching.sheaf c := by
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun U ↦ ?_) ?_
  · refine ModuleCat.isoMk ((sectionEquiv c e ht U.unop).toAddEquiv.toAddCommGrpIso) ?_
    intro r
    ext s
    exact ((sectionEquiv c e ht U.unop).map_smul r s).symm
  · intro U V f
    ext s
    exact (sectionCoordinates_restrict c e ht f.unop.le s).symm

#print axioms sectionCoordinates_injective
#print axioms sectionCoordinates_surjective
#print axioms sectionEquiv
#print axioms framedMatchingIso
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
