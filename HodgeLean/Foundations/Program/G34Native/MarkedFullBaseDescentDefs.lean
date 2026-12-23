module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseChartDefs

@[expose] public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent

/-- The complement of the twenty powered branch graphs over the whole punctured polydisc.
Source: G34 v1.5, Lemma 8.2 and Appendix A; `MarkedFullBaseChart.position`. -/
abbrev Configuration :=
  {p : boundary_punctured 17 × OnePoint ℂ //
    p.2 ∉ Set.range (fun j : Fin 20 ↦ (MarkedFullBaseChart.position p.1 j : OnePoint ℂ))}

-- Checks the exclusion at label zero in the full configuration.
example (p : Configuration) : p.val.2 ≠ (MarkedFullBaseChart.position p.val.1 0 : OnePoint ℂ) :=
  fun h ↦ p.property ⟨0, h.symm⟩

/-- Each powered branch lies in the affine chart.
Source: `MarkedFullBaseChart.position` and `OnePoint.coe_ne_infty`. -/
theorem infinity_avoids_powered_branches (b : boundary_punctured 17) :
    OnePoint.infty ∉ Set.range (fun j : Fin 20 ↦ (MarkedFullBaseChart.position b j : OnePoint ℂ)) := by
  rintro ⟨j, hj⟩
  exact OnePoint.coe_ne_infty _ hj

/-- The constant infinity section of the moving complement, for basing parameter meridians.
Source: `OnePoint.coe_ne_infty` and the affine branch evaluations of Appendix A. -/
def infinitySection : C(boundary_punctured 17, Configuration) where
  toFun b := ⟨(b, OnePoint.infty), infinity_avoids_powered_branches b⟩
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk infinity_avoids_powered_branches

-- Checks the section at the boundary reference used to base the meridians.
example :
    (infinitySection (boundary_cover 17 (fun _ ↦ markedRootPlumbingReference))).val =
      (boundary_cover 17 (fun _ ↦ markedRootPlumbingReference), OnePoint.infty) :=
  rfl

/-- Lift the parameter meridian to the fixed infinity section of the full complement.
Source: `boundary_loop` at `markedRootPlumbingReference` and `infinitySection`. -/
def parameterMeridian (j : Fin 17) :
    Path (infinitySection (boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)))
      (infinitySection (boundary_cover 17 (fun _ ↦ markedRootPlumbingReference))) :=
  (boundary_loop (fun _ ↦ markedRootPlumbingReference) j).map infinitySection.continuous

-- Checks the sphere coordinate all along the section loop.
example (j : Fin 17) (t : unitInterval) :
    ((parameterMeridian j) t).val.2 = OnePoint.infty :=
  rfl

private theorem position_continuous (j : Fin 20) :
    Continuous (fun b : boundary_punctured 17 ↦ MarkedFullBaseChart.position b j) := by
  have hpower : Continuous (fun b : boundary_punctured 17 ↦ fun k : Fin 17 ↦
      ((markedRootPlumbingRadius : ℂ) * b.val k) ^ markedRootPlumbingExponent k) :=
    continuous_pi fun k ↦
      (continuous_const.mul ((continuous_apply k).comp continuous_subtype_val)).pow _
  exact (MarkedPlumbingAtlasDefs.plumbingPosition_continuous
    j.val (MarkedPlumbingAtlasDefs.plumbingChain j)).comp hpower

/-- The open portion of the full complement carrying the previously constructed reference chart.
Source: `MarkedFullBaseChart.Parameters` and continuity of the Appendix A branch positions. -/
def referenceOpen : TopologicalSpace.Opens Configuration :=
  ⟨{p | ∀ j : Fin 20, ‖MarkedFullBaseChart.position p.val.1 j - (j.val : ℂ)‖ < (1 / 4 : ℝ)}, by
    have hopen (j : Fin 20) : IsOpen {p : Configuration |
        ‖MarkedFullBaseChart.position p.val.1 j - (j.val : ℂ)‖ < (1 / 4 : ℝ)} :=
      isOpen_lt
        (((position_continuous j).comp (continuous_fst.comp continuous_subtype_val)).sub
          continuous_const).norm continuous_const
    convert isOpen_iInter_of_finite hopen using 1
    ext p
    simp only [Set.mem_iInter, Set.mem_setOf_eq]⟩

-- Checks that the reference open uses the same displacement bound as the source chart.
example (p : Configuration) :
    p ∈ referenceOpen ↔
      ∀ j : Fin 20, ‖MarkedFullBaseChart.position p.val.1 j - (j.val : ℂ)‖ < (1 / 4 : ℝ) :=
  Iff.rfl

/-- Identify the reference chart with its open subset by reassociating the subtype coordinates.
Source: `MarkedFullBaseChart.Configuration` and `referenceOpen`. -/
def referenceChart : MarkedFullBaseChart.Configuration ≃ₜ referenceOpen where
  toFun p := ⟨⟨(p.val.1.val, p.val.2), p.property⟩, p.val.1.property⟩
  invFun p := ⟨(⟨p.val.val.1, p.property⟩, p.val.val.2), p.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (((continuous_subtype_val.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  continuous_invFun := ((((continuous_fst.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk _

-- Checks the base and sphere coordinates independently of the subtype proof fields.
example (p : MarkedFullBaseChart.Configuration) :
    (referenceChart p).val.val = (p.val.1.val, p.val.2) :=
  rfl

/-- Project the actual reference total chart into the corresponding full-base open subset.
Source: `MarkedFullBaseChart.projection` and `referenceChart`. -/
def referenceProjection (z : MarkedFullBaseChart.Total) : referenceOpen :=
  referenceChart (MarkedFullBaseChart.projection z)

-- Checks that the projection retains the moved sphere coordinate over the original parameter.
example (z : MarkedFullBaseChart.Total) :
    (referenceProjection z).val.val =
      (z.val.1.val.1.val, MarkedFullBaseChart.sphereMove z.val.1.val.1
        ((markedPrintedGeometricPrymFamily.cover printedCoverBase).puncturedMap z.val.2).val) :=
  Prod.ext rfl z.property

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent
