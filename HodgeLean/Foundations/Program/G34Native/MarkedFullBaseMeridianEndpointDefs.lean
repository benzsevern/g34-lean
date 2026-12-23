module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotionDefs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion

open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre referenceParameter
  referenceConfiguration centre_branch)
open MarkedFullBaseDescent (Configuration infinitySection)

set_option quotPrecheck false in
local notation "FibreSpace" => (centreCover referenceParameter).puncturedBase
local notation "yref" => centreInfinity referenceParameter

/-- Restrict the endpoint of the supported sphere motion to the reference punctured fibre.
Source: G34 v1.5, Lemma 8.2, return to the initial branch configuration. -/
def supportedEndpoint (c : ℂ) (r : ℝ × ℝ) (n : ℕ)
    (hfix : ∀ j : Fin 20, supportedMotion c r n 1
      (MarkedFullBaseChart.position referenceParameter j : OnePoint ℂ) =
        (MarkedFullBaseChart.position referenceParameter j : OnePoint ℂ)) :
    C(FibreSpace, FibreSpace) where
  toFun z := ⟨supportedMotion c r n 1 z.val, by
    rintro ⟨j, hj⟩
    rw [congrFun (centre_branch referenceParameter) j, ← hfix j] at hj
    exact z.property ⟨j, (congrFun (centre_branch referenceParameter) j).trans
      ((supportedMotion c r n 1).injective hj)⟩⟩
  continuous_toFun := ((supportedMotion c r n 1).continuous.comp
    continuous_subtype_val).subtype_mk _

example (c : ℂ) (r : ℝ × ℝ) (n : ℕ) (hfix) :
    supportedEndpoint c r n hfix yref = yref := rfl

/-- Sweep the reference fibre along the parameter path using the supported sphere motion.
Source: G34 v1.5, Lemma 8.2; Hatcher, Algebraic Topology, Proposition 1.5. -/
def supportedSweep (b : Path referenceParameter referenceParameter)
    (c : ℂ) (r : ℝ × ℝ) (n : ℕ)
    (hcontinuous : Continuous (fun v : unitInterval × OnePoint ℂ ↦
      supportedMotion c r n v.1 v.2))
    (htrack : ∀ (t : unitInterval) (j : Fin 20), supportedMotion c r n t
      (MarkedFullBaseChart.position referenceParameter j : OnePoint ℂ) =
        (MarkedFullBaseChart.position (b t) j : OnePoint ℂ)) :
    C(unitInterval × FibreSpace, Configuration) where
  toFun v := ⟨(b v.1, supportedMotion c r n v.1 v.2.val), by
    rintro ⟨j, hj⟩
    change (MarkedFullBaseChart.position (b v.1) j : OnePoint ℂ) =
      supportedMotion c r n v.1 v.2.val at hj
    rw [← htrack] at hj
    exact v.2.property ⟨j, (congrFun (centre_branch referenceParameter) j).trans
      ((supportedMotion c r n v.1).injective hj)⟩⟩
  continuous_toFun := ((b.continuous.comp continuous_fst).prodMk
    (hcontinuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)))).subtype_mk _

example (b : Path referenceParameter referenceParameter) (c : ℂ) (r : ℝ × ℝ)
    (n : ℕ) (hcontinuous) (htrack) (t : unitInterval) :
    supportedSweep b c r n hcontinuous htrack (t, yref) = infinitySection (b t) := rfl

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion
