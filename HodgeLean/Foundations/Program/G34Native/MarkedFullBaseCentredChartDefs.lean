module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescentDefs

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChart

open MarkedFullBaseChart (position)

/-- Parameters whose labelled branches lie within radius `R` of their positions at `c`.
Source: `MarkedFullBaseChart.position` and `b65x_round_centre`. -/
abbrev CentredParameters (c : boundary_punctured 17) (R : ℝ) :=
  {b : boundary_punctured 17 // ∀ j : Fin 20, ‖position b j - position c j‖ < R}

-- Checks the centre belongs to its own positive-radius window.
example (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R) :
    CentredParameters c R :=
  ⟨c, fun j ↦ by simpa only [sub_self, norm_zero] using hR⟩

/-- The fixed punctured sphere at the chart centre.
Source: `MarkedFullBaseDescent.Configuration`. -/
abbrev CentreComplement (c : boundary_punctured 17) :=
  {x : OnePoint ℂ // x ∉ Set.range (fun j : Fin 20 ↦ (position c j : OnePoint ℂ))}

-- Checks the fixed infinity section.
example (c : boundary_punctured 17) : CentreComplement c :=
  ⟨OnePoint.infty, MarkedFullBaseDescent.infinity_avoids_powered_branches c⟩

/-- The restriction of the full moving complement to the centred parameter window.
Source: `MarkedFullBaseDescent.Configuration` and `CentredParameters`. -/
abbrev CentredConfiguration (c : boundary_punctured 17) (R : ℝ) :=
  {p : MarkedFullBaseDescent.Configuration //
    ∀ j : Fin 20, ‖position p.val.1 j - position c j‖ < R}

-- Checks the full configuration at infinity above the centre.
example (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R) :
    CentredConfiguration c R :=
  ⟨MarkedFullBaseDescent.infinitySection c,
    fun j ↦ by
      change ‖position c j - position c j‖ < R
      simpa only [sub_self, norm_zero] using hR⟩

/-- Push the centre positions to the moving positions in label order.
Source: `b65x_round` and `MarkedFullBaseChart.sphereMove`. -/
def centredSphereMove (c : boundary_punctured 17) {R : ℝ} (b : CentredParameters c R) :
    OnePoint ℂ → OnePoint ℂ :=
  OnePoint.map (b65x_round (position c) (fun j ↦ position b.val j - position c j) R)

-- Checks the motion fixes infinity.
example (c : boundary_punctured 17) {R : ℝ} (b : CentredParameters c R) :
    centredSphereMove c b OnePoint.infty = OnePoint.infty := rfl

/-- Transport the fixed punctured sphere at `c` into the moving complement.
Source: `b65x_round_centre`, `b65x_pushList_bijective`, and `b65x_map_bijective`. -/
def centredChart (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (q : CentredParameters c R × CentreComplement c) : CentredConfiguration c R := by
  refine ⟨⟨(q.1.val, centredSphereMove c q.1 q.2.val), ?_⟩, q.1.property⟩
  rintro ⟨j, hj⟩
  have htrack := b65x_round_centre (position c)
    (fun k ↦ position q.1.val k - position c k) hR q.1.property hsep j
  rw [add_sub_cancel] at htrack
  have hbranch : centredSphereMove c q.1 (position c j : OnePoint ℂ) =
      (position q.1.val j : OnePoint ℂ) := congrArg OnePoint.some htrack
  have hinj : Function.Injective (centredSphereMove c q.1) :=
    (b65x_map_bijective (b65x_pushList_bijective (position c)
      (fun k ↦ position q.1.val k - position c k) hR q.1.property (List.finRange 20))).1
  exact q.2.property ⟨j, hinj (hbranch.trans hj)⟩

-- Checks the parameter and sphere coordinates of the chart.
example (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (q : CentredParameters c R × CentreComplement c) :
    (centredChart c hR hsep q).val.val =
      (q.1.val, centredSphereMove c q.1 q.2.val) := rfl

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChart
