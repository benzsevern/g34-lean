module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLocalSystemPullback

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedPaperBase

open MarkedFullBaseCentredChart MarkedFullBaseGlobalSheet
open MarkedFullBaseChart (position)

/-- The punctured polydisc in the Kummer coordinates (w), with common radius (r).
Source: B. Severn, weil-qsqrt3 v1.5, §8.1, Lemma 8.2, TeX lines 465–482. -/
def rootPolydisc (n : ℕ) (r : ℝ) : Set (Fin n → ℂ) :=
  {w | ∀ k, 0 < ‖w k‖ ∧ ‖w k‖ < r}

example {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (fun _ : Fin n ↦ ((r / 2 : ℝ) : ℂ)) ∈ rootPolydisc n r := by
  intro k
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)] using
    And.intro (half_pos hr) (half_lt_self hr)

/-- The smoothing parameters as functions of the chosen Kummer coordinates.
Source: B. Severn, weil-qsqrt3 v1.5, §8.1, Lemma 8.2, TeX lines 465–482. -/
def smoothingCoordinates {n : ℕ} (e : Fin n → ℕ) (w : Fin n → ℂ) : Fin n → ℂ :=
  fun k ↦ w k ^ e k

example {n : ℕ} (e : Fin n → ℕ) (w : Fin n → ℂ) (k : Fin n) :
    smoothingCoordinates e w k = w k ^ e k := rfl

/-- Normalize the paper's root coordinates to the retained unit polydisc.
Source: B. Severn, weil-qsqrt3 v1.5, §8.1, Lemma 8.2, and `markedRootPlumbingRadius`. -/
def normalizeRoot {n : ℕ} {r : ℝ} (hr : 0 < r) :
    C(rootPolydisc n r, boundary_punctured n) where
  toFun w := ⟨fun k ↦ w.val k / (r : ℂ), fun k ↦ by
    change 0 < ‖w.val k / (r : ℂ)‖ ∧ ‖w.val k / (r : ℂ)‖ < 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact ⟨div_pos (w.property k).1 hr, (div_lt_one hr).2 (w.property k).2⟩⟩
  continuous_toFun :=
    (continuous_pi fun k ↦ ((continuous_apply k).comp continuous_subtype_val).div_const _).subtype_mk _

example {n : ℕ} {r : ℝ} (hr : 0 < r) (w : rootPolydisc n r) (k : Fin n) :
    (normalizeRoot hr w).val k = w.val k / (r : ℂ) := rfl

/-- The ambient image of the displacement window used by E3.
Source: `CentredParameters` and `centred_lift_comparison_of_retained_loops`. -/
def windowImage (c : boundary_punctured 17) : Set (Fin 17 → ℂ) :=
  (fun b : CentredParameters c (radius c) ↦ b.val.val) '' Set.univ

/-- The anchor of E3's centred window.
Source: `powered_positions_separated` and `CentredParameters`. -/
def windowAnchor (c : boundary_punctured 17) : CentredParameters c (radius c) :=
  ⟨c, fun j ↦ by
    simpa only [sub_self, norm_zero] using (powered_positions_separated c).1⟩

example (c : boundary_punctured 17) : c.val ∈ windowImage c :=
  ⟨windowAnchor c, Set.mem_univ _, rfl⟩

/-- Include a normalized open ball lying in the centred window.
Source: `CentredParameters` and the normalized Kummer coordinates of Lemma 8.2. -/
def chartInclusion (c : boundary_punctured 17) (δ : ℝ)
    (hδ : Metric.ball c.val δ ⊆ windowImage c) :
    C(Metric.ball c.val δ, CentredParameters c (radius c)) := by
  have hb (u : Metric.ball c.val δ) : u.val ∈ (boundary_punctured 17 : Set (Fin 17 → ℂ)) := by
    obtain ⟨b, _, h⟩ := hδ u.property
    exact h ▸ b.val.property
  have hw (u : Metric.ball c.val δ) :
      ∀ j, ‖position ⟨u.val, hb u⟩ j - position c j‖ < radius c := by
    obtain ⟨b, _, h⟩ := hδ u.property
    have he : b.val = ⟨u.val, hb u⟩ := Subtype.ext h
    exact he ▸ b.property
  exact ⟨fun u ↦ ⟨⟨u.val, hb u⟩, hw u⟩,
    (continuous_subtype_val.subtype_mk hb).subtype_mk hw⟩

example (c : boundary_punctured 17) (δ : ℝ) (hδ : Metric.ball c.val δ ⊆ windowImage c)
    (u : Metric.ball c.val δ) : (chartInclusion c δ hδ u).val.val = u.val := rfl

end HodgeLean.Foundations.Program.G34Native.MarkedPaperBase
