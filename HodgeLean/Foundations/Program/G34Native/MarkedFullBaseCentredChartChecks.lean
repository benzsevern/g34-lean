module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChart
public import HodgeLean.Foundations.Program.G34Native.MarkedPuncturedCoverTransport

noncomputable section

open HodgeLean.Foundations.Library.Hurwitz HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChart

open MarkedFullBaseChart (position)

-- Evaluate the chart on the infinity point over its own centre.
example (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j)) :
    let b : CentredParameters c R := ⟨c, fun j ↦ by simpa only [sub_self, norm_zero] using hR⟩
    let x : CentreComplement c :=
      ⟨OnePoint.infty, MarkedFullBaseDescent.infinity_avoids_powered_branches c⟩
    centredSphereMove c b x.val = OnePoint.infty ∧
      (centredChart c hR hsep (b, x)).val = MarkedFullBaseDescent.infinitySection c :=
  ⟨rfl, rfl⟩

-- Use the homeomorphism supplied by the chart theorem.
example (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j)) :
    (CentredParameters c R × CentreComplement c) ≃ₜ CentredConfiguration c R :=
  IsHomeomorph.homeomorph _ (centredChart_isHomeomorph c hR hsep)

-- The parameter window is the intersection of the twenty open displacement conditions.
example (c : boundary_punctured 17) (R : ℝ) :
    IsOpen {b : boundary_punctured 17 | ∀ j : Fin 20, ‖position b j - position c j‖ < R} := by
  have hpower : Continuous (fun b : boundary_punctured 17 ↦ fun k : Fin 17 ↦
      ((markedRootPlumbingRadius : ℂ) * b.val k) ^ markedRootPlumbingExponent k) :=
    continuous_pi fun k ↦
      (continuous_const.mul ((continuous_apply k).comp continuous_subtype_val)).pow _
  have hopen (j : Fin 20) : IsOpen {b : boundary_punctured 17 |
      ‖position b j - position c j‖ < R} :=
    isOpen_lt (((MarkedPlumbingAtlasDefs.plumbingPosition_continuous j.val
      (MarkedPlumbingAtlasDefs.plumbingChain j)).comp hpower).sub
      continuous_const).norm continuous_const
  convert isOpen_iInter_of_finite hopen using 1
  ext b
  simp only [Set.mem_iInter, Set.mem_setOf_eq]

open MarkedPlumbingAtlasDefs

private def sampleBoundary (t : ℚ) (ht : 0 < t) (ht₁ : t < 1) : boundary_punctured 17 :=
  ⟨fun _ ↦ ((t : ℝ) : ℂ), by
    intro j
    change 0 < ‖((t : ℝ) : ℂ)‖ ∧ ‖((t : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    rw [abs_of_pos htR]
    exact ⟨htR, by exact_mod_cast ht₁⟩⟩

private def sampleCoordinate (t : ℚ) (leaf : ℕ) : List (Fin 17) → ℚ
  | [] => leaf
  | j :: tail =>
    let centre := ((plumbingLeft j : ℚ) + plumbingRight j) / 2 - 1
    centre + t ^ markedRootPlumbingExponent j * (sampleCoordinate t leaf tail - centre)

private theorem sampleCoordinate_cast (t : ℚ) (ht : 0 < t) (ht₁ : t < 1)
    (leaf : ℕ) (chain : List (Fin 17)) :
    ((sampleCoordinate t leaf chain : ℝ) : ℂ) =
      plumbingPosition
        (fun k ↦ ((markedRootPlumbingRadius : ℂ) * (sampleBoundary t ht ht₁).val k) ^
          markedRootPlumbingExponent k) leaf chain := by
  induction chain with
  | nil =>
    simp only [sampleCoordinate, plumbingPosition, Rat.cast_natCast, Complex.ofReal_natCast]
  | cons j tail ih =>
    simp only [sampleCoordinate, plumbingPosition, plumbingCenter, Rat.cast_add, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one, ih]
    change _ = _ + (((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ)) ^ _ * _
    rw [Complex.ofReal_one, one_mul]

private theorem printedCentres_separated (i j : Fin 20) (hne : i ≠ j) :
    (1 : ℝ) ≤ dist (i.val : ℂ) (j.val : ℂ) := by
  rw [dist_eq_norm, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne (fun h : i.val = j.val ↦ hne (Fin.ext h)) with hij | hji
  · have h : (j.val : ℝ) ≥ (i.val : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt hij
    exact le_trans (by linarith : (1 : ℝ) ≤ -((i.val : ℝ) - j.val)) (neg_le_abs _)
  · have h : (i.val : ℝ) ≥ (j.val : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt hji
    exact le_trans (by linarith : (1 : ℝ) ≤ (i.val : ℝ) - j.val) (le_abs_self _)

private def tCentre : ℚ := 9999 / 10000
private def tMoving : ℚ := 9998 / 10000

private theorem tCentre_pos : 0 < tCentre := by norm_num [tCentre]
private theorem tCentre_lt_one : tCentre < 1 := by norm_num [tCentre]
private theorem tMoving_pos : 0 < tMoving := by norm_num [tMoving]
private theorem tMoving_lt_one : tMoving < 1 := by norm_num [tMoving]

private def sampleCentre : boundary_punctured 17 :=
  sampleBoundary tCentre tCentre_pos tCentre_lt_one

private def sampleMoving : boundary_punctured 17 :=
  sampleBoundary tMoving tMoving_pos tMoving_lt_one

private theorem sampleNearLabels (j : Fin 20) :
    |sampleCoordinate tCentre j.val (plumbingChain j) - j.val| < (1 / 8 : ℚ) ∧
    |sampleCoordinate tMoving j.val (plumbingChain j) - j.val| < (1 / 8 : ℚ) := by
  fin_cases j <;> decide +kernel

private theorem sampleDistance (t : ℚ) (ht : 0 < t) (ht₁ : t < 1) (j : Fin 20)
    (h : |sampleCoordinate t j.val (plumbingChain j) - j.val| < (1 / 8 : ℚ)) :
    dist (position (sampleBoundary t ht ht₁) j) (j.val : ℂ) < 1 / 8 := by
  change dist (plumbingPosition _ j.val (plumbingChain j)) (j.val : ℂ) < _
  rw [dist_eq_norm, ← sampleCoordinate_cast t ht ht₁, ← Complex.ofReal_natCast,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Rat.cast_natCast,
    ← Rat.cast_sub, ← Rat.cast_abs]
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h

private def sampleParameter : CentredParameters sampleCentre (1 / 4) :=
  ⟨sampleMoving, fun j ↦ by
    have hc := sampleDistance tCentre tCentre_pos tCentre_lt_one j (sampleNearLabels j).1
    have hb := sampleDistance tMoving tMoving_pos tMoving_lt_one j (sampleNearLabels j).2
    rw [← dist_eq_norm]
    have ht := dist_triangle (position sampleMoving j) (j.val : ℂ) (position sampleCentre j)
    rw [dist_comm (j.val : ℂ) (position sampleCentre j)] at ht
    change dist (position sampleCentre j) (j.val : ℂ) < 1 / 8 at hc
    change dist (position sampleMoving j) (j.val : ℂ) < 1 / 8 at hb
    linarith⟩

private theorem sampleSeparated (i j : Fin 20) (hne : i ≠ j) :
    3 * (1 / 4 : ℝ) ≤ dist (position sampleCentre i) (position sampleCentre j) := by
  have hi := sampleDistance tCentre tCentre_pos tCentre_lt_one i (sampleNearLabels i).1
  have hj := sampleDistance tCentre tCentre_pos tCentre_lt_one j (sampleNearLabels j).1
  change dist (position sampleCentre i) (i.val : ℂ) < 1 / 8 at hi
  change dist (position sampleCentre j) (j.val : ℂ) < 1 / 8 at hj
  have ht := dist_triangle (i.val : ℂ) (position sampleCentre i) (j.val : ℂ)
  rw [dist_comm (i.val : ℂ) (position sampleCentre i)] at ht
  linarith [printedCentres_separated i j hne,
    dist_triangle (position sampleCentre i) (position sampleCentre j) (j.val : ℂ)]

private def P (t : ℚ) : ℚ := 17 / 2 + t ^ 6 * (4 + (9 / 2) * t ^ 6)

private theorem sampleLabel (t : ℚ) (ht : 0 < t) (ht₁ : t < 1) :
    position (sampleBoundary t ht ht₁) (17 : Fin 20) = ((P t : ℝ) : ℂ) := by
  have h : sampleCoordinate t (17 : Fin 20).val (plumbingChain 17) = P t := by
    simp only [show plumbingChain (17 : Fin 20) = [1, 12] from rfl, sampleCoordinate,
      show plumbingLeft (1 : Fin 17) = 1 from rfl,
      show plumbingRight (1 : Fin 17) = 18 from rfl,
      show plumbingLeft (12 : Fin 17) = 9 from rfl,
      show plumbingRight (12 : Fin 17) = 18 from rfl,
      show markedRootPlumbingExponent (1 : Fin 17) = 6 from rfl,
      show markedRootPlumbingExponent (12 : Fin 17) = 6 from rfl,
      show (17 : Fin 20).val = 17 from rfl, P]
    ring
  exact (sampleCoordinate_cast t ht ht₁ _ _).symm.trans
    (congrArg (fun x : ℚ ↦ ((x : ℝ) : ℂ)) h)

-- The nonzero displacement at label 17 has the direction prescribed by Appendix A.
example :
    centredSphereMove sampleCentre sampleParameter (position sampleCentre 17 : OnePoint ℂ) =
      OnePoint.some ((P tMoving : ℝ) : ℂ) ∧
    (position sampleParameter.val 17 : OnePoint ℂ) = OnePoint.some ((P tMoving : ℝ) : ℂ) ∧
    (position sampleCentre 17 : OnePoint ℂ) = OnePoint.some ((P tCentre : ℝ) : ℂ) ∧
    P tCentre ≠ P tMoving := by
  have hb := sampleLabel tMoving tMoving_pos tMoving_lt_one
  have hc := sampleLabel tCentre tCentre_pos tCentre_lt_one
  have htrack := b65x_round_centre (position sampleCentre)
    (fun k ↦ position sampleParameter.val k - position sampleCentre k)
    (by norm_num) sampleParameter.property sampleSeparated (17 : Fin 20)
  rw [add_sub_cancel] at htrack
  exact ⟨congrArg OnePoint.some (htrack.trans hb), congrArg OnePoint.some hb,
    congrArg OnePoint.some hc, by decide +kernel⟩

-- Apply the chart to the downstream covering binder through a comparison square.
example {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {D : B → GaloisCurveCover G r} {b₀ b : B} (F : TopologicalCoverFamily D)
    (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (q : {z : F.Total // F.sphere z ∈ (D (F.projection z)).puncturedBase} →
      CentredParameters c R × CentreComplement c)
    (hq : IsCoveringMap q)
    (e : CentredConfiguration c R ≃ₜ PuncturedCoverConfiguration D)
    (commutes : ∀ z, e (centredChart c hR hsep (q z)) = puncturedConfigurationMap F z)
    (T : CoverConfigurationTrivialization D b₀) (p : Path b₀ b) :
    ∃ Φ : C((D b₀).puncturedSurface, (D b).puncturedSurface),
      (∀ (g : G) z, Φ (g • z) = g • Φ z) ∧
      ∀ z, (D b).puncturedMap (Φ z) = T.move b ((D b₀).puncturedMap z) := by
  let chart := IsHomeomorph.homeomorph _ (centredChart_isHomeomorph c hR hsep)
  have he : e ∘ (chart ∘ q) = puncturedConfigurationMap F := funext commutes
  have hF : IsCoveringMap (puncturedConfigurationMap F) := by
    rw [← he]
    exact (hq.homeomorph_comp chart).homeomorph_comp e
  exact punctured_cover_maps_of_total_covering F hF T p

#print axioms centredChart_isHomeomorph

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChart
