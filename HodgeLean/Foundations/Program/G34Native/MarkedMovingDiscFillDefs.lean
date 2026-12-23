module
-- shake: keep-all

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs

@[expose] public section

noncomputable section

open Set HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Hurwitz.PowerDisc

/-- The normalized disc including its ramification point.
Source: Forster, Lectures on Riemann Surfaces, §2, local form of holomorphic maps. -/
abbrev Disc := {z : ℂ // ‖z‖ < 1}

-- Checks the added point exists.
example : Disc := ⟨0, by norm_num⟩

/-- The unramified part of the normalized disc.
Source: Forster, Lectures on Riemann Surfaces, §2. -/
abbrev Punctured := {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1}

-- Checks the punctured disc has a sheet coordinate.
example : Punctured := ⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩

/-- The filled model takes the positive complex power on the unit disc.
Source: Forster, Lectures on Riemann Surfaces, §2. -/
def projection {k : ℕ} (hk : 0 < k) : C(Disc, Disc) :=
  ⟨fun z ↦ ⟨z.val ^ k, by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) z.property (Nat.ne_of_gt hk)⟩,
    (continuous_subtype_val.pow k).subtype_mk _⟩

-- Checks the image of the filled point at degree two.
example : (projection (k := 2) (by decide) ⟨0, by norm_num⟩).val = 0 := by
  change (0 : ℂ) ^ 2 = 0
  norm_num

/-- The same power on nonzero coordinates, in product with the parameter.
Source: Forster, Lectures on Riemann Surfaces, §2; the punctured part of the power model. -/
def puncturedProjection (P : Type*) [TopologicalSpace P] {k : ℕ} (hk : 0 < k) :
    C(P × Punctured, P × Punctured) :=
  ⟨fun x ↦ (x.1, ⟨x.2.val ^ k, pow_ne_zero _ x.2.property.1,
    (projection hk ⟨x.2.val, x.2.property.2⟩).property⟩),
    continuous_fst.prodMk
      (((continuous_subtype_val.comp continuous_snd).pow k).subtype_mk _)⟩

/-- The filled family patch is the product with the same projection on the disc.
Source: the power model `projection` in normalized coordinates. -/
def filledProjection (P : Type*) [TopologicalSpace P] {k : ℕ} (hk : 0 < k) :
    C(P × Disc, P × Disc) :=
  ⟨fun x ↦ (x.1, projection hk x.2),
    continuous_fst.prodMk ((projection hk).continuous.comp continuous_snd)⟩

-- Checks the parameter and power coordinates at the added point.
example {P : Type*} [TopologicalSpace P] (b : P) :
    (filledProjection P (k := 2) (by decide) (b, ⟨0, by norm_num⟩)).1 = b := rfl

-- Checks that squaring preserves the parameter and sends one half to one quarter.
example {P : Type*} [TopologicalSpace P] (b : P) :
    (puncturedProjection P (k := 2) (by decide) (b, ⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩)).1 = b ∧
    (puncturedProjection P (k := 2) (by decide) (b, ⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩)).2.val =
      1 / 4 := by
  refine ⟨rfl, ?_⟩
  change (1 / 2 : ℂ) ^ 2 = 1 / 4
  norm_num

/-- Rotation by a unit-modulus scalar extends to a homeomorphism of the filled disc.
The scalars with `ζ ^ k = 1` act by deck transformations of the degree-`k` projection.
Source: Forster, Lectures on Riemann Surfaces, §2. -/
def rotation (ζ : ℂ) (hζ : ‖ζ‖ = 1) : Disc ≃ₜ Disc where
  toFun z := ⟨ζ * z.val, by simpa only [norm_mul, hζ, one_mul] using z.property⟩
  invFun z := ⟨ζ⁻¹ * z.val, by simpa only [norm_mul, norm_inv, hζ, inv_one, one_mul]
    using z.property⟩
  left_inv z := by
    have hn : ζ ≠ 0 := by
      intro h
      simp [h] at hζ
    apply Subtype.ext
    change ζ⁻¹ * (ζ * z.val) = z.val
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  right_inv z := by
    have hn : ζ ≠ 0 := by
      intro h
      simp [h] at hζ
    apply Subtype.ext
    change ζ * (ζ⁻¹ * z.val) = z.val
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- The root-of-unity rotation commutes with the power projection.
Source: `mul_pow` and the root-of-unity equation. -/
theorem projection_rotation {k : ℕ} (hk : 0 < k) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (hroot : ζ ^ k = 1) (z : Disc) : projection hk (rotation ζ hζ z) = projection hk z := by
  apply Subtype.ext
  change (ζ * z.val) ^ k = z.val ^ k
  rw [mul_pow, hroot, one_mul]

/-- View the root-of-unity equation in the scalar field.
Source: `mem_rootsOfUnity` and `Units.val_pow_eq_pow_val`. -/
theorem rootsOfUnity_scalar_pow {k : ℕ} (ζ : rootsOfUnity k ℂ) : ((ζ.val : ℂˣ) : ℂ) ^ k = 1 := by
  have hunit : ζ.val ^ k = 1 := (mem_rootsOfUnity k ζ.val).mp ζ.property
  rw [← Units.val_pow_eq_pow_val, hunit, Units.val_one]

/-- Each element of the root-of-unity group acts on the filled disc by rotation.
Source: `rootsOfUnity` and `rotation`. -/
def deck {k : ℕ} (hk : 0 < k) (ζ : rootsOfUnity k ℂ) : Disc ≃ₜ Disc :=
  rotation (ζ.val : ℂ) (Complex.norm_eq_one_of_pow_eq_one (rootsOfUnity_scalar_pow ζ) (Nat.ne_of_gt hk))

/-- The rotations satisfy the action laws and preserve the filled projection.
Source: complex multiplication and `projection_rotation`. -/
theorem deck_laws {k : ℕ} (hk : 0 < k) :
    (∀ z, deck hk 1 z = z) ∧
      (∀ ζ η z, deck hk (ζ * η) z = deck hk ζ (deck hk η z)) ∧
      (∀ ζ z, projection hk (deck hk ζ z) = projection hk z) := by
  refine ⟨?_, ?_, fun ζ z ↦ projection_rotation hk _ _ (rootsOfUnity_scalar_pow ζ) z⟩
  · intro z
    apply Subtype.ext
    change (1 : ℂ) * z.val = z.val
    exact one_mul _
  · intro ζ η z
    apply Subtype.ext
    change ((ζ.val : ℂ) * (η.val : ℂ)) * z.val = (ζ.val : ℂ) * ((η.val : ℂ) * z.val)
    exact mul_assoc _ _ _

-- Checks the order-two deck generator on a point away from the added centre.
example :
    let ζ : rootsOfUnity 2 ℂ := ⟨-1, by simp [mem_rootsOfUnity]⟩
    (deck (by decide) ζ ⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩).val = -1 / 2 := by
  change (-1 : ℂ) * (1 / 2) = -1 / 2
  norm_num

-- Checks the nonidentity deck rotation of the degree-two fill.
example : (rotation (-1) (by norm_num) ⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩).val = -1 / 2 := by
  change (-1 : ℂ) * (1 / 2) = -1 / 2
  norm_num

/-- A based square-root sheet over a prescribed nonzero disc coordinate.
Source: the principal complex logarithm and `Complex.exp_log`. -/
def squareRoot (w : Punctured) : {z : Punctured // z.val ^ 2 = w.val} := by
  let q := Complex.log w.val / 2
  have hsq : Complex.exp q ^ 2 = w.val := by
    rw [pow_two, ← Complex.exp_add, show q + q = Complex.log w.val by dsimp [q]; ring,
      Complex.exp_log w.property.1]
  have hnorm : ‖Complex.exp q‖ < 1 := by
    by_contra! h
    have hpow : 1 ≤ ‖Complex.exp q‖ ^ 2 := one_le_pow₀ h
    rw [← norm_pow, hsq] at hpow
    exact (not_le_of_gt w.property.2) hpow
  exact ⟨⟨Complex.exp q, Complex.exp_ne_zero q, hnorm⟩, hsq⟩

-- Checks the selected based coordinate lies over the prescribed point.
example (w : Punctured) : (squareRoot w).val.val ^ 2 = w.val := (squareRoot w).property

end HodgeLean.Foundations.Library.Hurwitz.PowerDisc

namespace HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFill

open HodgeLean.Foundations.Library.Hurwitz
open MarkedFullBaseChart (position)
open MarkedFullBaseCentredChart
open MarkedFullBaseDescent (Configuration)

/-- The normalized punctured disc at a fixed labelled centre, with affine scale `R`.
Source: the separation inequality of `centredChart`. -/
def centreDisc (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (j : Fin 20) : C(PowerDisc.Punctured, CentreComplement c) where
  toFun z := ⟨(position c j + (R : ℂ) * z.val : ℂ), by
    rintro ⟨i, hi⟩
    have he : position c i = position c j + (R : ℂ) * z.val := by
      exact OnePoint.coe_injective hi
    by_cases hij : i = j
    · subst i
      have hz : (R : ℂ) * z.val = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
      exact (mul_ne_zero (by exact_mod_cast (ne_of_gt hR)) z.property.1) hz
    · have hd : dist (position c i) (position c j) < R := by
        rw [he, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hR]
        exact mul_lt_of_lt_one_right hR z.property.2
      linarith [hsep i j hij]⟩
  continuous_toFun := (OnePoint.continuous_coe.comp
    (continuous_const.add (continuous_const.mul continuous_subtype_val))).subtype_mk _

-- Checks the normalized coordinate evaluates at the chosen branch centre plus its offset.
example (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j)) (j : Fin 20)
    (z : PowerDisc.Punctured) :
    (centreDisc c hR hsep j z).val =
      ((position c j + (R : ℂ) * z.val : ℂ) : OnePoint ℂ) := rfl

/-- The disc moves through the existing centred sphere chart on one parameter component.
Source: `centredChart_isHomeomorph` and `centreDisc`. -/
def movingDiscChart (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) : C(pathComponent b × PowerDisc.Punctured, Configuration) :=
  ⟨fun z ↦ (centredChart c hR hsep (z.1.val, centreDisc c hR hsep j z.2)).val,
    continuous_subtype_val.comp ((centredChart_isHomeomorph c hR hsep).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((centreDisc c hR hsep j).continuous.comp continuous_snd)))⟩

-- Checks the moving disc still lies over the original parameter.
example (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (z : pathComponent b × PowerDisc.Punctured) :
    (movingDiscChart c hR hsep b j z).val.1 = z.1.val.val := rfl

/-- Pull the global sheet space back to the moving punctured disc.
Source: `MarkedFullBaseGlobalSheet.projection` and `movingDiscChart`. -/
abbrev DiscSheets (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) :=
  {p : (pathComponent b × PowerDisc.Punctured) × MarkedFullBaseGlobalSheet.Total //
    MarkedFullBaseGlobalSheet.projection p.2 = movingDiscChart c hR hsep b j p.1}

-- Checks a global sheet over a chart point gives a point of the pullback.
example (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (z : pathComponent b × PowerDisc.Punctured)
    (x : MarkedFullBaseGlobalSheet.Total)
    (hx : MarkedFullBaseGlobalSheet.projection x = movingDiscChart c hR hsep b j z) :
    DiscSheets c hR hsep b j := ⟨(z, x), hx⟩

/-- Project the selected orbit of global sheets to the normalized punctured disc product.
Source: the first projection of the pullback `DiscSheets`. -/
def discSheetProjection {c : boundary_punctured 17} {R : ℝ} {hR : 0 < R}
    {hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j)}
    {b : CentredParameters c R} {j : Fin 20} (x : DiscSheets c hR hsep b j) :
    C(pathComponent x, pathComponent b × PowerDisc.Punctured) :=
  ⟨fun y ↦ y.val.val.1, continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)⟩

-- Checks the basepoint projects to its chart coordinate.
example {c : boundary_punctured 17} {R : ℝ} {hR : 0 < R}
    {hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j)}
    {b : CentredParameters c R} {j : Fin 20} (x : DiscSheets c hR hsep b j) :
    discSheetProjection x ⟨x, Joined.refl x⟩ = x.val.1 := rfl

/-- The explicit based point of the model over a global sheet's chart coordinate.
Source: `discSheetProjection` and `PowerDisc.squareRoot`. -/
def discModelPoint {c : boundary_punctured 17} {R : ℝ} {hR : 0 < R}
    {hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j)}
    {b : CentredParameters c R} {j : Fin 20} (x : DiscSheets c hR hsep b j) :
    pathComponent b × PowerDisc.Punctured :=
  (x.val.1.1, (PowerDisc.squareRoot x.val.1.2).val)

/-- The model and the global local sheet basepoints project to the same chart point.
Source: the defining square-root equation of `PowerDisc.squareRoot`. -/
theorem discModelPoint_projects {c : boundary_punctured 17} {R : ℝ} {hR : 0 < R}
    {hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j)}
    {b : CentredParameters c R} {j : Fin 20} (x : DiscSheets c hR hsep b j) :
    discSheetProjection x ⟨x, Joined.refl x⟩ =
      PowerDisc.puncturedProjection _ (k := 2) (by decide) (discModelPoint x) := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    exact (PowerDisc.squareRoot x.val.1.2).property.symm

-- Checks the model sheet chosen over x has the original parameter coordinate.
example {c : boundary_punctured 17} {R : ℝ} {hR : 0 < R}
    {hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j)}
    {b : CentredParameters c R} {j : Fin 20} (x : DiscSheets c hR hsep b j) :
    (discModelPoint x).1 = x.val.1.1 := rfl

end HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFill
