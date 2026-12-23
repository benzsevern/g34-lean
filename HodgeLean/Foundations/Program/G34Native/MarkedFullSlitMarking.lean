module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullSlitMarkingProofs
import HodgeLean.Foundations.Program.G34Native.BoundaryMonodromyCertificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Implication from the marking square to the A6
range/intersection, using filtration compatibility of the supplied variation. -/

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs
open scoped BigOperators Matrix UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullSlitMarking

open MarkedFullSlitFrame (embed plane pullback)

local notation "Base" => (Fin 17 → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "root" => (hp_embed QuadraticAlgebra.omega)
local notation "fibreRoot" => (2 * hp_embed g34b_ω + 1)
local notation "chartL" => marked_root_limit_chart true

/-- Supply A6's left marking compatibility from the square.
Source: G34 v1.5, Lemmas 8.2–8.3 and proof of Proposition 8.5;
`MarkedDiagonalIntegralDataOf.compare_filtration`. -/
theorem full_slit_marking_of_square
    {W : TopologicalSpace.Opens Base}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hscale : ∀ t : marked_smoothing_domain W, pullback D t.val ∈ boundary_punctured 17)
    (hu : ∀ j, IsNilpotent
      ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1))
    (ε : ℤ) (c : Fin 17 → ℕ)
    (hSquare : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re),
      referenceComparison D b hb ∘ₗ embed D true ∘ₗ
        printedUntwist ε c (chartPoint D b hb).val =
          printedInclusion (s := s) (chartPoint D b hb)) :
    ∀ t : marked_smoothing_domain W,
      (printedPlane (s := s) ε c t).map (embed D true) =
        plane D t.val (hscale t) ⊓ (marked_diagonal_operator D).eigenspace root :=
  full_slit_marking_of_square_aux D hscale hu ε c hSquare

-- Check the evaluation point using the actual chart and radius.
example
    {W : TopologicalSpace.Opens Base}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) :
    pullback D (chartPoint D _ D.reference_pos).val =
      (boundary_cover 17 (fun _ ↦ D.reference)).val := by
  funext j
  change (D.radius : ℂ) * (boundary_cover 17 (fun _ ↦ D.reference)).val j / (D.radius : ℂ) = _
  have hr : (D.radius : ℂ) ≠ 0 := by exact_mod_cast D.radius_pos.ne'
  rw [mul_comm, mul_div_cancel_right₀ _ hr]

-- Test the deposited sixth logarithm in the left chart, at a nonzero logarithm.
private def testMultiplicity : Fin 17 → ℕ := fun j ↦ if j = 5 then 2 else 0

private theorem test_log_coefficient :
    Complex.log (-1) / (2 * Real.pi * Complex.I) = (1 / 2 : ℂ) := by
  rw [Complex.log_neg_one]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp, Complex.I_ne_zero]

private theorem test_untwist_head (ε : ℤ) (q : ℂ) :
    (printedUntwist ε testMultiplicity (fun _ ↦ q)
      (0, Pi.single (2 : Fin 4) 1)).1 2 =
      -(4 * (ε : ℂ) * (Complex.log q / (2 * Real.pi * Complex.I))) := by
  let j₀ : Fin 17 := 5
  let A : Fin 17 → Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := fun j ↦
    (Complex.log q / (2 * Real.pi * Complex.I)) • g34b_Mlog hp_embed ε testMultiplicity j
  have hsum : (∑ j, A j) = A j₀ := by
    apply Finset.sum_eq_single j₀
    · intro j _ hj
      simp [A, g34b_Mlog, testMultiplicity, show j ≠ 5 from hj]
    · simp
  have hentry : (g34b_N 5).map hp_embed (Sum.inl 2) (Sum.inr 2) = (2 : ℂ) := by
    change hp_embed (g34b_N 5 (Sum.inl 2) (Sum.inr 2)) = 2
    rw [show g34b_N 5 (Sum.inl 2) (Sum.inr 2) = 2 from rfl, map_ofNat]
  have hx : (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm
      (0, Pi.single (2 : Fin 4) 1) =
      Pi.single (Sum.inr (2 : Fin 4) : Fin 4 ⊕ Fin 4) 1 := by
    funext i
    cases i <;> simp [LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl,
      LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr, Pi.single_apply]
  change ((0 : Block) 2 - ((∑ j, A j) *ᵥ
    ((LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm
      (0, Pi.single (2 : Fin 4) 1))) (Sum.inl 2)) = _
  rw [hsum, hx, Matrix.mulVec_single_one]
  have hm : testMultiplicity (5 : Fin 17) = 2 := by decide
  simp only [A, j₀, g34b_Mlog, Matrix.col, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, hentry, hm,
    Pi.zero_apply, zero_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
  ring

private theorem test_untwist_coordinate (ε : ℤ) :
    (printedUntwist ε testMultiplicity (fun _ ↦ -1)
      (0, Pi.single (2 : Fin 4) 1)).1 2 = -(2 * (ε : ℂ)) := by
  rw [test_untwist_head, test_log_coefficient]
  ring

-- Specialize the forward cancellation to the deposited action. The model's
-- transport and inclusion are identities, and its comparison is the forward
-- action in the same chart.
example :
    let coords := LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ
    let L := Matrix.toLin' (∑ j, (Complex.log (-1) / (2 * Real.pi * Complex.I)) •
      g34b_Mlog hp_embed 1 testMultiplicity j)
    let x : Block × Block := (0, Pi.single (2 : Fin 4) 1)
    coords ((LinearMap.id + L : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ))
      (coords.symm (printedUntwist 1 testMultiplicity (fun _ ↦ -1) x))) = x := by
  intro coords L x
  let A : Fin 17 → Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := fun j ↦
    (Complex.log (-1) / (2 * Real.pi * Complex.I)) • g34b_Mlog hp_embed 1 testMultiplicity j
  have hpair (i j : Fin 17) : A i * A j = 0 := by
    have hN : (g34b_N i).map hp_embed * (g34b_N j).map hp_embed = 0 := by
      change hp_embed.mapMatrix (g34b_N i) * hp_embed.mapMatrix (g34b_N j) = 0
      rw [← map_mul, g34b_h1 i j, map_zero]
    simp only [A, g34b_Mlog, smul_mul_assoc, mul_smul_comm, hN, smul_zero]
  have hsq : L.comp L = 0 := by
    change (Matrix.toLin' (∑ j, A j)).comp (Matrix.toLin' (∑ j, A j)) = 0
    rw [← Matrix.toLin'_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, hpair, Finset.sum_const_zero, map_zero]
  change coords ((LinearMap.id + L : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ))
    (coords.symm (coords ((LinearMap.id - L : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ)) (coords.symm x))))) = x
  rw [coords.symm_apply_apply]
  let y := coords.symm x
  have hy : L (L y) = 0 :=
    congrArg (fun f : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ) ↦ f y) hsq
  have hcancel : (LinearMap.id + L : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ)) ((LinearMap.id - L : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ)) y) = y := by
    change (y - L y) + L (y - L y) = y
    rw [map_sub, hy, sub_zero, sub_add_cancel]
  change coords ((LinearMap.id + L : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ)) ((LinearMap.id - L : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ)) y)) = x
  rw [hcancel, coords.apply_symm_apply]

-- Independent slice of the common plane: the right axis is free in the plane
-- and vanishes on the left summand. The surviving line has head equal to
-- minus twice the tail at coordinate two.
example :
    let x : Block × Block := (0, Pi.single (2 : Fin 4) 1)
    let u := printedUntwist 1 testMultiplicity (fun _ ↦ -1) x
    let uRev := printedUntwist (-1) testMultiplicity (fun _ ↦ -1) x
    let common : Set (ℂ × ℂ × ℂ) := {v | v.1 = -2 * v.2.1}
    let left : Set (ℂ × ℂ × ℂ) := {v | v.2.2 = 0}
    common ∩ left = Set.range (fun a : ℂ ↦ (-2 * a, a, 0)) ∧
      u.1 2 = -2 ∧ uRev.1 2 = 2 ∧
      (u.1 2, 1, 0) ∈ common ∩ left ∧ (uRev.1 2, 1, 0) ∉ common ∩ left := by
  intro x u uRev common left
  have h : u.1 2 = -2 := by
    change (printedUntwist 1 testMultiplicity (fun _ ↦ -1) x).1 2 = _
    rw [show x = (0, Pi.single (2 : Fin 4) 1) from rfl, test_untwist_coordinate]
    norm_num
  have hRev : uRev.1 2 = 2 := by
    change (printedUntwist (-1) testMultiplicity (fun _ ↦ -1) x).1 2 = _
    rw [show x = (0, Pi.single (2 : Fin 4) 1) from rfl, test_untwist_coordinate]
    norm_num
  refine ⟨?_, h, hRev, ?_, ?_⟩
  · ext v
    rcases v with ⟨a, b, d⟩
    change (a = -2 * b ∧ d = 0) ↔ ∃ z : ℂ, (-2 * z, z, 0) = (a, b, d)
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨b, rfl⟩
    · rintro ⟨z, hz⟩
      cases hz
      exact ⟨rfl, rfl⟩
  · change u.1 2 = -2 * 1 ∧ (0 : ℂ) = 0
    rw [h, mul_one]
    exact ⟨rfl, rfl⟩
  · change ¬ (uRev.1 2 = -2 * 1 ∧ (0 : ℂ) = 0)
    rw [hRev]
    norm_num

-- Coordinate model with identity forward transport and comparison of the flat fibres.
private def slitRadius : ℝ := Real.exp (-(2 * Real.pi))

private theorem slitRadius_pos : 0 < slitRadius := Real.exp_pos _

private def slitPoint : boundary_punctured 17 :=
  ⟨fun _ ↦ (slitRadius : ℂ), fun _ ↦ by
    change 0 < ‖(slitRadius : ℂ)‖ ∧ ‖(slitRadius : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos slitRadius_pos]
    exact ⟨slitRadius_pos, Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])⟩⟩

private def slitShear : Module.End ℂ (ℂ × ℂ) :=
  (LinearMap.snd ℂ ℂ ℂ).prod 0

private theorem slit_log (k : ℝ) :
    Complex.log ((Real.exp (-(k * Real.pi)) : ℝ) : ℂ) =
      -(k * Real.pi : ℝ) := by
  rw [Complex.ofReal_exp, Complex.ofReal_neg]
  apply Complex.log_exp
  · simpa using (neg_neg_of_pos Real.pi_pos)
  · simpa using Real.pi_pos.le

private theorem slit_exp (z : ℂ) (v : ℂ × ℂ) :
    e1_expNil (z • slitShear) v = (v.1 + z * v.2, v.2) := by
  apply Prod.ext <;>
    simp [e1_expNil, Module.finrank_prod, Finset.sum_range_succ, slitShear,
      Module.End.one_eq_id]

-- The positive eigenspace is the coordinate plane with right coordinate zero.
-- The printed filtration is the line (-9*I*a,a), with a free right coordinate.
-- Its inverse image under the negative comparison is the common filtration.
set_option maxHeartbeats 400000 in
example :
    let b := slitPoint
    let t : Base := fun j ↦ (slitRadius : ℂ) * b.val j
    let z : ℂ := boundary_principalLift b 5
    let w := Complex.log (t 5) / (2 * Real.pi * Complex.I)
    let u := (printedUntwist 1 testMultiplicity t (0, Pi.single (2 : Fin 4) 1)).1 2
    let printed := Set.range (fun a : ℂ ↦ (u * a, a, (0 : ℂ)))
    let common : Set (ℂ × ℂ × ℂ) := {v |
      (e1_expNil (-z • slitShear) (v.1, v.2.1)).1 = -9 * Complex.I * v.2.1}
    let positive : Set (ℂ × ℂ × ℂ) := {v | v.2.2 = 0}
    let expected := Set.range (fun a : ℂ ↦ (-8 * Complex.I * a, a, (0 : ℂ)))
    (∀ j, 0 < (b.val j).re ∧ 0 < (t j).re) ∧ slitRadius ≠ 1 ∧
    z = Complex.I ∧ w = 2 * Complex.I ∧
    printed = expected ∧ common ∩ positive = expected ∧
    (e1_expNil (z • slitShear) (-8 * Complex.I, 1)).1 = -7 * Complex.I ∧
    (e1_expNil (z • slitShear) (-8 * Complex.I, 1)).1 ≠ -9 * Complex.I := by
  intro b t z w u printed common positive expected
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi := Complex.I_ne_zero
  have hz : z = Complex.I := by
    change 1 / (2 * (Real.pi : ℂ) * Complex.I) * Complex.log (slitRadius : ℂ) = _
    rw [show Complex.log (slitRadius : ℂ) = _ from slit_log 2]
    push_cast
    field_simp [hp, hi]
    linear_combination -Complex.I_sq
  have hw : w = 2 * Complex.I := by
    change Complex.log ((slitRadius : ℂ) * (slitRadius : ℂ)) /
      (2 * (Real.pi : ℂ) * Complex.I) = _
    have ht : (slitRadius : ℂ) * (slitRadius : ℂ) =
        ((Real.exp (-(4 * Real.pi)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [slitRadius, ← Real.exp_add]
      congr 1
      ring
    rw [ht, slit_log]
    push_cast
    field_simp [hp, hi]
    linear_combination -4 * Complex.I_sq
  refine ⟨?_, ?_, hz, hw, ?_, ?_, ?_, ?_⟩
  · intro j
    change 0 < (slitRadius : ℂ).re ∧ 0 < ((slitRadius : ℂ) * (slitRadius : ℂ)).re
    rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
    exact ⟨slitRadius_pos, mul_pos slitRadius_pos slitRadius_pos⟩
  · exact (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]) : slitRadius < 1).ne
  · have hu : u = -8 * Complex.I := by
      change (printedUntwist 1 testMultiplicity (fun _ ↦ (slitRadius : ℂ) * slitRadius)
        (0, Pi.single (2 : Fin 4) 1)).1 2 = _
      rw [test_untwist_head]
      change -(4 * (↑(1 : ℤ) : ℂ) * w) = _
      rw [hw]
      push_cast
      ring
    change Set.range (fun a : ℂ ↦ (u * a, a, (0 : ℂ))) = _
    rw [hu]
  · ext v
    rcases v with ⟨a, d, r⟩
    change (e1_expNil (-z • slitShear) (a, d)).1 = -9 * Complex.I * d ∧ r = 0 ↔
      ∃ q : ℂ, (-8 * Complex.I * q, q, (0 : ℂ)) = (a, d, r)
    rw [hz, slit_exp]
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨d, ?_⟩
      have ha : -8 * Complex.I * d = a := by linear_combination -h
      rw [ha]
    · rintro ⟨q, h⟩
      cases h
      refine ⟨?_, rfl⟩
      ring
  · rw [hz, slit_exp]
    ring
  · rw [hz, slit_exp]
    intro h
    apply hi
    linear_combination h / 2

end HodgeLean.Foundations.Program.G34Native.MarkedFullSlitMarking
