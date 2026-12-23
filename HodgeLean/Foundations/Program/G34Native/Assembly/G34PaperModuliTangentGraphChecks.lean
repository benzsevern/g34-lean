module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentGraphDefs
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodNormalization
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodRiemann
public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothLifts
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Matrix.Basis

/-! # Independent signed graph and theta checks at the G34 origin -/

@[expose] public section

open AlgebraicGeometry
open HodgeLean.Foundations.Library.Families.WeilModuli
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentGraph

open G34PaperModuliTangentSupport
open HodgeLean.Foundations.Library.Families.WeilModuliTwistKernel (PairedGraphLifts)

local notation "SquareZero[" V "]" => TrivSqZeroExt ℂ V

example {a b : ℤ} {sig N n : ℕ} {δ : Fin (2 * sig) → ℕ} [∀ i, NeZero (δ i)]
    {S : Type} [CommRing S]
    (u : WeilPair (QuadraticAlgebra ℤ a b) star sig (2 * sig) (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) S) :
    (forgetTheta u).1.val = u.1.val ∧ (forgetTheta u).2 = u.2 :=
  ⟨rfl, rfl⟩

/-- The off-diagonal dual-number direction requires a nonzero coefficient and its negative
in the transposed position. Both zero and the opposite sign fail the pairing equation. -/
theorem pairedGraphs_dualNumber_offDiagonal :
    let G : PairedGraphLifts 2 ℂ :=
      PairedGraphLifts.firstMatrix.symm (Matrix.single (1 : Fin 2) 0 (1 : ℂ))
    (G.1.1 1 0).snd = 1 ∧ (G.1.2 0 1).snd = -1 ∧
      (G.1.1 1 0).snd + 0 ≠ 0 ∧ (G.1.1 1 0).snd + 1 ≠ 0 := by
  intro G
  have hfirst : (G.1.1 1 0).snd = 1 := by
    change (TrivSqZeroExt.inr (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) 1 0) :
      SquareZero[ℂ]).snd = 1
    simp only [Matrix.single_apply_same, TrivSqZeroExt.snd_inr]
  have hsecond : (G.1.2 0 1).snd = -1 := by
    change (-(TrivSqZeroExt.inr (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) 1 0) :
      SquareZero[ℂ])).snd = -1
    simp only [Matrix.single_apply_same, TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_inr]
  rw [hfirst, hsecond]
  norm_num

example :
    let G : PairedGraphLifts 2 ℂ :=
      PairedGraphLifts.firstMatrix.symm (Matrix.single (1 : Fin 2) 0 (1 : ℂ))
    (PairedGraphLifts.map (0 : ℂ →ₗ[ℂ] ℂ) G).1.1 1 0 = 0 := by
  intro G
  change TrivSqZeroExt.map (0 : ℂ →ₗ[ℂ] ℂ) (G.1.1 1 0) = 0
  apply TrivSqZeroExt.ext
  · simpa only [TrivSqZeroExt.fst_map, TrivSqZeroExt.fst_zero] using G.2.1 1 0
  · simp only [TrivSqZeroExt.snd_map, TrivSqZeroExt.snd_zero, LinearMap.zero_apply]

example {a b : ℤ} {sig d n : ℕ}
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme (2 * sig) (d + 1) n S → Prop}
    (u : WeilPair (QuadraticAlgebra ℤ a b) star sig (2 * sig) (d + 1) n Q ℂ)
    (h : PointedWeilPairGraphComparison a b u) :
    Nonempty (PointedWeilPairClasses u ℂ ≃ Matrix (Fin sig) (Fin sig) ℂ) := by
  obtain ⟨γ, -⟩ := h
  exact ⟨(γ ℂ).trans PairedGraphLifts.firstMatrix⟩

set_option maxHeartbeats 400000 in
/-- At the marked rank-four origin the native off-diagonal coefficients are both
one. Reversing the positive-character displacement in the paired frame yields
coefficients one and minus one, with zero mixed trace pairing.
Source: G34 v1.5 §2.1 and van Geemen, LNM 1594, §§5.7–5.10. -/
theorem markedOrigin_offDiagonal_pairing_signed :
    let r := weil_period_normalization 3 1
    let Z : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single 1 0 1
    let B := (weil_period_E (weil_period_diag 3 1)).baseChange ℂ
    let c : ℂ := 2 / (Complex.I * (Real.sqrt 3 : ℂ))
    let l := weil_period_eigen r (-1) (Sum.inl 0)
    let l' := weil_period_eigen r (-1) (Sum.inr 1)
    let p := weil_period_eigen r 1 (Sum.inr 1)
    let p' := weil_period_eigen r 1 (Sum.inl 0)
    let a := weil_period_spectral (-1) (Sum.inr 1) (weil_period_frame r Z (Sum.inl 0)) /
      (2 * (r (Sum.inr 1) : ℂ))
    let b := weil_period_spectral 1 (Sum.inl 0) (weil_period_frame r Z (Sum.inr 1)) /
      (2 * (r (Sum.inl 0) : ℂ))
    let mixed (x y : ℂ) := B (x • l') p + B l ((-y) • p')
    a = 1 ∧ b = 1 ∧ B l' p = -c ∧ B l p' = c ∧
      (a, -b) = (1, -1) ∧ mixed a (-b) = 0 ∧
      mixed a 0 ≠ 0 ∧ mixed a 1 ≠ 0 := by
  intro r Z B c l l' p p' a b mixed
  have hr (i : Fin 4 ⊕ Fin 4) : (2 : ℂ) * (r i : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (by exact_mod_cast weil_period_normalization_ne 3 1 (by norm_num) i)
  have ha : a = 1 := by
    change weil_period_spectral (-1) (Sum.inr 1) (weil_period_frame r Z (Sum.inl 0)) /
      (2 * (r (Sum.inr 1) : ℂ)) = 1
    apply (div_eq_one_iff_eq (hr (Sum.inr 1))).2
    simp [Z, weil_period_frame, weil_period_spectral_eigen, Matrix.single_apply,
      one_add_one_eq_two, mul_comm]
  have hb : b = 1 := by
    change weil_period_spectral 1 (Sum.inl 0) (weil_period_frame r Z (Sum.inr 1)) /
      (2 * (r (Sum.inl 0) : ℂ)) = 1
    apply (div_eq_one_iff_eq (hr (Sum.inl 0))).2
    simp [Z, weil_period_frame, weil_period_spectral_eigen, Matrix.single_apply,
      one_add_one_eq_two, mul_comm]
  have hnorm := weil_period_normalization_sign 3 1 (by norm_num)
  have htwo : (1 : ℂ) - (-1) = 2 := by norm_num
  have hl : B l' p = -c := by
    simpa only [eq_self, ite_true, Sum.elim_inr, htwo, neg_one_mul] using
      weil_period_pairing_normalized (weil_period_diag 3 1) r hnorm (-1) 1 (Sum.inr 1) (Sum.inr 1)
  have hp : B l p' = c := by
    simpa only [eq_self, ite_true, Sum.elim_inl, htwo, one_mul] using
      weil_period_pairing_normalized (weil_period_diag 3 1) r hnorm (-1) 1 (Sum.inl 0) (Sum.inl 0)
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)))
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero hs)
  have hm (x y : ℂ) : mixed x y = -(x + y) * c := by
    change B (x • l') p + B l ((-y) • p') = _
    rw [map_smul, LinearMap.smul_apply, map_smul, hl, hp]
    simp only [smul_eq_mul]
    ring
  refine ⟨ha, hb, hl, hp, by rw [ha, hb], ?_, ?_, ?_⟩
  · rw [hm, ha, hb]
    simp
  · rw [hm, ha]
    exact mul_ne_zero (by norm_num) hc
  · rw [hm, ha]
    exact mul_ne_zero (by norm_num) hc

set_option maxHeartbeats 400000 in
/-- Over the complex dual numbers a type of eight twos has the wrong frame
cardinality for degree 6561. The zero family also fails the frame basis test
over every faithfully flat extension.
Source: G34 v1.5 §2.1 and the FLT port at 6e837e75 (2026), `ThetaTypeLocally`. -/
theorem g34Theta_wrongType_dualNumbers {n : ℕ}
    (X : PolarisedAbelianScheme 8 (6560 + 1) n (SquareZero[ℂ])) :
    (¬ PolarisedAbelianScheme.ThetaTypeLocally (fun _ : Fin 8 ↦ (2 : ℕ)) (SquareZero[ℂ]) X) ∧
    ∀ (R : Type) [CommRing R] [Algebra (SquareZero[ℂ]) R]
      [Module.FaithfullyFlat (SquareZero[ℂ]) R] (X' : FramedPolarisedAbelianScheme 8 6560 n R),
      X'.frame.σ ≠ 0 := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (6560 + 1) :=
      ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero 6560)⟩
    let ι := algebraMap ℂ (SquareZero[ℂ])
    have hzpow : (ι z) ^ (6560 + 1) = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
    have hzunit (j : ℕ) (hj : 0 < j) (hj' : j < 6560 + 1) : IsUnit (1 - (ι z) ^ j) := by
      have hu : IsUnit (1 - z ^ j) :=
        isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hj.ne' hj').symm)
      simpa only [map_sub, map_one, map_pow] using hu.map ι
    have hcard := HodgeLean.Foundations.Library.Families.ThetaModuliSmooth.prod_eq_of_thetaTypeLocally
      (fun _ : Fin 8 ↦ (2 : ℕ)) X h (ι z) hzpow hzunit
    norm_num [Finset.prod_const] at hcard
  · intro R _ _ _ X' hz
    haveI : Nontrivial R := (TensorProduct.lid (SquareZero[ℂ]) R).symm.toEquiv.nontrivial
    have h := X'.frame_basis
    unfold Scheme.Modules.IsSectionBasisOn at h
    rw [hz] at h
    have hcoeff : (fun _ : Fin (6560 + 1) ↦ (0 : R)) = fun _ ↦ 1 := h.1 (by simp)
    exact zero_ne_one (congrFun hcoeff 0)

#print axioms pairedGraphs_dualNumber_offDiagonal
#print axioms markedOrigin_offDiagonal_pairing_signed
#print axioms g34Theta_wrongType_dualNumbers

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentGraph

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSupport

set_option maxHeartbeats 400000 in
/-- The off-diagonal direction `E₁₀` has a nonzero derivative in both paired spectral
coordinates of the normalized Hodge graph at the split marking.
Source: G34 v1.5, §2.1 (checked against source), and `weil_period_frame`. -/
theorem offDiagonal_marked_graph_derivative :
    let r := weil_period_normalization 3 1
    let Z (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single 1 0 z
    let a := 2 * (r (Sum.inr 1) : ℂ)
    let b := 2 * (r (Sum.inl 0) : ℂ)
    HasDerivAt (fun z ↦ weil_period_spectral (-1) (Sum.inr 1)
      (weil_period_frame r (Z z) (Sum.inl 0))) a 0 ∧
    HasDerivAt (fun z ↦ weil_period_spectral 1 (Sum.inl 0)
      (weil_period_frame r (Z z) (Sum.inr 1))) b 0 ∧ a ≠ 0 ∧ b ≠ 0 := by
  intro r Z a b
  have ha : (fun z ↦ weil_period_spectral (-1) (Sum.inr 1)
      (weil_period_frame r (Z z) (Sum.inl 0))) = fun z ↦ a * z := by
    funext z
    simp [a, Z, weil_period_frame, weil_period_spectral_eigen, Matrix.single_apply, one_add_one_eq_two, mul_comm]
  have hb : (fun z ↦ weil_period_spectral 1 (Sum.inl 0)
      (weil_period_frame r (Z z) (Sum.inr 1))) = fun z ↦ b * z := by
    funext z
    simp [b, Z, weil_period_frame, weil_period_spectral_eigen, Matrix.single_apply, one_add_one_eq_two, mul_comm]
  rw [ha, hb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℂ)).const_mul a
  · simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℂ)).const_mul b
  · exact mul_ne_zero (by norm_num) (by exact_mod_cast weil_period_normalization_ne 3 1 (by norm_num) (Sum.inr 1))
  · exact mul_ne_zero (by norm_num) (by exact_mod_cast weil_period_normalization_ne 3 1 (by norm_num) (Sum.inl 0))

#print axioms offDiagonal_marked_graph_derivative

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSupport
