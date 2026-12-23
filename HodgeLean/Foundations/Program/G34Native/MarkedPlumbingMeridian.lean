module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingMeridianProofs

/-! Implication from the affine plumbing chart to explicit labelled tracks
for each coordinate, and from square-zero transport with an inverse
action comparison to the signed logarithm after scalar extension. -/

@[expose] public section

noncomputable section
open scoped TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native

/-- A positive turn rotates the labels whose chains contain the chosen interval
about its midpoint and fixes all other labels.
Source: G34 v1.5, Lemma 8.2 and Appendix A, the seventeen intervals. -/
theorem marked_plumbing_pair_fullTurn
    (j : Fin 17) (t : unitInterval) (k : Fin 20) :
    (marked_plumbing_configuration (marked_plumbing_positiveLoop j t)).val k =
      ((if j ∈ MarkedPlumbingAtlasDefs.plumbingChain k then
          MarkedPlumbingAtlasDefs.plumbingCenter j +
            ((k.val : ℂ) - MarkedPlumbingAtlasDefs.plumbingCenter j) *
              Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
        else (k.val : ℂ)) : OnePoint ℂ) :=
  marked_plumbing_pair_fullTurn_aux j t k

example :
    let t : unitInterval := ⟨1 / 4, by norm_num [Set.mem_Icc]⟩
    let q := (marked_plumbing_configuration (marked_plumbing_positiveLoop 5 t)).val
    q 4 = ((9 / 2 - Complex.I / 2 : ℂ) : OnePoint ℂ) ∧
    q 5 = ((9 / 2 + Complex.I / 2 : ℂ) : OnePoint ℂ) ∧
    q 6 = ((6 : ℂ) : OnePoint ℂ) := by
  let t : unitInterval := ⟨1 / 4, by norm_num [Set.mem_Icc]⟩
  have hangle : (t : ℝ) * (2 * Real.pi) = Real.pi / 2 := by
    change (1 / 4 : ℝ) * (2 * Real.pi) = Real.pi / 2
    ring
  have hphase : Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.I := by
    rw [hangle]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hcenter : MarkedPlumbingAtlasDefs.plumbingCenter 5 = (9 / 2 : ℂ) := by
    change ((5 : ℂ) + 6) / 2 - 1 = 9 / 2
    norm_num
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [marked_plumbing_pair_fullTurn 5 t 4, if_pos (by decide), hcenter, hphase]
    congr 1
    change (9 / 2 : ℂ) + (4 - 9 / 2) * Complex.I = 9 / 2 - Complex.I / 2
    ring
  · rw [marked_plumbing_pair_fullTurn 5 t 5, if_pos (by decide), hcenter, hphase]
    congr 1
    change (9 / 2 : ℂ) + (5 - 9 / 2) * Complex.I = 9 / 2 + Complex.I / 2
    ring
  · rw [marked_plumbing_pair_fullTurn 5 t 6, if_neg (by decide)]
    rfl

/-- A transport with square-zero increment has the signed logarithm dictated by its
action on a subspace in the fixed reference marking.
Source: G34 v1.5, Lemmas 8.2–8.3; e1_monodromyLog_eq_sub_one_of_sq_zero. -/
theorem marked_transport_log_of_inverse_action
    {K L W E : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup E] [Module L E]
    (T : Module.End K W) (J : E →ₗ[L] L ⊗[K] W) (N : Module.End L E)
    (hT : (T - 1) ^ 2 = 0)
    (hact : T.baseChange L ∘ₗ J = J ∘ₗ (1 - N)) :
    (e1_monodromyLog T).baseChange L ∘ₗ J = -(J ∘ₗ N) :=
  marked_transport_log_of_inverse_action_aux T J N hT hact

section

local notation "RationalIncrement" =>
  LinearMap.prod ((2 : ℚ) • LinearMap.snd ℚ ℚ ℚ) (0 : (ℚ × ℚ) →ₗ[ℚ] ℚ)
local notation "ComplexIncrement" =>
  LinearMap.prod ((2 : ℂ) • LinearMap.snd ℂ ℂ ℂ) (0 : (ℂ × ℂ) →ₗ[ℂ] ℂ)
local notation "Shear" => ((1 : Module.End ℚ (ℚ × ℚ)) - RationalIncrement)
local notation "ShearMarking" =>
  (LinearMap.smulRight (LinearMap.fst ℂ ℂ ℂ) ((1 : ℂ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)) +
    LinearMap.smulRight (LinearMap.snd ℂ ℂ ℂ) ((1 : ℂ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)))

example :
    (e1_monodromyLog Shear).baseChange ℂ (ShearMarking (0, 1)) =
        ShearMarking (-2, 0) ∧
      ShearMarking (-2, 0) ≠ 0 := by
  have hsq : (Shear - 1) ^ 2 = 0 := by
    rw [sub_right_comm, sub_self, zero_sub, neg_sq, pow_two]
    apply LinearMap.ext
    intro x
    change ((2 : ℚ) * 0, (0 : ℚ)) = (0, 0)
    norm_num
  have ht₁ : Shear (1, 0) = (1, 0) := by
    norm_num [LinearMap.prod_apply]
  have ht₂ : Shear (0, 1) = (-2, 1) := by
    norm_num [LinearMap.prod_apply]
  have ht₂split : ((-2, 1) : ℚ × ℚ) =
      (-2 : ℚ) • ((1, 0) : ℚ × ℚ) + (0, 1) := by
    norm_num [Prod.smul_mk]
  have hact : (Shear).baseChange ℂ ∘ₗ ShearMarking =
      ShearMarking ∘ₗ (1 - ComplexIncrement) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, map_add, map_smul, LinearMap.baseChange_tmul,
      ht₁, ht₂, LinearMap.sub_apply, Module.End.one_apply, LinearMap.prod_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, Prod.fst_sub, Prod.snd_sub, sub_zero]
    rw [ht₂split, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', ← Rat.cast_smul_eq_qsmul ℂ]
    norm_num only [Rat.cast_neg, Rat.cast_ofNat]
    let e₁ := (1 : ℂ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)
    let e₂ := (1 : ℂ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)
    change x.1 • e₁ + x.2 • ((-2 : ℂ) • e₁ + e₂) =
      (x.1 - 2 * x.2) • e₁ + (x.2 - 0) • e₂
    module
  have hlog := LinearMap.congr_fun
    (marked_transport_log_of_inverse_action Shear ShearMarking ComplexIncrement hsq hact) (0, 1)
  rw [LinearMap.comp_apply] at hlog
  constructor
  · rw [hlog, LinearMap.neg_apply, LinearMap.comp_apply, ← map_neg]
    congr 1
    norm_num [LinearMap.prod_apply]
  · intro hzero
    let first := (TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ).toLinearMap ∘ₗ
      (LinearMap.fst ℚ ℚ ℚ).baseChange ℂ
    have hfirst : first ((1 : ℂ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)) = 1 := by
      simp only [first, LinearMap.comp_apply, LinearMap.baseChange_tmul,
        LinearMap.fst_apply, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.rid_tmul,
        one_smul]
    have hproj := congrArg first hzero
    simp only [map_zero, LinearMap.add_apply, LinearMap.smulRight_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, zero_smul, add_zero, map_smul, hfirst,
      smul_eq_mul, mul_one] at hproj
    exact (by norm_num : (-2 : ℂ) ≠ 0) hproj

end
end HodgeLean.Foundations.Program.G34Native
