module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingRetainedSlotsProofs
import HodgeLean.Foundations.Program.G34Native.BasedCoverSignedWords

@[expose] public section

noncomputable section
open Set Topology HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)
local notation "D" => markedPlumbingSelectedCover
local notation "ref" => markedPlumbingSlitReference
local notation "T" => markedPlumbingPositiveChart

/-! Implication from the retained chart marking and its exact matrix values to the
simultaneous conjugacy used in the period comparison. -/

/-- Identify the based export with the chart transport, including its basepoint.
Source: `markedPlumbingBasePresentation`, `MarkedPlumbingPositiveChartProofs.sharedChart`,
and `NielsenPeripheralCoverExport.ofPresentationData`. -/
theorem marked_plumbing_retained_chart_basis (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : ↥(Slit e)) :
    let R := markedPlumbingRetainedReference e he
    let S := markedPlumbingSelectedRetained e he t
    let E := (T e he).move t
    (⟨S.y, S.gamma⟩ : Σ q : (D e he t).puncturedBase,
      Fin 20 → FundamentalGroup (D e he t).puncturedBase q) =
      ⟨E R.y, fun j ↦ FundamentalGroup.map ⟨E, E.continuous⟩ R.y (R.gamma j)⟩ := marked_plumbing_retained_chart_basis_aux e he t

/-- Use the exact printed values as the selected-cover side of simultaneous conjugacy.
Source: `markedPlumbingTransportedFamily_marking`, `printedMatrix_injective`,
and `MarkedPlumbingTransportComparisonProofs.comparison_over_chart`. -/
theorem marked_plumbing_retained_hconj (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (hslots : ∀ t,
      let R := markedPlumbingRetainedReference e he
      let E := (T e he).move t
      ∃ u : (D e he t).puncturedMap ⁻¹' {E R.y}, ∀ j,
        printedMatrix (((D e he t).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u
          (FundamentalGroup.map ⟨E, E.continuous⟩ R.y (R.gamma j))).unop) =
          g34h_tuple skelg34_omega j.rev) :
    MarkedPlumbingSimultaneousConjugacy e he := marked_plumbing_retained_hconj_aux e he hslots

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : ↥(Slit e)) :
    (markedPlumbingSelectedRetained e he t).y =
      (T e he).move t (markedPlumbingRetainedReference e he).y :=
  congrArg Sigma.fst (marked_plumbing_retained_chart_basis e he t)

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :=
  marked_plumbing_retained_hconj e he


private abbrev testExponent : Fin 17 → ℕ := markedRootPlumbingExponent

private theorem testPositive : ∀ j, 0 < testExponent j := by decide +kernel

local notation "r₀" => ref testExponent testPositive
local notation "C₀" => D testExponent testPositive r₀
local notation "R₀" => markedPlumbingRetainedReference testExponent testPositive
local notation "E₀" => CoverConfigurationTrivialization.move (T testExponent testPositive) r₀

private theorem referenceSlotMatrix :
    printedMatrix (printedMonodromy (Fin.rev (7 : Fin 20))) 2 5 = 1 := by
  change g34h_refl skelg34_omega 6 2 5 = 1
  norm_num [g34h_refl, g34h_rootNorm, g34h_root, Matrix.vecMulVec_apply,
    Matrix.one_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_six]

private theorem referenceRoot : (C₀).root = printedMonodromy :=
  (markedPrintedCover_marking (markedPlumbingSlitIndex testExponent testPositive r₀)).1

-- Evaluate the retained chart slot and the singleton word at the legacy reference.
set_option maxHeartbeats 400000 in
example :
    let S := markedPlumbingSelectedRetained testExponent testPositive r₀
    (⟨S.y, S.gamma⟩ : Σ q : (C₀).puncturedBase, Fin 20 → FundamentalGroup (C₀).puncturedBase q) =
      ⟨E₀ (R₀).y, fun j ↦ FundamentalGroup.map ⟨E₀, (E₀).continuous⟩ (R₀).y ((R₀).gamma j)⟩ ∧
    printedMatrix (((C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
      S.x (S.gamma 7)).unop) 2 5 = 1 ∧
    printedMatrix (BasedCoverSignedWords.eval (fun j : Fin 20 ↦ printedMonodromy j.rev)
      [(7, false)]) 2 5 = 1 := by
  dsimp only
  have h₀ : (r₀).val = 1 := rfl
  rw [markedPlumbingSelectedRetained, dite_eq_left h₀]
  refine ⟨?_, ?_, ?_⟩
  · have hid : (⟨E₀, (E₀).continuous⟩ : C((C₀).puncturedBase, (C₀).puncturedBase)) =
        ContinuousMap.id _ :=
      ContinuousMap.ext (T testExponent testPositive).move_reference
    suffices ∀ f : C((C₀).puncturedBase, (C₀).puncturedBase), f = ContinuousMap.id _ →
        (⟨(R₀).y, (R₀).gamma⟩ : Σ q : (C₀).puncturedBase, Fin 20 → FundamentalGroup (C₀).puncturedBase q) =
          ⟨f (R₀).y, fun j ↦ FundamentalGroup.map f (R₀).y ((R₀).gamma j)⟩ from this _ hid
    intro f hf
    subst f
    change (⟨(R₀).y, (R₀).gamma⟩ : Σ q : (C₀).puncturedBase, Fin 20 → FundamentalGroup (C₀).puncturedBase q) =
      ⟨(R₀).y, _⟩
    congr 1
    funext j
    obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective ((R₀).gamma j).toPath
    have hc' : FundamentalGroup.fromPath ⟦c⟧ = (R₀).gamma j :=
      congrArg FundamentalGroup.fromPath hc
    rw [← hc']
    exact (congrArg (fun q ↦ FundamentalGroup.fromPath ⟦q⟧) (Path.map_id c)).symm
  · have h := congrArg (fun a : MulOpposite PrintedReflectionGroup ↦ printedMatrix a.unop 2 5)
      ((R₀).monodromy 7)
    rw [referenceRoot] at h
    exact h.trans referenceSlotMatrix
  · simpa only [BasedCoverSignedWords.eval, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Bool.false_eq_true, ite_false, mul_one] using referenceSlotMatrix

-- Evaluate the two chart-mapped loops on the same retained reference tuple.
set_option maxHeartbeats 400000 in
example :
    let F₀ := markedPlumbingTransportedFamily testExponent testPositive r₀
    ∃ hb : (C₀).branch = F₀.branch,
      let E := (E₀).trans (Homeomorph.setCongr
        (congrArg (fun b : Fin 20 → OnePoint ℂ ↦ (Set.range b)ᶜ) hb))
      ∃ (u : (C₀).puncturedMap ⁻¹' {E₀ (R₀).y})
        (v : F₀.puncturedMap ⁻¹' {E (R₀).y}),
        printedMatrix ((F₀.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
          v (FundamentalGroup.map ⟨E, E.continuous⟩ (R₀).y ((R₀).gamma 7))).unop) 2 5 = 1 ∧
        printedMatrix (((C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
          u (FundamentalGroup.map ⟨E₀, (E₀).continuous⟩ (R₀).y ((R₀).gamma 7))).unop) 2 5 = 1 := by
  obtain ⟨href, _⟩ := markedPlumbingTransportedFamily_marking testExponent testPositive
  have evaluate (f : C((C₀).puncturedBase, (C₀).puncturedBase)) (hf : f = ContinuousMap.id _) :
      ∃ u : (C₀).puncturedMap ⁻¹' {f (R₀).y},
        printedMatrix (((C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u
          (FundamentalGroup.map f (R₀).y ((R₀).gamma 7))).unop) 2 5 = 1 := by
    subst f
    have hloop : FundamentalGroup.map (ContinuousMap.id _) (R₀).y ((R₀).gamma 7) = (R₀).gamma 7 := by
      obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective ((R₀).gamma 7).toPath
      have hc' : FundamentalGroup.fromPath ⟦c⟧ = (R₀).gamma 7 :=
        congrArg FundamentalGroup.fromPath hc
      rw [← hc']
      exact congrArg (fun q ↦ FundamentalGroup.fromPath ⟦q⟧) (Path.map_id c)
    refine ⟨(R₀).x, ?_⟩
    rw [hloop]
    have h := congrArg (fun a : MulOpposite PrintedReflectionGroup ↦ printedMatrix a.unop 2 5)
      ((R₀).monodromy 7)
    rw [referenceRoot] at h
    exact h.trans referenceSlotMatrix
  obtain ⟨u, hu⟩ := evaluate ⟨E₀, (E₀).continuous⟩
    (ContinuousMap.ext (T testExponent testPositive).move_reference)
  suffices ∀ (B : GaloisCurveCover PrintedReflectionGroup 20), B = C₀ →
      ∃ hb : (C₀).branch = B.branch,
        let E := (E₀).trans (Homeomorph.setCongr
          (congrArg (fun b : Fin 20 → OnePoint ℂ ↦ (Set.range b)ᶜ) hb))
        ∃ (u : (C₀).puncturedMap ⁻¹' {E₀ (R₀).y})
          (v : B.puncturedMap ⁻¹' {E (R₀).y}),
          printedMatrix ((B.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite v
            (FundamentalGroup.map ⟨E, E.continuous⟩ (R₀).y ((R₀).gamma 7))).unop) 2 5 = 1 ∧
          printedMatrix (((C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u
            (FundamentalGroup.map ⟨E₀, (E₀).continuous⟩ (R₀).y ((R₀).gamma 7))).unop) 2 5 = 1
    from this _ href
  intro B hB
  subst B
  let E : (C₀).puncturedBase ≃ₜ (C₀).puncturedBase := (E₀).trans (Homeomorph.setCongr rfl)
  have hE : (⟨E, E.continuous⟩ : C((C₀).puncturedBase, (C₀).puncturedBase)) =
      ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact congrArg Subtype.val ((T testExponent testPositive).move_reference z)
  obtain ⟨v, hv⟩ := evaluate ⟨E, E.continuous⟩ hE
  exact ⟨rfl, u, v, hv, hu⟩

-- The entry at chart slot j is the reflection indexed by the corresponding row of this list.
example :
    List.ofFn (fun j : Fin 20 ↦ j.rev.val / 2) =
      [9, 9, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 0, 0] := by
  decide +kernel

-- Moving forward one slot across a pair boundary changes the (0,0) entry.
example :
    printedMatrix (printedMonodromy (Fin.rev (15 : Fin 20))) 0 0 = 1 ∧
    printedMatrix (printedMonodromy (Fin.rev (16 : Fin 20))) 0 0 = 0 := by
  change g34h_refl skelg34_omega 2 0 0 = 1 ∧ g34h_refl skelg34_omega 1 0 0 = 0
  constructor
  · rw [g34h_refl, g34h_rootNorm_eq _ g34h_omega_sq_add]
    norm_num [g34h_root, Matrix.vecMulVec_apply, Matrix.one_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
  · rw [g34h_refl, g34h_rootNorm_eq _ g34h_omega_sq_add]
    norm_num [g34h_root, Matrix.vecMulVec_apply, Matrix.one_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]

-- A positive singleton and its inverse differ before passing to order-two labels.
example :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    BasedCoverSignedWords.eval (fun _ : Unit ↦ c) [((), false)] 0 = 1 ∧
      BasedCoverSignedWords.eval (fun _ : Unit ↦ c) [((), true)] 0 = 2 := by
  decide +kernel

end HodgeLean.Foundations.Program.G34Native
