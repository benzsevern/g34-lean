module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingMeridianDefs
public import HodgeLean.Foundations.Program.DiagonalLimitComparison

@[expose] public section

noncomputable section
open scoped TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native

theorem marked_plumbing_pair_fullTurn_aux
    (j : Fin 17) (t : unitInterval) (k : Fin 20) :
    (marked_plumbing_configuration (marked_plumbing_positiveLoop j t)).val k =
      ((if j ∈ MarkedPlumbingAtlasDefs.plumbingChain k then
          MarkedPlumbingAtlasDefs.plumbingCenter j +
            ((k.val : ℂ) - MarkedPlumbingAtlasDefs.plumbingCenter j) *
              Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
        else (k.val : ℂ)) : OnePoint ℂ) := by
  let phase : ℂ := Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
  let q : Fin 17 → ℂ := fun i ↦ if i = j then phase else 1
  let leaf : ℂ := k.val
  let center := MarkedPlumbingAtlasDefs.plumbingCenter
  let rotate := center j + (leaf - center j) * phase
  have hchain : ∀ i : Fin 20, (MarkedPlumbingAtlasDefs.plumbingChain i).Nodup := by
    decide +kernel
  have hposition (chain : List (Fin 17)) (hn : chain.Nodup) :
      MarkedPlumbingAtlasDefs.plumbingPosition q leaf chain =
        if j ∈ chain then rotate else leaf := by
    induction chain with
    | nil => simp only [MarkedPlumbingAtlasDefs.plumbingPosition, List.not_mem_nil, if_false]
    | cons i tail ih =>
      obtain ⟨hmem, htail⟩ := List.nodup_cons.mp hn
      rw [MarkedPlumbingAtlasDefs.plumbingPosition, ih htail]
      by_cases hij : i = j
      · subst i
        simp only [q, if_true, hmem, if_false, List.mem_cons, true_or, rotate, center]
        exact congrArg (MarkedPlumbingAtlasDefs.plumbingCenter j + ·) (mul_comm _ _)
      · simp only [q, hij, if_false, one_mul, add_sub_cancel, List.mem_cons, Ne.symm hij,
          false_or]
  change ((MarkedPlumbingAtlasDefs.plumbingPosition q leaf
    (MarkedPlumbingAtlasDefs.plumbingChain k) : ℂ) : OnePoint ℂ) =
      ((if j ∈ MarkedPlumbingAtlasDefs.plumbingChain k then rotate else leaf) : OnePoint ℂ)
  have hleaf := hposition _ (hchain k)
  by_cases h : j ∈ MarkedPlumbingAtlasDefs.plumbingChain k
  · simp only [h, if_true] at hleaf ⊢
    exact congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) hleaf
  · simp only [h, if_false] at hleaf ⊢
    exact congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) hleaf

theorem marked_transport_log_of_inverse_action_aux
    {K L W E : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup E] [Module L E]
    (T : Module.End K W) (J : E →ₗ[L] L ⊗[K] W) (N : Module.End L E)
    (hT : (T - 1) ^ 2 = 0)
    (hact : T.baseChange L ∘ₗ J = J ∘ₗ (1 - N)) :
    (e1_monodromyLog T).baseChange L ∘ₗ J = -(J ∘ₗ N) := by
  rw [e1_monodromyLog_eq_sub_one_of_sq_zero T hT, LinearMap.baseChange_sub,
    LinearMap.baseChange_one]
  change (T.baseChange L - LinearMap.id) ∘ₗ J = -(J ∘ₗ N)
  rw [LinearMap.sub_comp, LinearMap.id_comp, hact]
  change J ∘ₗ (LinearMap.id - N) - J = -(J ∘ₗ N)
  rw [LinearMap.comp_sub, LinearMap.comp_id, sub_sub_cancel_left]

#print axioms marked_plumbing_pair_fullTurn_aux
#print axioms marked_transport_log_of_inverse_action_aux
end HodgeLean.Foundations.Program.G34Native
