module

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingAtlasProofs

/-! The Appendix A affine scales give ordered configurations on the punctured polydisc and a based
map to labelled braids. Implication from nonzero coordinates to distinct branch values. The relative
Prym comparison and its action on the printed eigensummand are not proved in this file. -/

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Distinct labels separate at the first pair of disjoint child intervals
in the Appendix A tree.
Source: G34 v1.5, Lemma 8.2 and Appendix A, interval table. -/
theorem marked_plumbing_distinct (q : marked_plumbing_neighborhood)
    (hq : ∀ j, q.val j ≠ 0) : Function.Injective (marked_plumbing_branches q.val) :=
  marked_plumbing_distinct_aux q hq

example (q : marked_plumbing_neighborhood) (hq : ∀ j, q.val j ≠ 0) :
    Function.Injective (marked_plumbing_branches q.val) :=
  marked_plumbing_distinct q hq

example :
    let q : Fin 17 → ℂ := Function.update 1 5 0
    q ∈ marked_plumbing_neighborhood ∧
      marked_plumbing_branches q 4 = marked_plumbing_branches q 5 := by
  let q : Fin 17 → ℂ := Function.update 1 5 0
  change q ∈ marked_plumbing_neighborhood ∧
    marked_plumbing_branches q 4 = marked_plumbing_branches q 5
  have hq5 : q 5 = 0 := Function.update_self 5 0 1
  constructor
  · apply Set.mem_iInter.mpr
    intro j
    change ‖q j‖ < (1001 / 1000 : ℝ)
    by_cases hj : j = 5
    · subst j
      rw [hq5]
      norm_num
    · change ‖Function.update (1 : Fin 17 → ℂ) 5 0 j‖ < (1001 / 1000 : ℝ)
      rw [Function.update_of_ne hj, Pi.one_apply]
      norm_num
  · change
      (MarkedPlumbingAtlasDefs.plumbingPosition q (4 : Fin 20).val
        [1, 0, 2, 3, 4, 6, 5] : OnePoint ℂ) =
      (MarkedPlumbingAtlasDefs.plumbingPosition q (5 : Fin 20).val
        [1, 0, 2, 3, 4, 6, 5] : OnePoint ℂ)
    simp only [MarkedPlumbingAtlasDefs.plumbingPosition, hq5, zero_mul, add_zero]

/-- Evaluation on the whole punctured polydisc with values in ordered configurations.
Source: G34 v1.5, Lemma 8.2 and Appendix A. -/
def marked_plumbing_configuration :
    C({q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0},
      {p : Fin 20 → OnePoint ℂ // Function.Injective p}) where
  toFun q := ⟨marked_plumbing_branches q.val.val, marked_plumbing_distinct q.val q.property⟩
  continuous_toFun := (marked_plumbing_branches.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

example (q : {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}) :
    (marked_plumbing_configuration q).val = marked_plumbing_branches q.val.val := rfl

/-- The labelled braid of a chart loop is its image in the fundamental group
of ordered configurations at the same reference.
Source: G34 v1.5, Lemmas 8.1–8.2; functoriality of the fundamental group. -/
def marked_plumbing_braid (q : {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}) :
    FundamentalGroup _ q →* FundamentalGroup _ (marked_plumbing_configuration q) :=
  FundamentalGroup.map marked_plumbing_configuration q

example (q : {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}) :
    marked_plumbing_braid q = FundamentalGroup.map marked_plumbing_configuration q := rfl

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    (0 : Fin 17 → ℂ) ∈ smoothing_power_neighborhood marked_plumbing_neighborhood e ∧
      ∃ branch : {w : Fin 17 → ℂ //
          w ∈ smoothing_power_neighborhood marked_plumbing_neighborhood e ∧
          w ∈ boundary_positiveSlit 17} → Fin 20 → OnePoint ℂ,
        (∀ t, Function.Injective (branch t)) ∧
        ∀ t, branch t = marked_plumbing_branches (fun j => t.val j ^ e j) := by
  have hzero : (0 : Fin 17 → ℂ) ∈ marked_plumbing_neighborhood := by
    apply Set.mem_iInter.mpr
    intro j
    change ‖(0 : ℂ)‖ < (1001 / 1000 : ℝ)
    norm_num
  exact smoothing_atlas_pullback marked_plumbing_neighborhood hzero e he
    (fun q => marked_plumbing_branches q.val) marked_plumbing_distinct

end HodgeLean.Foundations.Program.G34Native
