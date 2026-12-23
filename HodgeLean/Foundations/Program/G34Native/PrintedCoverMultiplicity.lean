module

public import HodgeLean.Foundations.Program.G34Native.PrintedNielsenCounts
public import HodgeLean.Foundations.Program.G34Native.CoverChevalleyWeil

@[expose] public section

/-! # Geometric multiplicities on the retained printed-component covers -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native
local instance multiplicityIrreducible : printedRepresentation.IsIrreducible :=
  printedRepresentation_irreducible
variable (D : GaloisCurveCover PrintedReflectionGroup 20)
  (hD : g34h_Nielsen (fun i ↦ printedMatrix (D.root i)))
include hD

/-- The reflection constituent occurs eight times in the actual complexified period lattice.
Source: Chevalley–Weil; Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
G34 Proposition 3.1. -/
theorem printedCover_top_multiplicity :
    Module.finrank ℂ (b4_HomG printedRepresentation
      (fun g ↦ b4_cplxAct ℂ (C := D.C) g) ⊤) = 8 := by
  have h := D.top_multiplicity printedRepresentation printedRepresentation_nontrivial
  have he := h.trans (congrArg (fun x : ℝ ↦ x -
    2 * (Module.finrank ℂ (Fin 6 → ℂ) : ℝ)) (printedNielsen_rank_sum D.root hD))
  norm_num at he
  exact_mod_cast he

/-- The reflection constituent occurs four times in the actual holomorphic forms.
Source: Chevalley–Weil; Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
G34 Proposition 3.1. -/
theorem printedCover_holo_multiplicity :
    Module.finrank ℂ (b4_HomG printedRepresentation
      (fun g ↦ b4_formAct ℂ (C := D.C) g) (b3_HolForm ℂ D.C)) = 4 := by
  have h := D.holo_multiplicity printedRepresentation printedRepresentation_nontrivial
  rw [printedNielsen_age_sum D.root hD] at h
  have hd : Module.finrank ℂ (Fin 6 → ℂ) = 6 := by simp
  rw [hd] at h
  norm_num at h
  exact_mod_cast h

/-- The conjugate reflection constituent also occurs four times in the actual holomorphic forms.
Source: Chevalley–Weil; Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
G34 Proposition 3.1. -/
theorem printedCover_bar_holo_multiplicity :
    Module.finrank ℂ (b4_HomG (HurwitzPrymRex_barRep printedRepresentation)
      (fun g ↦ b4_formAct ℂ (C := D.C) g) (b3_HolForm ℂ D.C)) = 4 := by
  have h := D.holo_multiplicity (HurwitzPrymRex_barRep printedRepresentation)
    (HurwitzPrymRex_barRep_nontrivial printedRepresentation printedRepresentation_nontrivial)
  rw [printedNielsen_bar_age_sum D.root hD] at h
  have hd : Module.finrank ℂ (HurwitzPrymRex_Bar (Fin 6 → ℂ)) = 6 := by
    rw [HurwitzPrymRex_Bar.finrank_eq]
    simp
  rw [hd] at h
  norm_num at h
  exact_mod_cast h

/-- Both holomorphic multiplicities transport to the filtration on the same cover's periods.
Source: Birkenhake–Lange, Complex Abelian Varieties, §11.4; `b4_hodge_eq_holo`. -/
theorem printedCover_period_multiplicities :
    Module.finrank ℂ (b4_HomG printedRepresentation
      (fun g ↦ b4_cplxAct ℂ (C := D.C) g) (b3_periodF ℂ D.C)) = 4 ∧
    Module.finrank ℂ (b4_HomG (HurwitzPrymRex_barRep printedRepresentation)
      (fun g ↦ b4_cplxAct ℂ (C := D.C) g) (b3_periodF ℂ D.C)) = 4 := by
  exact ⟨(b4_hodge_eq_holo (by simp) D.holomorphic_action printedRepresentation).trans
      (printedCover_holo_multiplicity D hD),
    (b4_hodge_eq_holo (by simp) D.holomorphic_action
      (HurwitzPrymRex_barRep printedRepresentation)).trans
      (printedCover_bar_holo_multiplicity D hD)⟩

#print axioms printedCover_top_multiplicity
#print axioms printedCover_holo_multiplicity
#print axioms printedCover_bar_holo_multiplicity
#print axioms printedCover_period_multiplicities
end HodgeLean.Foundations.Program.G34Native
