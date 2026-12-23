module

public import HodgeLean.Foundations.Program.UniversalFamilyB60cMemberFiltration
public import HodgeLean.Papers.WeilTransfer

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

/-- A balanced polarized Weil variety has equal Hodge intersections in the two eigenspaces.
Source: van Geemen, LNM 1594, §§5.2–5.3. -/
theorem weil_member_hodge_dimensions {n : ℕ} (P : wtr_Variety n)
    (hP : wtr_PolarizedWeil n P) :
    letI := (torusCohomology_cupProductOf P.X).finite
    Module.finrank ℂ (b60c_F P) = 2*n ∧
      Module.finrank ℂ ↥(P.W.Vs ⊓ b60c_F P) = n ∧
      Module.finrank ℂ ↥(P.W.Vsbar ⊓ b60c_F P) = n := by
  let hF := finiteBetti_abelian P.X
  let hB := spec_bettiDeRhamIso_abelian P.X
  let hD := hodgeDecomposition_of_abelian P.X
  let hT := torusCohomology_cupProductOf P.X
  letI := hT.finite
  let S := abelianVarietyCohomologyOf hF hB hD hT
  let A : HodgeBlocks.WeilAction S.weight1 3 := P.W
  have hdim : Module.finrank ℂ (b60c_F P) = 2*n := by
    have he : b60c_F P = complexHolomorphicH1 P.X := by
      change cohomologyHodgePiece P.X 1 (1, 0) = _
      rw [spec_g4_cohomologyHodgePiece_one_eq]
      simp only [latticeHodgePieces, ite_true]
    rw [he, (spec_complexH1_dimension P.X).1, hP.dim_eq]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A.Vs A.Vsbar
  have hc := A.isCompl_Vs_Vsbar (by norm_num : (0 : ℚ) < 3)
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_baseChange, hT.finrank_eq, A.finrank_Vsbar_eq_Vs,
    hP.dim_eq] at hsum
  have hdim2 := Submodule.finrank_sup_add_finrank_inf_eq
    (A.Vs ⊓ S.weight1.H (1, 0)) (A.Vs ⊓ S.weight1.H (0, 1))
  rw [A.inf_H10_H01_Vs, ← A.Vs_eq_sup (h10_sup_h01_eq_top hF hB hD hT),
    finrank_bot, add_zero] at hdim2
  have hw : A.IsWeilType := hP.isWeilType
  rw [isWeilType_iff_finrank_eq] at hw
  dsimp only [S] at hdim2 hw ⊢
  have hn : Module.finrank ℂ ↥(A.Vs ⊓ S.weight1.H (1, 0)) = n := by
    dsimp only [S]
    omega
  have hp := A.finrank_inf_H10_eq_inf_H01
    (h10_sup_h01_eq_top hF hB hD hT) hP.isWeilType
  have hcj := finrank_Vsbar_inf_H01 hF hB hD hT A
  exact ⟨hdim, hn, hp.trans (hcj.trans hn)⟩

#print axioms weil_member_hodge_dimensions
end HodgeLean.Foundations.Program
