module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedHodgeComparison
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodFibres

@[expose] public section

/-! Balanced signature on the geometric cohomology of the retained period fibres. -/
noncomputable section
set_option maxRecDepth 8000
open TopologicalSpace HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- The integral marking transports the two graph blocks to the geometric Weil eigenspaces.
Source: van Geemen, LNM 1594, §§5.7–5.11; Birkenhake–Lange, §§9.4–9.6. -/
theorem weil_period_signature (m : ℕ) (q : ℚ) (hq : 0 < q) (τ : wtr_Domain (m + 1)) :
    letI := (torusCohomology_cupProductOf (weil_period_fibre m q hq τ).X).finite
    let S := abelianVarietyCohomologyOf (finiteBetti_abelian (weil_period_fibre m q hq τ).X)
      (spec_bettiDeRhamIso_abelian (weil_period_fibre m q hq τ).X)
      (hodgeDecomposition_of_abelian (weil_period_fibre m q hq τ).X)
      (torusCohomology_cupProductOf (weil_period_fibre m q hq τ).X)
    Module.finrank ℂ ↥((weil_period_fibre m q hq τ).W.Vs ⊓ S.weight1.H (1, 0)) = m + 1 ∧
      Module.finrank ℂ ↥((weil_period_fibre m q hq τ).W.Vsbar ⊓ S.weight1.H (1, 0)) = m + 1 ∧
      (weil_period_fibre m q hq τ).W.IsWeilType := by
  let S := abelianVarietyCohomologyOf (finiteBetti_abelian (weil_period_fibre m q hq τ).X)
    (spec_bettiDeRhamIso_abelian (weil_period_fibre m q hq τ).X)
    (hodgeDecomposition_of_abelian (weil_period_fibre m q hq τ).X)
    (torusCohomology_cupProductOf (weil_period_fibre m q hq τ).X)
  let A : HodgeBlocks.WeilAction S.weight1 3 := (weil_period_fibre m q hq τ).W
  change Module.finrank ℂ ↥(A.Vs ⊓ S.weight1.H (1, 0)) = m + 1 ∧
    Module.finrank ℂ ↥(A.Vsbar ⊓ S.weight1.H (1, 0)) = m + 1 ∧ A.IsWeilType
  let e := weil_marked_homologyCohomologyEquiv (weil_period_Lattice (Fin (m+1) ⊕ Fin (m+1)))
      (weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) τ))
      (weil_period_weight_one (weil_period_diag m q) (weil_period_normalization m q)
        (weil_period_normalization_ne m q hq) (weil_period_normalization_sign m q hq) τ)
      (weil_period_E (weil_period_diag m q))
      (weil_period_riemann (weil_period_diag m q) (weil_period_normalization m q)
        (weil_period_normalization_sign m q hq) τ)
      weil_period_omega.toAddMonoidHom
      (fun x => LinearMap.congr_fun weil_period_omega_square x)
      (fun x hx => weil_period_omega_preserves _ _ ⟨x, hx, rfl⟩)
  let F := weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) τ)
  let rp : ℂ := Complex.I * (Real.sqrt 3 : ℂ)
  have hF := weil_marked_homologyCohomology_F (weil_period_Lattice (Fin (m+1) ⊕ Fin (m+1)))
      (weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) τ))
      (weil_period_weight_one (weil_period_diag m q) (weil_period_normalization m q)
        (weil_period_normalization_ne m q hq) (weil_period_normalization_sign m q hq) τ)
      (weil_period_E (weil_period_diag m q))
      (weil_period_riemann (weil_period_diag m q) (weil_period_normalization m q)
        (weil_period_normalization_sign m q hq) τ)
      weil_period_omega.toAddMonoidHom
      (fun x => LinearMap.congr_fun weil_period_omega_square x)
      (fun x hx => weil_period_omega_preserves _ _ ⟨x, hx, rfl⟩)
  have hp := weil_marked_map_eigenspace (weil_period_Lattice (Fin (m+1) ⊕ Fin (m+1)))
      (weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) τ))
      (weil_period_weight_one (weil_period_diag m q) (weil_period_normalization m q)
        (weil_period_normalization_ne m q hq) (weil_period_normalization_sign m q hq) τ)
      (weil_period_E (weil_period_diag m q))
      (weil_period_riemann (weil_period_diag m q) (weil_period_normalization m q)
        (weil_period_normalization_sign m q hq) τ)
      weil_period_omega.toAddMonoidHom
      (fun x => LinearMap.congr_fun weil_period_omega_square x)
      (fun x hx => weil_period_omega_preserves _ _ ⟨x, hx, rfl⟩) (weil_period_E_omega _) rp
  have hn := weil_marked_map_eigenspace (weil_period_Lattice (Fin (m+1) ⊕ Fin (m+1)))
      (weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) τ))
      (weil_period_weight_one (weil_period_diag m q) (weil_period_normalization m q)
        (weil_period_normalization_ne m q hq) (weil_period_normalization_sign m q hq) τ)
      (weil_period_E (weil_period_diag m q))
      (weil_period_riemann (weil_period_diag m q) (weil_period_normalization m q)
        (weil_period_normalization_sign m q hq) τ)
      weil_period_omega.toAddMonoidHom
      (fun x => LinearMap.congr_fun weil_period_omega_square x)
      (fun x hx => weil_period_omega_preserves _ _ ⟨x, hx, rfl⟩) (weil_period_E_omega _) (-rp)
  have hmapP : (F ⊓ Module.End.eigenspace (b2_cplxMap weil_period_omega.toAddMonoidHom) (-rp)).map e.toLinearMap =
      A.Vs ⊓ S.weight1.H (1, 0) := by
    rw [Submodule.map_inf _ e.injective, hF, hp, inf_comm]
    rfl
  have hmapN : (F ⊓ Module.End.eigenspace (b2_cplxMap weil_period_omega.toAddMonoidHom) rp).map e.toLinearMap =
      A.Vsbar ⊓ S.weight1.H (1, 0) := by
    have hneg : -(-rp) = rp := neg_neg rp
    rw [Submodule.map_inf _ e.injective, hF, ← hneg, hn, inf_comm]
    rfl
  have hdimP : Module.finrank ℂ ↥(A.Vs ⊓ S.weight1.H (1, 0)) = m + 1 := by
    calc
      _ = Module.finrank ℂ ↥((F ⊓ Module.End.eigenspace (b2_cplxMap weil_period_omega.toAddMonoidHom) (-rp)).map
          e.toLinearMap) := congrArg (fun P : Submodule ℂ _ => Module.finrank ℂ P) hmapP.symm
      _ = Module.finrank ℂ ↥(F ⊓ Module.End.eigenspace (b2_cplxMap weil_period_omega.toAddMonoidHom) (-rp)) :=
        (e.submoduleMap _).finrank_eq.symm
      _ = m + 1 := by
        rw [show -(Complex.I * (Real.sqrt 3 : ℂ)) =
          -Complex.I * (Real.sqrt 3 : ℂ) by ring]
        exact (weil_period_weil_dimensions (weil_period_normalization m q) (weil_period_normalization_ne m q hq) (wtr_toMat (m+1) τ)).2
  have hdimN : Module.finrank ℂ ↥(A.Vsbar ⊓ S.weight1.H (1, 0)) = m + 1 := by
    calc
      _ = Module.finrank ℂ ↥((F ⊓ Module.End.eigenspace (b2_cplxMap weil_period_omega.toAddMonoidHom) rp).map
          e.toLinearMap) := congrArg (fun P : Submodule ℂ _ => Module.finrank ℂ P) hmapN.symm
      _ = Module.finrank ℂ ↥(F ⊓ Module.End.eigenspace (b2_cplxMap weil_period_omega.toAddMonoidHom) rp) :=
        (e.submoduleMap _).finrank_eq.symm
      _ = m + 1 := by exact (weil_period_weil_dimensions (weil_period_normalization m q) (weil_period_normalization_ne m q hq) (wtr_toMat (m+1) τ)).1
  refine ⟨hdimP, hdimN, ?_⟩
  unfold HodgeBlocks.WeilAction.IsWeilType
  rw [hdimP]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A.Vs A.Vsbar
  have hc := HodgeBlocks.WeilAction.isCompl_Vs_Vsbar A (by norm_num : (0 : ℚ) < 3)
  have hdim : dim (weil_period_fibre m q hq τ).X.left = 2 * (m + 1) := by
    change dim (weil_period_fibre m q hq τ).X.left = 2 * (m + 1)
    exact weil_period_fibre_dimension m q hq τ
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot,
    add_zero, Module.finrank_baseChange,
    (torusCohomology_cupProductOf (weil_period_fibre m q hq τ).X).finrank_eq,
    A.finrank_Vsbar_eq_Vs, hdim] at hsum
  omega


#print axioms weil_period_signature
end HodgeLean.Foundations.Program
