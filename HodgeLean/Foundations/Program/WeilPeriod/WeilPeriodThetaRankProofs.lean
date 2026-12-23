module

public import HodgeLean.Foundations.Program.TorusAlgebraizationDefs
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodLattice
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodThetaFrame
public import HodgeLean.Foundations.Program.ThetaFrameRankLower
public import HodgeLean.Foundations.Program.ThetaFrameRankUpper

/-! # Proofs for the theta section dimension on the diagonal Weil period lattices -/

@[expose] public noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Program.WeilPeriodThetaRankProofs

/-- Proofs for the upper bound on the dimension of the `k`-th power theta sections of a
diagonal Weil Riemann form. -/
theorem weil_period_thetaSections_finrank_le_aux {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℤ) (F : Submodule ℂ (ℂ ⊗[ℤ] weil_period_Lattice ι))
    (hF : b2_IsWeightOne (weil_period_Lattice ι) F)
    (hQ : b2_IsRiemannForm (weil_period_Lattice ι) F (weil_period_E d)) (k : ℕ) (hk : 0 < k) :
    Module.finrank ℂ (b5_sections (weil_period_Lattice ι) F hF (weil_period_E d) k) ≤
      k ^ Fintype.card ι * ∏ i, (d i).natAbs :=
  b5_sections_finrank_le_of_frame (weil_period_Lattice ι) F hF (weil_period_E d) hQ
    (Pi.basisFun ℤ (ι × Fin 2)) d (weil_period_E_frame_zero d) (weil_period_E_frame_one d) k hk

/-- Proofs for the lower bound on the dimension of the `k`-th power theta sections of a
diagonal Weil Riemann form. -/
theorem weil_period_thetaSections_finrank_ge_aux {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℤ) (F : Submodule ℂ (ℂ ⊗[ℤ] weil_period_Lattice ι))
    (hF : b2_IsWeightOne (weil_period_Lattice ι) F)
    (hQ : b2_IsRiemannForm (weil_period_Lattice ι) F (weil_period_E d)) (k : ℕ) (hk : 0 < k) :
    k ^ Fintype.card ι * ∏ i, (d i).natAbs ≤
      Module.finrank ℂ (b5_sections (weil_period_Lattice ι) F hF (weil_period_E d) k) :=
  b5_sections_finrank_ge_of_frame (weil_period_Lattice ι) F hF (weil_period_E d) hQ
    (Pi.basisFun ℤ (ι × Fin 2)) d (weil_period_E_frame_zero d) (weil_period_E_frame_one d) k hk

end HodgeLean.Foundations.Program.WeilPeriodThetaRankProofs
