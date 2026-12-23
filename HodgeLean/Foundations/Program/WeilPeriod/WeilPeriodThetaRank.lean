module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodThetaRankProofs

/-! # The theta section dimension on the diagonal Weil period lattices

On the lattice `weil_period_Lattice ι = ℤ[ω]^ι` with the diagonal trace pairing `weil_period_E d`,
for every weight-one filtration `F` for which `weil_period_E d` is a Riemann form, the space
`b5_sections … k` of theta functions for the `k`-th power of the B5 automorphy factor has dimension
`k ^ |ι| · ∏ |d i|` for every `k > 0` (`≤` and `≥`, and the equality from them): the Pfaffian of the
Riemann form `k · E_d`, whose elementary divisors are `k |d i|`, each counted once per block. This
is the analytic count only: no algebraic line bundle and no comparison with an algebraic `H⁰` is
claimed. `k = 0` is excluded (the constants give dimension `1`). The G34 consumers are the frame
rank of the cubic charts (`k = 3`, unimodular `d = weil_period_diag 3 1`, dimension `3⁸`) and the
first-power count `g34ThetaSectionRank_target` (`k = 1`). -/

@[expose] public noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Program

open WeilPeriodThetaRankProofs

/-- Upper bound: the `k`-th power theta sections of a diagonal Weil Riemann form
`weil_period_E d` have dimension at most `k ^ |ι| · ∏ |d i|` for `k > 0`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.2, Thm. 3.2.7
(`h⁰(L) = d₁⋯d_g` for a line bundle `L(H, χ)` with `H` positive definite of type `(d₁, …, d_g)`),
applied to `L^k` of type `(k d₁, …, k d_g)`, citation not checked against the text. -/
theorem weil_period_thetaSections_finrank_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℤ) (F : Submodule ℂ (ℂ ⊗[ℤ] weil_period_Lattice ι))
    (hF : b2_IsWeightOne (weil_period_Lattice ι) F)
    (hQ : b2_IsRiemannForm (weil_period_Lattice ι) F (weil_period_E d)) (k : ℕ) (hk : 0 < k) :
    Module.finrank ℂ (b5_sections (weil_period_Lattice ι) F hF (weil_period_E d) k) ≤
      k ^ Fintype.card ι * ∏ i, (d i).natAbs :=
  weil_period_thetaSections_finrank_le_aux d F hF hQ k hk

/-- Lower bound: the `k`-th power theta sections of a diagonal Weil Riemann form
`weil_period_E d` have dimension at least `k ^ |ι| · ∏ |d i|` for `k > 0`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.2, Thm. 3.2.7
(`h⁰(L) = d₁⋯d_g` for a line bundle `L(H, χ)` with `H` positive definite of type `(d₁, …, d_g)`),
applied to `L^k` of type `(k d₁, …, k d_g)`, citation not checked against the text. -/
theorem weil_period_thetaSections_finrank_ge {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℤ) (F : Submodule ℂ (ℂ ⊗[ℤ] weil_period_Lattice ι))
    (hF : b2_IsWeightOne (weil_period_Lattice ι) F)
    (hQ : b2_IsRiemannForm (weil_period_Lattice ι) F (weil_period_E d)) (k : ℕ) (hk : 0 < k) :
    k ^ Fintype.card ι * ∏ i, (d i).natAbs ≤
      Module.finrank ℂ (b5_sections (weil_period_Lattice ι) F hF (weil_period_E d) k) :=
  weil_period_thetaSections_finrank_ge_aux d F hF hQ k hk

/-- The `k`-th power theta sections of a diagonal Weil Riemann form `weil_period_E d` have
dimension `k ^ |ι| · ∏ |d i|` for `k > 0`, from the two bounds.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.2, Thm. 3.2.7
(`h⁰(L) = d₁⋯d_g` for a line bundle `L(H, χ)` with `H` positive definite of type `(d₁, …, d_g)`),
applied to `L^k` of type `(k d₁, …, k d_g)`, citation not checked against the text. -/
theorem weil_period_thetaSections_finrank {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℤ) (F : Submodule ℂ (ℂ ⊗[ℤ] weil_period_Lattice ι))
    (hF : b2_IsWeightOne (weil_period_Lattice ι) F)
    (hQ : b2_IsRiemannForm (weil_period_Lattice ι) F (weil_period_E d)) (k : ℕ) (hk : 0 < k) :
    Module.finrank ℂ (b5_sections (weil_period_Lattice ι) F hF (weil_period_E d) k) =
      k ^ Fintype.card ι * ∏ i, (d i).natAbs :=
  le_antisymm (weil_period_thetaSections_finrank_le d F hF hQ k hk)
    (weil_period_thetaSections_finrank_ge d F hF hQ k hk)

example {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℤ) (F : Submodule ℂ (ℂ ⊗[ℤ] weil_period_Lattice ι))
    (hF : b2_IsWeightOne (weil_period_Lattice ι) F)
    (hQ : b2_IsRiemannForm (weil_period_Lattice ι) F (weil_period_E d)) :
    Module.finrank ℂ (b5_sections (weil_period_Lattice ι) F hF (weil_period_E d) 1) =
      ∏ i, (d i).natAbs := by
  rw [weil_period_thetaSections_finrank d F hF hQ 1 one_pos, one_pow, one_mul]

#print axioms weil_period_thetaSections_finrank_le
#print axioms weil_period_thetaSections_finrank_ge
#print axioms weil_period_thetaSections_finrank

end HodgeLean.Foundations.Program
