module

public import HodgeLean.Foundations.HodgeGroupAlgebraicGkLie

@[expose] public section

/-! # Words of real-time exponentials -/

namespace HodgeLean.Foundations.Library.Lie

/-- The ordered product of the exponentials `exp (t X i)` over a finite list of
direction and real time pairs, as an invertible complex matrix.
Source: bookkeeping: defined here. Setting: Abdulali, Internat. J. Math. 10 (1999), §§2.5
and 4 (the group that acts on the period domain by conjugation). -/
noncomputable def expWord {ι : Type*} {n : ℕ} (X : ι → Matrix (Fin n) (Fin n) ℂ)
    (w : List (ι × ℝ)) : Matrix.GeneralLinearGroup (Fin n) ℂ :=
  (w.map fun p => g2k_expGL (X p.1) (p.2 : ℂ)).prod

example {ι : Type*} {n : ℕ} (X : ι → Matrix (Fin n) (Fin n) ℂ) (i : ι) (t : ℝ) :
    expWord X [(i, t)] = g2k_expGL (X i) (t : ℂ) := by
  simp only [expWord, List.map_cons, List.map_nil, List.prod_singleton]

end HodgeLean.Foundations.Library.Lie
