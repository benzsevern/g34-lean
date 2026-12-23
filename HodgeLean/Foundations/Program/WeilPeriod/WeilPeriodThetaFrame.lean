module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodLattice

/-! # The standard symplectic frame of the diagonal Weil trace pairing

The integral basis `(i, 0), (i, 1)` of `weil_period_Lattice ι` is a symplectic frame of type `d`
for `weil_period_E d`: `E(l, e_{(j,0)}) = -d j · l_{(j,1)}` and `E(l, e_{(j,1)}) = d j · l_{(j,0)}`.
With `b5_sections_finrank_ge_of_frame` and `b5_sections_finrank_le_of_frame` this gives the two
bounds on the theta section dimension on the diagonal Weil period lattices. -/

@[expose] public noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Program

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The diagonal Weil trace pairing against the first vector of a block. Source: van Geemen, LNM
1594 (1994), §5.10 (the trace polarization in the basis `1, ω`), citation not checked against the
text; `weil_period_E`. -/
theorem weil_period_E_frame_zero (d : ι → ℤ) (l : weil_period_Lattice ι) (j : ι) :
    weil_period_E d l (Pi.basisFun ℤ (ι × Fin 2) (j, 0)) =
      -(d j * (Pi.basisFun ℤ (ι × Fin 2)).repr l (j, 1)) := by
  rw [Pi.basisFun_repr, Pi.basisFun_apply]
  change (∑ i, d i * (l (i, 0) * Pi.single (M := fun _ ↦ ℤ) (j, 0) 1 (i, 1) -
    l (i, 1) * Pi.single (M := fun _ ↦ ℤ) (j, 0) 1 (i, 0))) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The diagonal Weil trace pairing against the second vector of a block. Source: van Geemen, LNM
1594 (1994), §5.10 (the trace polarization in the basis `1, ω`), citation not checked against the
text; `weil_period_E`. -/
theorem weil_period_E_frame_one (d : ι → ℤ) (l : weil_period_Lattice ι) (j : ι) :
    weil_period_E d l (Pi.basisFun ℤ (ι × Fin 2) (j, 1)) =
      d j * (Pi.basisFun ℤ (ι × Fin 2)).repr l (j, 0) := by
  rw [Pi.basisFun_repr, Pi.basisFun_apply]
  change (∑ i, d i * (l (i, 0) * Pi.single (M := fun _ ↦ ℤ) (j, 1) 1 (i, 1) -
    l (i, 1) * Pi.single (M := fun _ ↦ ℤ) (j, 1) 1 (i, 0))) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

#print axioms weil_period_E_frame_zero
#print axioms weil_period_E_frame_one

end HodgeLean.Foundations.Program
