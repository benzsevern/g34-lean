module

public import HodgeLean.Foundations.Program.G32LatticeGram

@[expose] public section

/-! # Integral generators of the retained G32 lattice

The ordered coordinates are `(P, ωP)`; multiplication by `a + bω`
has integral blocks `[[a, -b], [b, a-b]]`.
-/

namespace HodgeLean.Foundations.Program

/-- Integral action of printed generator 1.
Source: G32 v0.16, Appendix A, in the retained lattice basis. -/
def g32LatticeGenerator1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, -1, 0, 0, 1;
     -1, 1, 0, 1, 1, 0, 0, -1;
     0, 0, 1, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, -1, 0, 0, 0, 1;
     -1, 0, 0, 1, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0, 0, 0]

set_option maxHeartbeats 400000 in
/-- The integral generator preserves the lattice Gram form. -/
theorem g32LatticeGenerator1_preserves :
    g32LatticeGenerator1.transpose * g32LatticeGram * g32LatticeGenerator1 =
      g32LatticeGram := by
  decide +kernel

/-- Integral action of printed generator 2.
Source: G32 v0.16, Appendix A, in the retained lattice basis. -/
def g32LatticeGenerator2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, -1, -1, -1, 0;
     -1, 0, -1, 0, 2, 2, 2, 0;
     -1, -1, 0, 0, 0, 0, 0, 0;
     1, 1, 1, 1, -1, -1, -1, 0;
     1, 1, 1, 0, 0, -1, -1, 0;
     -2, -2, -2, 0, 1, 2, 1, 0;
     0, 0, 0, 0, -1, -1, 0, 0;
     1, 1, 1, 0, 0, 0, 0, 1]

set_option maxHeartbeats 400000 in
/-- The integral generator preserves the lattice Gram form. -/
theorem g32LatticeGenerator2_preserves :
    g32LatticeGenerator2.transpose * g32LatticeGram * g32LatticeGenerator2 =
      g32LatticeGram := by
  decide +kernel

/-- Integral action of printed generator 3.
Source: G32 v0.16, Appendix A, in the retained lattice basis. -/
def g32LatticeGenerator3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 1, 1, 1, 0;
     0, 0, -1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -1, -1, -1, -1;
     0, 0, 0, 0, -1, 0, 0, 0;
     -1, -1, -1, 0, 1, 1, 1, 1;
     0, 0, 0, 0, 0, 0, -1, 0;
     1, 1, 1, 1, -1, -1, -1, -1]

set_option maxHeartbeats 400000 in
/-- The integral generator preserves the lattice Gram form. -/
theorem g32LatticeGenerator3_preserves :
    g32LatticeGenerator3.transpose * g32LatticeGram * g32LatticeGenerator3 =
      g32LatticeGram := by
  decide +kernel

/-- Integral action of printed generator 4.
Source: G32 v0.16, Appendix A, in the retained lattice basis. -/
def g32LatticeGenerator4 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, -1, -1, 0, 1, 1, 1;
     1, 1, 2, 0, 0, -2, -1, -1;
     -1, 0, -1, 1, 1, 1, 1, 0;
     0, -1, -1, -1, 0, 1, 0, 1;
     0, -1, -1, -1, -1, 0, 0, 0;
     0, 2, 1, 1, 1, -1, 1, -1;
     -1, -1, -1, 0, 0, 1, 0, 1;
     0, -1, 0, -1, 0, 0, -1, 0]

set_option maxHeartbeats 400000 in
/-- The integral generator preserves the lattice Gram form. -/
theorem g32LatticeGenerator4_preserves :
    g32LatticeGenerator4.transpose * g32LatticeGram * g32LatticeGenerator4 =
      g32LatticeGram := by
  decide +kernel

/-- The four integral generator actions. -/
def g32LatticeGenerators : Set (Matrix (Fin 8) (Fin 8) ℤ) :=
  {g32LatticeGenerator1, g32LatticeGenerator2, g32LatticeGenerator3, g32LatticeGenerator4}

/-- The integral generator monoid is finite without a cardinality certificate. -/
theorem g32LatticeGenerators_finite :
    (Submonoid.closure g32LatticeGenerators : Set (Matrix (Fin 8) (Fin 8) ℤ)).Finite := by
  apply Matrix.finite_closure_of_preserves_posDef g32LatticeGram_posDef
  intro M hM
  rcases hM with h | h | h | h
  · subst M; exact g32LatticeGenerator1_preserves
  · subst M; exact g32LatticeGenerator2_preserves
  · subst M; exact g32LatticeGenerator3_preserves
  · subst M; exact g32LatticeGenerator4_preserves

end HodgeLean.Foundations.Program
