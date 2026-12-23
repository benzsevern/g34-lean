module

public import HodgeLean.Foundations.Program.G32LatticeEmbedding

@[expose] public section

/-! # Finiteness of the printed G32 matrix monoid through its integral lattice -/

noncomputable section

namespace HodgeLean.Foundations.Program

open HodgeLean.Papers

/-- The printed generators lift to integral isometries through a spanning lattice.
Source: G32 v0.16, Appendix A, retained lattice basis `(P, ωP)`. -/
theorem g32MatrixMonoid_finite (w : ℂ) (hw : w^2+w+1=0) :
    (Submonoid.closure {g32R1 w, g32R2 w, g32X w, g32Y w} :
      Set (Matrix (Fin 4) (Fin 4) ℂ)).Finite := by
  apply Matrix.finite_closure_of_intertwines
    ((Int.castRingHom ℂ).mapMatrix.toMonoidHom)
    (Submonoid.closure g32LatticeGenerators) g32LatticeGenerators_finite
    (g32LatticeEmbedding w) (g32LatticeRetraction w)
    (g32LatticeEmbedding_retraction w hw)
  intro B hB
  rcases hB with h | h | h | h
  · subst B
    exact ⟨g32LatticeGenerator1,
      Submonoid.subset_closure (by simp [g32LatticeGenerators]),
      g32LatticeEmbedding_generator1 w hw⟩
  · subst B
    exact ⟨g32LatticeGenerator2,
      Submonoid.subset_closure (by simp [g32LatticeGenerators]),
      g32LatticeEmbedding_generator2 w hw⟩
  · subst B
    exact ⟨g32LatticeGenerator3,
      Submonoid.subset_closure (by simp [g32LatticeGenerators]),
      g32LatticeEmbedding_generator3 w hw⟩
  · subst B
    exact ⟨g32LatticeGenerator4,
      Submonoid.subset_closure (by simp [g32LatticeGenerators]),
      g32LatticeEmbedding_generator4 w hw⟩

end HodgeLean.Foundations.Program
