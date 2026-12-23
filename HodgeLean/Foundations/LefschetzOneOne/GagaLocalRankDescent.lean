module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

@[expose] public section

/-! # Rank-one descent for finite modules over local rings -/
noncomputable section
set_option maxHeartbeats 200000
open scoped TensorProduct
namespace HodgeLean.Foundations.LefschetzOneOne

/-- A finite module over a local ring is rank one if a faithfully flat extension makes it rank one. -/
theorem local_rankOne_of_faithfullyFlat_baseChange
    (R S M : Type*) [CommRing R] [IsLocalRing R]
    [CommRing S] [Nontrivial S] [Algebra R S] [Module.FaithfullyFlat R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (e : (S ⊗[R] M) ≃ₗ[S] S) : Nonempty (M ≃ₗ[R] R) := by
  letI : Module.Flat S (S ⊗[R] M) := Module.Flat.of_linearEquiv e
  letI : Module.Flat R M := Module.Flat.of_flat_tensorProduct R M S
  letI : Module.Free R M := Module.free_of_flat_of_isLocalRing
  have hn : Module.finrank R M = 1 := by
    calc
      Module.finrank R M = Module.finrank S (S ⊗[R] M) :=
        (Module.finrank_baseChange).symm
      _ = Module.finrank S S := e.finrank_eq
      _ = 1 := Module.finrank_self S
  exact ⟨(Module.basisUnique PUnit.{1} hn).equivFun ≪≫ₗ LinearEquiv.funUnique PUnit.{1} R R⟩

#print axioms local_rankOne_of_faithfullyFlat_baseChange
end HodgeLean.Foundations.LefschetzOneOne
