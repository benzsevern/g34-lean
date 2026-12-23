module

public import Mathlib.RingTheory.PowerBasis
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Charpoly.Basic

@[expose] public section

/-! # Monic equations recovered from actual power bases
-/

noncomputable section
open Polynomial
namespace HodgeLean.Foundations.Curves.Picard.Families
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000

theorem powerBasis_ker_aeval {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (b : PowerBasis R A) :
    RingHom.ker (Polynomial.aeval b.gen) = Ideal.span ({b.minpolyGen} : Set R[X]) := by
  nontriviality R
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hp
    apply (Polynomial.modByMonic_eq_zero_iff_dvd b.minpolyGen_monic).mp
    by_contra hrem
    have hroot : Polynomial.aeval b.gen (p %ₘ b.minpolyGen) = 0 :=
      (Polynomial.aeval_modByMonic_eq_self_of_root b.aeval_minpolyGen).trans hp
    have hdim := b.dim_le_degree_of_root hrem hroot
    have hlt : (p %ₘ b.minpolyGen).degree < (b.dim : WithBot ℕ) := by
      rw [← b.degree_minpolyGen]
      exact Polynomial.degree_modByMonic_lt p b.minpolyGen_monic
    exact hdim.not_gt hlt
  · rintro ⟨q, rfl⟩
    rw [map_mul, b.aeval_minpolyGen, zero_mul]

theorem powerBasis_unique_monic_equation {R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] (b : PowerBasis R A)
    (p : R[X]) (hp : p.Monic) (hdeg : p.natDegree = b.dim)
    (hroot : Polynomial.aeval b.gen p = 0) : p = b.minpolyGen := by
  nontriviality R
  have hmem : p ∈ RingHom.ker (Polynomial.aeval b.gen) := hroot
  rw [powerBasis_ker_aeval, Ideal.mem_span_singleton] at hmem
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le b.minpolyGen_monic hp hmem
    (by rw [hdeg, b.natDegree_minpolyGen])

theorem powerBasis_charpoly_equation {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Free R A] (b : PowerBasis R A) :
    (Algebra.lmul R A b.gen).charpoly = b.minpolyGen := by
  nontriviality R
  apply powerBasis_unique_monic_equation b _ (LinearMap.charpoly_monic _)
    ((LinearMap.charpoly_natDegree _).trans b.finrank) (Algebra.aeval_self_charpoly_lmul _)

end HodgeLean.Foundations.Curves.Picard.Families
