module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.PowerBasisEquations
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

@[expose] public section

/-! # Power bases for finite free monogenic coefficient algebras
-/

noncomputable section
open Polynomial
namespace HodgeLean.Foundations.Curves.Picard.Families
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000

theorem monogenic_free_powerBasis {R A : Type*} [CommRing R] [Nontrivial R]
    [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Free R A]
    (a : A) (ha : Algebra.adjoin R ({a} : Set A) = ⊤) :
    ∃ b : PowerBasis R A, b.gen = a ∧ b.dim = Module.finrank R A := by
  let p := (Algebra.lmul R A a).charpoly
  have hp : p.Monic := LinearMap.charpoly_monic _
  have hroot : Polynomial.aeval a p = 0 := Algebra.aeval_self_charpoly_lmul a
  let φ : AdjoinRoot p →ₐ[R] A :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId R A) a hroot
  have hs : Function.Surjective (Polynomial.aeval a : R[X] →ₐ[R] A) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    intro x
    have hx : x ∈ (Polynomial.aeval a : R[X] →ₐ[R] A).range := by rw [ha]; trivial
    exact hx
  have hφs : Function.Surjective φ := by
    intro x
    obtain ⟨q, hq⟩ := hs x
    refine ⟨AdjoinRoot.mk p q, ?_⟩
    exact hq
  haveI : Module.Free R (AdjoinRoot p) := hp.free_adjoinRoot
  haveI : Module.Finite R (AdjoinRoot p) := hp.finite_adjoinRoot
  have hdim : Module.finrank R (AdjoinRoot p) = Module.finrank R A := by
    rw [(AdjoinRoot.powerBasis' hp).finrank]
    exact LinearMap.charpoly_natDegree _
  have hφ : Function.Bijective φ :=
    OrzechProperty.bijective_of_surjective_of_finrank_le φ.toLinearMap hφs hdim.le
  let e := AlgEquiv.ofBijective φ hφ
  let b := (AdjoinRoot.powerBasis' hp).map e
  refine ⟨b, ?_, ?_⟩
  · change e (AdjoinRoot.root p) = a
    exact AdjoinRoot.liftAlgHom_root p (Algebra.ofId R A) a hroot
  · change p.natDegree = Module.finrank R A
    exact LinearMap.charpoly_natDegree _

end HodgeLean.Foundations.Curves.Picard.Families
