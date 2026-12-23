module

public import HodgeLean.Foundations.Program.G34Native.CohomologyContinuationProofs

@[expose] public section

/-! # The cohomology continuation is flatly dual to the period continuation (Leray chain S, unit L2)

`cohomologyContinuation_dualIso`: for the continuation data `D, P, move, hid, hcomp` of
`curvePeriodContinuation`, the fibrewise isomorphism
`cohomologyContinuationDualMark b : H¹((D b).C; ℚ) ≃ₗ[ℚ] Hom_ℤ(Λ_b, ℚ)`,
`α ↦ h1DualMark α ∘ₗ (P b)⁻¹`, intertwines the transport of `cohomologyContinuation` (pullback
along `(move γ)⁻¹`) with the contragredient transport of
`b2b_dualLocalSystem (curvePeriodContinuation D P move hid hcomp)`. With the fibrewise linear
equivalence of `cohomologyContinuationDualMark`, this is a flat isomorphism of local systems.

Scope: implication from the naturality of the dual-homology mark (unit L1,
`h1DualMark_homeomorph`) and the laws `hid`, `hcomp`. Not claimed here: any Prym quotient, any
meridian value, any relation to sheaf cohomology or to `R¹f_*ℚ` as a sheaf (proper base change);
the continuation is taken as given data.
-/

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Library.Topology

namespace HodgeLean.Foundations.Program.G34Native

/-- **The cohomology continuation is flatly dual to the period continuation.** The fibrewise
isomorphism `α ↦ h1DualMark α ∘ₗ (P b)⁻¹` commutes with transport: pulling back along `(move γ)⁻¹`
and then reading on `Λ_c` equals reading on `Λ_b` and then precomposing with the inverse period
transport. Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §9.1–9.2,
Cambridge Stud. Adv. Math. 76; (`R¹f_*ℚ` dual to `R₁f_*ℚ`), citation not checked against the text;
Deligne, *Équations différentielles à points singuliers réguliers*, LNM 163 (1970), I.1 (dual local
system), citation not checked against the text. -/
theorem cohomologyContinuation_dualIso
    {B : Type*} [TopologicalSpace B] {G : Type} [Group G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    {b c : B} (γ : Path.Homotopic.Quotient b c)
    (α : (cohomologyContinuation D P move hid hcomp).fiber b) :
    cohomologyContinuationDualMark D P move hid hcomp c
        ((cohomologyContinuation D P move hid hcomp).transport γ α) =
      (b2b_dualLocalSystem (curvePeriodContinuation D P move hid hcomp)).transport γ
        (cohomologyContinuationDualMark D P move hid hcomp b α) :=
  cohomologyContinuation_dualIso_aux D P move hid hcomp γ α

example {B : Type*} [TopologicalSpace B] {G : Type} [Group G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (b : B) (α : (cohomologyContinuation D P move hid hcomp).fiber b) :
    cohomologyContinuationDualMark D P move hid hcomp b
        ((cohomologyContinuation D P move hid hcomp).transport
          (Path.Homotopic.Quotient.refl b) α) =
      (b2b_dualLocalSystem (curvePeriodContinuation D P move hid hcomp)).transport
        (Path.Homotopic.Quotient.refl b) (cohomologyContinuationDualMark D P move hid hcomp b α) :=
  cohomologyContinuation_dualIso D P move hid hcomp (Path.Homotopic.Quotient.refl b) α

end HodgeLean.Foundations.Program.G34Native

#print axioms HodgeLean.Foundations.Program.G34Native.cohomologyContinuation
#print axioms HodgeLean.Foundations.Program.G34Native.cohomologyContinuationDualMark
#print axioms HodgeLean.Foundations.Program.G34Native.cohomologyContinuation_dualIso
