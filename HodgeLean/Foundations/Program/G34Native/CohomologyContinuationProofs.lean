module

public import HodgeLean.Foundations.Program.G34Native.CohomologyContinuationDefs

@[expose] public section

/-! # Proof target for the flatness of the cohomology continuation's dual mark (unit L2)

The target `cohomologyContinuation_dualIso_aux` and its helper
`CohomologyContinuationProofs.move_inv_apply`: the fibrewise isomorphism
`cohomologyContinuationDualMark` commutes with the transports of `cohomologyContinuation` and of
`b2b_dualLocalSystem (curvePeriodContinuation D P move hid hcomp)`.
-/

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Library.Topology

namespace HodgeLean.Foundations.Program.G34Native

namespace CohomologyContinuationProofs

/-- The integral homology equivalence of the move along the inverse class is the inverse of the
move's equivalence.
Source: `hcomp` at `γ⁻¹, γ`, `Groupoid.inv_comp` in the fundamental groupoid, and `hid`. -/
theorem move_inv_apply
    {B : Type*} [TopologicalSpace B] {G : Type} [Group G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    {b c : B} (γ : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk c) (z : b6m_H1 (D c).C) :
    b6m_H1Equiv (move γ).symm z = b6m_H1Equiv (move (Groupoid.inv γ)) z := by
  refine (LinearEquiv.symm_apply_eq (b6m_H1Equiv (move γ))).mpr ?_
  have h1 : b6m_H1Equiv (move (Path.Homotopic.Quotient.trans (Groupoid.inv γ) γ)) z =
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl c)) z :=
    congrArg (fun p : Path.Homotopic.Quotient c c ↦ b6m_H1Equiv (move p) z) (Groupoid.inv_comp γ)
  exact (((hcomp (Groupoid.inv γ) γ z).symm.trans h1).trans (hid c z)).symm

end CohomologyContinuationProofs

/-- Flatness of the fibrewise dual-homology isomorphism, the target of
`cohomologyContinuation_dualIso`.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §9.1–9.2 (`R¹f_*ℚ` is
dual to `R₁f_*ℚ` as local systems), citation not checked against the text. -/
theorem cohomologyContinuation_dualIso_aux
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
        (cohomologyContinuationDualMark D P move hid hcomp b α) := by
  refine LinearMap.ext fun x ↦ ?_
  refine (LinearMap.congr_fun (h1DualMark_homeomorph (X := TopCat.of (D c).C)
    (Y := TopCat.of (D b).C) (move γ).symm α) ((P c).symm x)).trans ?_
  change h1DualMark (TopCat.of (D b).C) α (b6m_H1Equiv (move γ).symm ((P c).symm x)) =
    h1DualMark (TopCat.of (D b).C) α ((P b).symm (P b (b6m_H1Equiv
      (move (Groupoid.inv (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk c from γ)))
      ((P c).symm x))))
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (h1DualMark (TopCat.of (D b).C) α)
    (CohomologyContinuationProofs.move_inv_apply D move hid hcomp
      (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk c from γ) ((P c).symm x))

end HodgeLean.Foundations.Program.G34Native
