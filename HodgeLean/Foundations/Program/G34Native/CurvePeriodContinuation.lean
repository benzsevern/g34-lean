module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.CurvePeriodContinuationProofs

/-! Implication from normalized fibre periods and deck-equivariant continuation
to a flat integral period action. -/

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
/-- The integral deck action commutes with continuation in normalized period coordinates.
Source: Hatcher, Algebraic Topology, §2.1, naturality of singular homology;
`curvePeriodMark_deck` and `b6m_homology_linearMap_ext`. -/
public theorem curvePeriodContinuation_flat
    {B : Type*} [TopologicalSpace B] {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (hP : ∀ b (γ : b3_SmoothLoop ℂ (D b).C),
      P b (b6m_loopClass (D b).C γ) = b3_latticePeriod ℂ (D b).C γ)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hdeck : ∀ {b c} (p : Path.Homotopic.Quotient b c) (g : G) (x : (D b).C),
      move p (g • x) = g • move p x) :
    let L := curvePeriodContinuation D P move hid hcomp
    ∀ {b c} (p : Path.Homotopic.Quotient b c) (g : G) (x : L.fiber b),
      L.transport p (curvePeriodLinearAction (D b) g x) =
        curvePeriodLinearAction (D c) g (L.transport p x) :=
  curvePeriodContinuation_flat_aux D P hP move hid hcomp hdeck

set_option maxHeartbeats 400000 in
example
    {B : Type*} [TopologicalSpace B] {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (hP : ∀ b (γ : b3_SmoothLoop ℂ (D b).C),
      P b (b6m_loopClass (D b).C γ) = b3_latticePeriod ℂ (D b).C γ)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hdeck : ∀ {b c} (p : Path.Homotopic.Quotient b c) (g : G) (x : (D b).C),
      move p (g • x) = g • move p x) :
    let L := curvePeriodContinuation D P move hid hcomp
    ∀ {b c} (p : Path.Homotopic.Quotient b c) (g : G) (x : L.fiber b),
      L.transport p (curvePeriodLinearAction (D b) g x) =
        curvePeriodLinearAction (D c) g (L.transport p x) :=
  curvePeriodContinuation_flat D P hP move hid hcomp hdeck

#print axioms curvePeriodContinuation_flat

end HodgeLean.Foundations.Program.G34Native
