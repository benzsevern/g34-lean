module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46CanonicalLift

/-!
# The fixedness premise of Proposition 4.6 at the canonical lift

At the canonical exterior lift `Prop46.canonicalLift`, the fixedness premise `hfixed` of
`g34_actual_Cor47_of_canonical_lift` is equivalent to a statement on the cohomology of the power
`J(s)^R`: the pulled-back coupled class lies in Milne's invariant subspace
`g32p_invariants (J(s)).X (milne s).pol R (2 * (4 + k s))`. The equivalence uses only that the cup
map `g32p_powerClass` is bijective (`m2_powerClass_bijective`). The invariance itself (the paper's
Step 1) stays a named premise `Prop46.PulledCoupledInvariant`; it is not derived here.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Symplectic HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

attribute [local irreducible] markedComplementQuotient

local notation "P₀" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "B" => Prop46.complementProduct
local notation "d" => Prop46.complementDimension
local notation "k" => Prop46.tailHalfDegree
local notation "z" => Prop46.framedTail
local notation "J(" s ")" => MarkedOccurrenceData.jac s
local notation "R" => (markedOrderedComplementCount + 1)

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The paper's Step 1 in cohomological form: on every printed fibre, the pullback along the Milne
projection of the coupled class of every wedge class lies in Milne's invariant subspace of
`H^{2(4+k)}(J(s)^R; ℂ)` for the polarization of the Milne package. Source: G34 v1.5, §4.2,
Proposition 4.6, Step 1 (checked against source); Milne, *Lefschetz classes on abelian varieties*,
Duke Math. J. 96 (1999), §1 (citation not checked against the text). -/
@[expose] public def PulledCoupledInvariant (frame : SignedFrame) (milne : ∀ s, MilneData s) :
    Prop :=
  ∀ s (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)),
    x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8 →
    (homPullback (milne s).proj (2 * (4 + k s))).baseChange ℂ
        (coupled frame s (Nat.mul_add 2 4 (k s)).symm x) ∈
      g32p_invariants (J(s)).X (milne s).pol R (2 * (4 + k s))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
/-- At one input, fixedness of the canonical lift under the diagonal Lefschetz action is
equivalent to Milne invariance of the pulled-back coupled class.
Source: G34 v1.5, §4.2, Proposition 4.6, Steps 1–2 (checked against source). -/
public theorem canonicalLift_fixed_iff_invariant (frame : SignedFrame)
    (milne : ∀ s, MilneData s) (s : PrintedCoverIndex)
    (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)) :
    (∀ u ∈ g32p_lefschetz (J(s)).X (milne s).pol,
      exteriorPower.map (2 * (4 + k s)) (g32p_diag (J(s)).X u R) (canonicalLift frame milne s x) =
        canonicalLift frame milne s x) ↔
    (homPullback (milne s).proj (2 * (4 + k s))).baseChange ℂ
        (coupled frame s (Nat.mul_add 2 4 (k s)).symm x) ∈
      g32p_invariants (J(s)).X (milne s).pol R (2 * (4 + k s)) := by
  constructor
  · intro h
    refine Submodule.mem_map.2 ⟨canonicalLift frame milne s x, ?_,
      powerClass_canonicalLift frame milne s (Nat.mul_add 2 4 (k s)).symm x⟩
    refine (Submodule.mem_iInf _).2 fun u => (Submodule.mem_iInf _).2 fun hu => ?_
    exact h u hu
  · rintro ⟨w, hw, hwy⟩ u hu
    have hwl : w = canonicalLift frame milne s x := by
      apply (powerClassEquiv s).injective
      exact hwy.trans (powerClass_canonicalLift frame milne s (Nat.mul_add 2 4 (k s)).symm x).symm
    rw [← hwl]
    exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw u) hu

set_option maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
/-- The fixedness premise `hfixed` at the canonical lift, from Milne invariance of the
pulled-back coupled classes.
Source: G34 v1.5, §4.2, Proposition 4.6, Steps 1–2 (checked against source). -/
public theorem canonicalLift_fixed_of_invariant (frame : SignedFrame)
    (milne : ∀ s, MilneData s) (hinv : PulledCoupledInvariant frame milne) :
    ∀ s (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)),
      x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8 →
      ∀ u ∈ g32p_lefschetz (J(s)).X (milne s).pol,
        exteriorPower.map (2 * (4 + k s)) (g32p_diag (J(s)).X u R)
            (canonicalLift frame milne s x) =
          canonicalLift frame milne s x :=
  fun s x hx => (canonicalLift_fixed_iff_invariant frame milne s x).2 (hinv s x hx)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
/-- Conversely, `hfixed` at the canonical lift gives Milne invariance of the pulled-back coupled
classes, so `PulledCoupledInvariant` is exactly as strong as `hfixed` at this lift.
Source: G34 v1.5, §4.2, Proposition 4.6, Steps 1–2 (checked against source). -/
public theorem invariant_of_canonicalLift_fixed (frame : SignedFrame)
    (milne : ∀ s, MilneData s)
    (hfixed : ∀ s (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)),
      x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8 →
      ∀ u ∈ g32p_lefschetz (J(s)).X (milne s).pol,
        exteriorPower.map (2 * (4 + k s)) (g32p_diag (J(s)).X u R)
            (canonicalLift frame milne s x) =
          canonicalLift frame milne s x) :
    PulledCoupledInvariant frame milne :=
  fun s x hx => (canonicalLift_fixed_iff_invariant frame milne s x).1 (hfixed s x hx)

end Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
/-- Implication from the paper's signed frame, rational dual, nonzero pairing and Milne
invariance of the pulled-back coupled classes to the Corollary 4.7 supply.

Source: G34 v1.5, §4.2, Corollary 4.7 and Proposition 4.6, Steps 1–3 (checked against source). -/
public theorem g34_actual_Cor47_of_invariant_pullback
    (frame : Prop46.SignedFrame)
    (y : Prop46.SchoenDual frame)
    (milne : ∀ s, Prop46.MilneData s)
    (hpair : ∀ s (hv : 2 * k s + 2 * (d s - k s) = 2 * d s),
      (cupProductOf (B s).X).cupC hv (z s (frame.vectors s)) (y.value s) ≠ 0)
    (hinv : Prop46.PulledCoupledInvariant frame milne) :
    g34s_Prop46 P₀ :=
  g34_actual_Cor47_of_canonical_lift frame y milne hpair
    (Prop46.canonicalLift_fixed_of_invariant frame milne hinv)

#print axioms Prop46.PulledCoupledInvariant
#print axioms Prop46.canonicalLift_fixed_iff_invariant
#print axioms Prop46.canonicalLift_fixed_of_invariant
#print axioms Prop46.invariant_of_canonicalLift_fixed
#print axioms g34_actual_Cor47_of_invariant_pullback

end HodgeLean.Foundations.Program.G34Native
