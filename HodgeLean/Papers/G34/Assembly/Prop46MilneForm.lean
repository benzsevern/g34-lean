module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46Milne
public import HodgeLean.Papers.G32.G32RepStagesProofs
public import HodgeLean.Foundations.Library.Curves.JacobianDeckAssignment
public import HodgeLean.Foundations.Program.MilneCentralizerDefs

/-! # The Riemann form of the Milne polarization and Milne's group (HF-4.6)

The port of G32's stage A/B (`g32rep_rep`, `g32rep_form`, `g32rep_U_le`, `g32rep_form_spec_aux`) to
the actual marked Jacobian `J(s)`.

* `Prop46.markedJacobianRep s` is the complexified deck pullback `g ↦ (deck g)^*` on
  `ℂ ⊗ H¹(J(s); ℚ)`, as a `Representation`; it is the `ρ_J s`.
* `Prop46.milneForm s` is the base change to `ℂ` of the Riemann form `E_ω` of the Milne
  polarization `(markedMilneData s).pol`; it is the `ω s`.
* `Prop46.milneForm_spec s`: `ω s` is nondegenerate and alternating, and every `u` in Milne's
  group `g32p_lefschetz J(s) pol` centralizes `ρ_J s` and preserves `ω s`.

`Prop46.milneForm s` is `m0_form` of the Milne polarization by `rfl`, so the `m0_*` library
applies to it. Implication from `g32rep_form_preserved` and `f1575_contract_complex_dualForm`.
Scope: deck invariance of `ω s` (HF-4.6a) is not stated here; it is a separate input
(`Prop46.milneForm_deck_invariant`, module `Prop46ThetaDeck`), and a hypothesis of the contract
check in `Prop46MilneFormChecks`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Symplectic HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The complexified deck action on the first cohomology of the actual marked Jacobian,
`g ↦ (deck g)^*`, as a representation of the printed reflection group. Pullback is contravariant and
the deck assignment pulls back to the inverse deck representation `curveJacobianRepresentation`, so
`g ↦ (deck g)^*` is multiplicative. Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6,
Steps 1–2 (`G` acting on `H¹(J(C), ℂ)`) (citation not checked against the text); Serre, *Linear
representations of finite groups* (1977), §1.1 (citation not checked against the text);
`curveJacobian_algebraicDeck_pullback`, template `g32rep_rep`. -/
@[expose] public def markedJacobianRep (s : PrintedCoverIndex) :
    Representation ℂ PrintedReflectionGroup (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1) where
  toFun g := (homPullback (curveJacobianAlgebraicDeck (markedPrintedGeometricPrymFamily.cover s).C
    (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g).hom 1).baseChange ℂ
  map_one' := by
    rw [curveJacobian_algebraicDeck_pullback, map_one, Module.End.one_eq_id,
      LinearMap.baseChange_id, Module.End.one_eq_id]
  map_mul' g h := by
    rw [curveJacobian_algebraicDeck_pullback, curveJacobian_algebraicDeck_pullback,
      curveJacobian_algebraicDeck_pullback, map_mul, Module.End.mul_eq_comp,
      LinearMap.baseChange_comp, Module.End.mul_eq_comp]

/-- The representation is the complexified deck pullback, the map in `paperU`. -/
example (s : PrintedCoverIndex) (g : PrintedReflectionGroup) :
    markedJacobianRep s g =
      (homPullback (curveJacobianAlgebraicDeck (markedPrintedGeometricPrymFamily.cover s).C
        (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g).hom 1).baseChange ℂ :=
  rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The Riemann form of the Milne polarization on `ℂ ⊗ H¹(J(s); ℚ)`: the base change to `ℂ` of the
form `E_ω` dual to the nondegenerate 2-vector of `(markedMilneData s).pol`. Source:
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Ch. 4 (the Riemann form of a
polarization) (citation not checked against the text); G34 v1.5 (weil-qsqrt3-v1.5), §4.2,
Proposition 4.6, Step 1 (`U` in the symplectic group) (citation not checked against the text);
`polarizationForm`, template `g32rep_form`. -/
@[expose] public def milneForm (s : PrintedCoverIndex) :
    LinearMap.BilinForm ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1) :=
  (polarizationForm (torusCohomology_cupProductOf (MarkedOccurrenceData.jac s).X)
    (markedMilneData s).nondegenerate).baseChange ℂ

/-- `ω s` is main's complex polarization form `m0_form` at the Milne polarization. -/
example (s : PrintedCoverIndex) :
    milneForm s = m0_form (MarkedOccurrenceData.jac s).X (markedMilneData s).pol
      (markedMilneData s).nondegenerate :=
  rfl

/-- On rational vectors `ω s` is the rational Riemann form `E_ω`. -/
example (s : PrintedCoverIndex) (x y : HQ (MarkedOccurrenceData.jac s).X 1) :
    milneForm s ((1 : ℂ) ⊗ₜ x) ((1 : ℂ) ⊗ₜ y) =
      ((polarizationForm (torusCohomology_cupProductOf (MarkedOccurrenceData.jac s).X)
        (markedMilneData s).nondegenerate x y : ℚ) : ℂ) := by
  simp [milneForm, LinearMap.BilinForm.baseChange_tmul]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **HF-4.6.** The Riemann form `ω s` of the Milne polarization is nondegenerate and alternating, and
every element of Milne's group `S(J(s))` centralizes the deck representation `ρ_J s` and preserves
`ω s`. Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Steps 1–2 (`U` preserves the
polarization; `U` commutes with `ℚ[G]`) (checked against source, TeX lines 298 and 304); Milne, Duke
Math. J. 96 (1999), §1 (`S(A)` inside `Sp`) (citation not checked against the text); template
`g32rep_U_le`, `g32rep_form_spec_aux`. -/
public theorem milneForm_spec (s : PrintedCoverIndex) :
    (milneForm s).Nondegenerate ∧ (milneForm s).IsAlt ∧
      ∀ u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol,
        u ∈ Subalgebra.centralizer ℂ (Set.range (markedJacobianRep s)) ∧
          ∀ x y, milneForm s (u x) (u y) = milneForm s x y := by
  have := (torusCohomology_cupProductOf (MarkedOccurrenceData.jac s).X).finite
  have hE : ∀ x, Symplectic.contract (HodgeBlocks.complexifyWedge 2
      (polarizationVec (torusCohomology_cupProductOf (MarkedOccurrenceData.jac s).X)
        (markedMilneData s).pol)) (milneForm s x) = -x :=
    Adapters.f1575_contract_complex_dualForm (markedMilneData s).nondegenerate
  have halt : (milneForm s).IsAlt := fun x => by
    have h := Symplectic.apply_contract_self (HodgeBlocks.complexifyWedge 2
      (polarizationVec (torusCohomology_cupProductOf (MarkedOccurrenceData.jac s).X)
        (markedMilneData s).pol)) (milneForm s x)
    rwa [hE, map_neg, neg_eq_zero] at h
  have hleft : ∀ x, (∀ y, milneForm s x y = 0) → x = 0 := fun x hx => by
    have h0 : milneForm s x = 0 := LinearMap.ext hx
    have h := hE x
    rwa [h0, map_zero, eq_comm, neg_eq_zero] at h
  refine ⟨⟨hleft, fun y hy => hleft y fun x => halt.isRefl _ _ (hy x)⟩, halt, ?_⟩
  intro u hu
  refine ⟨?_, fun x y => ?_⟩
  · rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨g, rfl⟩
    let cover := markedPrintedGeometricPrymFamily.cover s
    let deck := curveJacobianAlgebraicDeck cover.C cover.holomorphic_action g
    exact (hu.2.1 deck.hom deck.isMonHom).symm
  · exact g32rep_form_preserved _ _ hE u ((Module.End.isUnit_iff u).1 hu.1).1 hu.2.2 x y

end Prop46

#print axioms Prop46.markedJacobianRep
#print axioms Prop46.milneForm
#print axioms Prop46.milneForm_spec

end HodgeLean.Foundations.Program.G34Native
