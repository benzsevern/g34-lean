module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46HeadDetProofs

/-! # The head determinant of Milne's group (h46 unit HF-4.7c)

For `u` in Milne's group `g32p_lefschetz` of the actual marked Jacobian `J(s)`, the determinant of
the transported head action `headAct s u` (`act s u 0`) on the `i√3`-eigenspace `W.Vs` of the
Prym head is the determinant character `rfd_det τ ρ_J u` of the **conjugate** `τ` of the printed
reflection constituent on `ρ_J s = markedJacobianRep s`.

Orientation: `W.J` is precomposition with the quadratic operator `q = z - z⁻¹` on the saturated head lattice
(`CurveFactorData.h1_quadratic`), and `q` acts on the printed constituent `σ` of the periods by `+i√3`
(`printedQuadratic_scalar`), so `W.Vs` is dual to the `σ`-part `line_σ ⊗ M_σ` of the head periods; restriction of
characters (`Prop46.milneHead_h1_pullback`, HF-4.7b) identifies it with a quotient of the `σ*`-isotypic part of
`H¹(J)`, on which the deck acts contragrediently. Hence the conjugate `σ̄ = σ*`, not `σ`. With deck invariance of
`ω s` (HF-4.6a), `rfd_det σ̄ = (rfd_det σ)⁻¹` (`head_det_mul_printed` in the checks).

Scope: implication from HF-4.3 (`headAct_stable`), HF-4.6 (`milneForm_spec`) and HF-4.7b; the body goes through the
`u`-independent identification `Prop46.head_eval`, whose body `Prop46.head_eval_aux` applies the family-generic
`HeadDetProofs.family_head_eval`. Not claimed: the balance with the tail weights (HF-4.10). -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **HF-4.7c, head evaluation.** For a simple `τ` with the conjugate printed character, some `x ∈ τ`
makes `φ ↦ i^* (φ x)` injective on `Hom_G(τ, ℂ ⊗ H¹(J(s)))` with image `W.Vs` of the head, where
`i^*` is the complexified pullback along the pinned head inclusion. Source: G34 v1.5
(weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source, TeX lines 300-304); Serre,
*Linear representations of finite groups* (1977), §2.6 (citation not checked against the text). -/
public theorem head_eval (s : PrintedCoverIndex) (τ : FDRep ℂ PrintedReflectionGroup) [Simple τ]
    (hchar : ∀ g, τ.character g = star ((FDRep.of printedRepresentation).character g)) :
    ∃ x : τ,
      Function.Injective (fun φ : rfd_mult τ (markedJacobianRep s) =>
        (homPullback (milneHeadInc s).hom 1).baseChange ℂ (φ.1 x)) ∧
      ∀ y, y ∈ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).W.Vs ↔
        ∃ φ : rfd_mult τ (markedJacobianRep s),
          (homPullback (milneHeadInc s).hom 1).baseChange ℂ (φ.1 x) = y :=
  head_eval_aux s τ hchar

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **HF-4.7c.** For `u` in Milne's group of the actual marked Jacobian, the determinant of the
transported head action on `W.Vs` is the determinant character, on the deck representation
`ρ_J s`, of the conjugate `τ` of the printed reflection constituent.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 1 (`U` acts on `V_s` through
`e_σ`) and Step 2 (checked against source, TeX lines 298 and 304); Birkenhake–Lange, Complex
Abelian Varieties, 2nd ed. (2004), §§1.2, 13.2 (citation not checked against the text). -/
public theorem head_det (s : PrintedCoverIndex) :
    ∀ (u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
      (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol)
      (τ : FDRep ℂ PrintedReflectionGroup), Simple τ →
      (∀ g, τ.character g = star ((FDRep.of printedRepresentation).character g)) →
      LinearMap.det ((HeadStable.headAct s u).restrict (HeadStable.headAct_stable s hu)) =
        rfd_det τ (markedJacobianRep s) u ((milneForm_spec s).2.2 u hu).1 :=
  head_det_aux s

/-- The statement at `printedCoverBase`. -/
example (u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac printedCoverBase).X 1))
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac printedCoverBase).X
      (markedMilneData printedCoverBase).pol)
    (τ : FDRep ℂ PrintedReflectionGroup) (hτ : Simple τ)
    (hchar : ∀ g, τ.character g = star ((FDRep.of printedRepresentation).character g)) :
    LinearMap.det ((HeadStable.headAct printedCoverBase u).restrict
        (HeadStable.headAct_stable printedCoverBase hu)) =
      rfd_det τ (markedJacobianRep printedCoverBase) u
        ((milneForm_spec printedCoverBase).2.2 u hu).1 :=
  head_det printedCoverBase u hu τ hτ hchar

end Prop46

#print axioms Prop46.head_det
#print axioms Prop46.head_eval

end HodgeLean.Foundations.Program.G34Native
