module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46
public import HodgeLean.Foundations.Program.MilneDivisorsPowers

/-!
# The canonical exterior lift of Proposition 4.6

The cup map `g32p_powerClass` from the exterior power of the first cohomology of `J(s)` to the
cohomology of the power `J(s)^R` is bijective (`m2_powerClass_bijective`). The canonical lift of a
wedge class is the preimage of its pulled-back coupled class under that bijection, so the
realization premise `hrealize` of `g34_actual_Cor47_of_premises` holds at this lift by
`apply_symm_apply`. The geometric content of Step 2 moves into the fixedness premise `hfixed`
at this lift: the zero lift satisfies `hfixed` trivially and fails `hrealize` on every wedge class
whose pulled-back coupled class is nonzero.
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
/-- The cup map from the exterior power of `H¹(J(s))^R` onto the cohomology of `J(s)^R`,
as a linear equivalence (bijective by `m2_powerClass_bijective`).
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
@[expose] public def powerClassEquiv (s : PrintedCoverIndex) :
    ⋀[ℂ]^(2 * (4 + k s)) (Fin R → ℂ ⊗[ℚ] HQ (J(s)).X 1) ≃ₗ[ℂ]
      ℂ ⊗[ℚ] HQ (g3_power (J(s)).X R) (2 * (4 + k s)) :=
  LinearEquiv.ofBijective (g32p_powerClass (J(s)).X R (2 * (4 + k s)))
    (m2_powerClass_bijective (J(s)).X R (2 * (4 + k s)))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The canonical exterior lift: the preimage under the cup bijection of the pulled-back
coupled class.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
@[expose] public def canonicalLift (frame : SignedFrame) (milne : ∀ s, MilneData s) :
    AmbientLift := fun s x =>
  (powerClassEquiv s).symm
    ((homPullback (milne s).proj (2 * (4 + k s))).baseChange ℂ
      (coupled frame s (Nat.mul_add 2 4 (k s)).symm x))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The cup image of the canonical lift is the pulled-back coupled class.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem powerClass_canonicalLift (frame : SignedFrame) (milne : ∀ s, MilneData s)
    (s : PrintedCoverIndex) (hc : 2 * 4 + 2 * k s = 2 * (4 + k s))
    (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)) :
    g32p_powerClass (J(s)).X R (2 * (4 + k s)) (canonicalLift frame milne s x) =
      (homPullback (milne s).proj (2 * (4 + k s))).baseChange ℂ (coupled frame s hc x) :=
  (powerClassEquiv s).apply_symm_apply _

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The realization premise holds at the canonical lift, for every frame and Milne package.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem canonicalLift_realization (frame : SignedFrame) (milne : ∀ s, MilneData s) :
    CrossRealization frame milne (canonicalLift frame milne) :=
  fun s hc x _ => (powerClass_canonicalLift frame milne s hc x).symm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The canonical lift is nonzero at every input whose pulled-back coupled class is nonzero.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem canonicalLift_ne_zero (frame : SignedFrame) (milne : ∀ s, MilneData s)
    (s : PrintedCoverIndex) (hc : 2 * 4 + 2 * k s = 2 * (4 + k s))
    (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4))
    (hx : (homPullback (milne s).proj (2 * (4 + k s))).baseChange ℂ (coupled frame s hc x) ≠ 0) :
    canonicalLift frame milne s x ≠ 0 := by
  intro h
  apply hx
  rw [← powerClass_canonicalLift frame milne s hc x, h, map_zero]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
/-- The zero lift fails the realization premise at every wedge class whose pulled-back coupled
class is nonzero.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem not_realization_zeroLift (frame : SignedFrame) (milne : ∀ s, MilneData s)
    (s : PrintedCoverIndex) (hc : 2 * 4 + 2 * k s = 2 * (4 + k s))
    (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4))
    (hw : x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8)
    (hx : (homPullback (milne s).proj (2 * (4 + k s))).baseChange ℂ (coupled frame s hc x) ≠ 0) :
    ¬ CrossRealization frame milne (fun _ _ => 0) := by
  intro h
  exact hx ((h s hc x hw).trans (map_zero (g32p_powerClass (J(s)).X R (2 * (4 + k s)))))

end Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
/-- Implication from the paper's signed frame, rational dual, nonzero pairing and Step 1
fixedness of the canonical exterior lift to the Corollary 4.7 supply. The realization premise is
supplied at the canonical lift (`Prop46.canonicalLift_realization`); its content is carried by
`hfixed` at that lift.

Source: G34 v1.5, §4.2, Corollary 4.7 and Proposition 4.6, Steps 1–3
(checked against source). -/
public theorem g34_actual_Cor47_of_canonical_lift
    (frame : Prop46.SignedFrame)
    (y : Prop46.SchoenDual frame)
    (milne : ∀ s, Prop46.MilneData s)
    (hpair : ∀ s (hv : 2 * k s + 2 * (d s - k s) = 2 * d s),
      (cupProductOf (B s).X).cupC hv (z s (frame.vectors s)) (y.value s) ≠ 0)
    (hfixed : ∀ s (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)),
      x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8 →
      ∀ u ∈ g32p_lefschetz (J(s)).X (milne s).pol,
        exteriorPower.map (2 * (4 + k s)) (g32p_diag (J(s)).X u R)
            (Prop46.canonicalLift frame milne s x) =
          Prop46.canonicalLift frame milne s x) :
    g34s_Prop46 P₀ :=
  g34_actual_Cor47_of_premises frame y milne (Prop46.canonicalLift frame milne) hpair hfixed
    (Prop46.canonicalLift_realization frame milne)

#print axioms Prop46.powerClassEquiv
#print axioms Prop46.canonicalLift
#print axioms Prop46.powerClass_canonicalLift
#print axioms Prop46.canonicalLift_realization
#print axioms Prop46.canonicalLift_ne_zero
#print axioms Prop46.not_realization_zeroLift
#print axioms g34_actual_Cor47_of_canonical_lift

end HodgeLean.Foundations.Program.G34Native
