module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46HFixed
public import HodgeLean.Papers.G34.Assembly.Prop46CoupledModel
public import HodgeLean.Papers.G34.Assembly.Prop46Mark
public import HodgeLean.Papers.G34.Assembly.Prop46BalancedWeights
public import HodgeLean.Foundations.Program.G34Native.MarkedCoupledModelFixed
public import HodgeLean.Foundations.Library.Abelian.MarkedPowerCup
public import HodgeLean.Foundations.Library.Algebra.ExteriorMapGrading

/-!
# Milne invariance of the pulled-back coupled classes (h46 unit HF-5)

`Prop46.pulledCoupledInvariant : PulledCoupledInvariant canonicalSignedFrame markedMilneData`, the
`hinv` binder of B0 (`g34_top_hCor47_of_h46_units`). For a wedge class `x` of `W.Vs` in degree `8`:
- HF-2 (`coupled_eq_markedCup_of_mem`): `coupled x` is the marked cup, through `mark s`, of the
  degree-`2(4+k)` part of the exterior model `Γ(t) = coupledModel … t` for some `t ∈ ⋀⁸ W.Vs`;
- HF-1 (`hmark`) with `markedPower_cup_pullback`: its pullback along `(markedMilneData s).proj` is
  `g32p_powerClass` of the lowered tensor `⋀ (lower s)` of that part;
- HF-3 (`MilneAction.heq`), HF-4.11 (`balancedWeights`) and `coupledModel_fixed`: `Γ(t)` is fixed by
  the per-factor actions, so by `g32c_exterior_invariant_degree` the lowered tensor is fixed by the
  diagonal action of every `u` in Milne's group, and the class lies in `g32p_invariants` by
  `Submodule.mem_map`.

Paper: G34 v1.5 Proposition 4.6 (`prop:supply`, TeX l.283-285), proof Steps 1-2 (l.298-304: `Γ` is
`U`-invariant, `π^*` is `U`-equivariant, so `π^*Γ` is `U`-invariant), as used in Step 2's Milne
`S(A)` argument (l.300-304); Step 3 (l.306-310) is the contraction `Γ_*(y)`, rows P-1 to P-3.
DEPARTS: paper Step 1, l.298, computes the `U`-character of `Γ`, and Step 2, l.300-304, passes to
`π^*Γ` and uses `S(J(C)) ⊆ U`; here invariance is tested under Milne's group `S(J)` directly from
head and tail determinant weights (`Prop46.balancedWeights`, HF-4.11;
`MarkedCoupledTail.coupledModel_fixed`, `Prop46.canonical_coupledModel_fixed`,
`Prop46.pulledCoupledInvariant`, HF-5; the tensor step of `coupledClass_fixed`), and `U` itself is never
formed.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

attribute [local irreducible] markedComplementQuotient

local notation "P₀" => markedPrintedGeometricPrymFamily.toPrymFamily
set_option quotPrecheck false in
local notation "m₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  ((OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).m.totient - 1) *
    rank s (markedOrderedComplementEquiv j).1)
local notation "k" => Prop46.tailHalfDegree
local notation "R" => (markedOrderedComplementCount + 1)

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
/-- At the canonical signed frame, the per-factor Milne actions fix the exterior model
`Γ(t) = coupledModel … t` of every head wedge `t ∈ ⋀⁸ W.Vs`, for every `u` in Milne's group:
`coupledModel_fixed` with the weights of `balancedWeights`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6 (`prop:supply`, TeX l.283-285), proof
Step 1 (TeX l.298: `Γ` is `U`-invariant) (checked against source); `coupledModel_fixed`,
`balancedWeights`. -/
public theorem canonical_coupledModel_fixed (s : PrintedCoverIndex)
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol)
    (t : ⋀[ℂ]^(2 * 4) ((P₀).fiber s).W.Vs) :
    ExteriorAlgebra.map (LinearMap.pi fun j => MilneAction.act s u j ∘ₗ LinearMap.proj j)
        (MarkedCoupledTail.coupledModel (MilneLower.headFactor s)
          (fun j => (markedComplementQuotient s j).Q) ((P₀).fiber s).W.Vs (2 * 4) (m₀ s)
          (canonicalSignedFrame.vectors s) t) =
      MarkedCoupledTail.coupledModel (MilneLower.headFactor s)
        (fun j => (markedComplementQuotient s j).Q) ((P₀).fiber s).W.Vs (2 * 4) (m₀ s)
        (canonicalSignedFrame.vectors s) t := by
  have hb := balancedWeights s u hu
  obtain ⟨α, β, hbal, hhead, htail⟩ := hb
  exact MarkedCoupledTail.coupledModel_fixed (MilneLower.headFactor s)
    (fun j => (markedComplementQuotient s j).Q) ((P₀).fiber s).W.Vs (2 * 4) (m₀ s)
    (canonicalSignedFrame.vectors s) (MilneAction.act s u) α β hbal hhead htail t

set_option maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
/-- HF-5: Milne invariance of the pulled-back coupled classes at the canonical signed frame and the
explicit Milne package, the `hinv` binder of `g34_top_hCor47_of_h46_units`. Source: G34 v1.5
(weil-qsqrt3-v1.5), §4.2, Proposition 4.6 (`prop:supply`, TeX l.283-285), proof Steps 1-2 (TeX
l.298-304: `Γ` is `U`-invariant and `π^*` is `U`-equivariant, so `π^*Γ` is `U`-invariant), as used
in Step 2's Milne `S(A)` argument (TeX l.300-304) (checked against source); Milne, Lefschetz classes
on abelian varieties, Duke Math. J. 96 (1999), §1 (citation not checked against the text);
`coupled_eq_markedCup_of_mem`, `hmark`, `markedPower_cup_pullback`, `MilneAction.heq`,
`canonical_coupledModel_fixed`, `g32c_exterior_invariant_degree`. -/
public theorem pulledCoupledInvariant :
    PulledCoupledInvariant canonicalSignedFrame markedMilneData := by
  intro s x hx
  have hobt := coupled_eq_markedCup_of_mem canonicalSignedFrame s (Nat.mul_add 2 4 (k s)).symm
    (mark s) (mark_apply s) x hx
  obtain ⟨t, ht⟩ := hobt
  let w := DirectSum.decompose
    (fun m : ℕ => ⋀[ℂ]^m (∀ j : Fin R, ℂ ⊗[ℚ] HQ (MilneLower.factor s j).X 1))
    (MarkedCoupledTail.coupledModel (MilneLower.headFactor s)
      (fun j => (markedComplementQuotient s j).Q) ((P₀).fiber s).W.Vs (2 * 4) (m₀ s)
      (canonicalSignedFrame.vectors s) t) (2 * (4 + k s))
  refine Submodule.mem_map.2 ⟨exteriorPower.map (2 * (4 + k s)) (MilneLower.lower s) w, ?_, ?_⟩
  · refine (Submodule.mem_iInf _).2 fun u => (Submodule.mem_iInf _).2 fun hu => ?_
    rw [LinearMap.mem_eqLocus, LinearMap.id_apply]
    exact g32c_exterior_invariant_degree (MilneLower.lower s)
      (g32p_diag (MarkedOccurrenceData.jac s).X u R)
      (LinearMap.pi fun j => MilneAction.act s u j ∘ₗ LinearMap.proj j)
      (MilneAction.heq s u hu) (2 * (4 + k s)) _ (canonical_coupledModel_fixed s u hu t)
  · have hpull := markedPower_cup_pullback (MarkedOccurrenceData.jac s) (coupledProduct s) R
      (2 * (4 + k s)) (markedMilneData s).proj (mark s) (MilneLower.lower s) (hmark s) w
    rw [ht]
    exact hpull.symm

end Prop46

#print axioms Prop46.canonical_coupledModel_fixed
#print axioms Prop46.pulledCoupledInvariant

end HodgeLean.Foundations.Program.G34Native
