module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.Assembly.Prop46
public import HodgeLean.Papers.G34.MarkedOccurrenceQuotientWiring
public import HodgeLean.Papers.G34.PairedRamificationParity
public import HodgeLean.Foundations.Library.Abelian.MilneRetraction
import HodgeLean.Adapters.KleimanProduct
import HodgeLean.Foundations.Program.PrymWeilLineAssemblyProductInterfaces

/-!
# Corollary 4.7 on the actual ordered signed quotients

Implication from the signed complement, Schoen dual and Milne inputs.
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
set_option quotPrecheck false in
local notation "Q₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  (markedComplementQuotient s j).Q)
set_option quotPrecheck false in
local notation "m₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  ((OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).m.totient - 1) *
    rank s (markedOrderedComplementEquiv j).1)
set_option quotPrecheck false in
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1

namespace Prop46

/-- The ordered product of the actual complementary quotients.
Source: G34 v1.5, §4.2, Proposition 4.6, Spaces, classes and degrees (checked against source). -/
public abbrev complementProduct (s : PrintedCoverIndex) := orderedProductVariety (Q₀ s)

/-- The dimension of the actual ordered complement.
Source: G34 v1.5, §4.2, Proposition 4.6, Spaces, classes and degrees (checked against source). -/
public abbrev complementDimension (s : PrintedCoverIndex) :=
  TopologicalSpace.dim (complementProduct s).X.left

/-- The half-degree of the complementary determinant.
Source: G34 v1.5, §4.2, Proposition 4.6, Spaces, classes and degrees (checked against source). -/
public abbrev tailHalfDegree (s : PrintedCoverIndex) := (∑ j, m₀ s j) / 2

/-- The tail class determined by the frame on the actual ordered complement.
Source: G34 v1.5, §4.2, Proposition 4.6, Spaces, classes and degrees (checked against source). -/
public abbrev framedTail (s : PrintedCoverIndex)
    (frame : ∀ j, Fin (m₀ s j) → ℂ ⊗[ℚ] HQ (Q₀ s j).X 1) :=
  MarkedCoupledTail.tailClass (Q₀ s) (tailHalfDegree s) (m₀ s) frame


example (s : PrintedCoverIndex) : complementProduct s = orderedProductVariety (Q₀ s) := rfl

example (s : PrintedCoverIndex) :
    complementDimension s = TopologicalSpace.dim (complementProduct s).X.left := rfl

example (s : PrintedCoverIndex) : tailHalfDegree s = (∑ j, m₀ s j) / 2 := rfl

example (s : PrintedCoverIndex)
    (frame : ∀ j, Fin (m₀ s j) → ℂ ⊗[ℚ] HQ (Q₀ s j).X 1) :
    framedTail s frame =
      MarkedCoupledTail.tailClass (Q₀ s) (tailHalfDegree s) (m₀ s) frame := rfl

end Prop46

local notation "B" => Prop46.complementProduct
local notation "d" => Prop46.complementDimension
local notation "k" => Prop46.tailHalfDegree
local notation "z" => Prop46.framedTail

/-- The actual occurrence degrees satisfy the factorwise capacity and total parity constraints. -/
public theorem g34_actual_prop46_degrees :
    (∀ s j, m₀ s j ≤ 2 * TopologicalSpace.dim (Q₀ s j).X.left) ∧
    (∀ s, (∑ j, m₀ s j) % 2 = 0) := by
  obtain ⟨m, hm, hbound, heven⟩ := ordered_occurrence_degrees_of_totient
    markedOrderedComplementEquiv Q₀ (fun b => (OrderedSupplierRank.chart b).m)
    (fun s b => rank s b) markedComplementQuotient_dim marked_retained_rank_mod_two
  have hm₀ : m = m₀ := funext fun s => funext fun j => hm s j
  subst m
  exact ⟨hbound, heven⟩

/-- The total actual complement degree fits in the cohomology of the ordered product. -/
public theorem g34_actual_prop46_total (s : PrintedCoverIndex) :
    (∑ j, m₀ s j) ≤ 2 * d s := by
  change (∑ j, m₀ s j) ≤ 2 * TopologicalSpace.dim (orderedProductVariety (Q₀ s)).X.left
  rw [orderedProductVariety_dim_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => g34_actual_prop46_degrees.1 s j

namespace Prop46

set_option quotPrecheck false in
local notation "order(" j ")" => (OrderedSupplierRank.chart (row(j))).m

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- A basis of the sum of cyclotomic eigenspaces excluding the signed embedding.
The operator and primitive root specify the cyclotomic marking of each selected quotient.
The excluded unit is `t_j = -sign (weight j)`: the head line `W.Vs = det M_σ̄` has character
`-e_σ`, whose expansion has signs `-sign n_j` (TeX lines 288 and 318).
Source: G34 v1.5, §4.2, Proposition 4.6, Spaces, classes and degrees (checked against source). -/
public structure SignedFrame where
  action : ∀ s j, Module.End ℂ (ℂ ⊗[ℚ] HQ (Q₀ s j).X 1)
  generator : ∀ j : Fin markedOrderedComplementCount, expansion.subgroup (row(j))
  root : Fin markedOrderedComplementCount → ℂ
  root_eq : ∀ j, root j = ((expansion.character (row(j)) (generator j) : ℂˣ) : ℂ)
  primitive : ∀ j, IsPrimitiveRoot (root j) (order(j))
  deck_intertwines : ∀ s j,
    let cover := markedPrintedGeometricPrymFamily.cover s
    let pull := (homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ
    let deck := curveJacobianAlgebraicDeck cover.C cover.holomorphic_action (generator j).val
    (homPullback deck.hom 1).baseChange ℂ ∘ₗ pull = pull ∘ₗ action s j
  basis : ∀ s j, Module.Basis (Fin (m₀ s j)) ℂ
    ↥(show Submodule ℂ (ℂ ⊗[ℚ] HQ (Q₀ s j).X 1) from
      ⨆ t : {t : (ZMod (order(j)))ˣ // t.val ≠
          (if 0 ≤ expansion.weight (row(j)).val then -1 else 1)},
        (action s j).eigenspace (root j ^ (t.val.val).val))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Forget the eigenspace subtype on the signed complementary basis.
Source: G34 v1.5, §4.2, Proposition 4.6, definition of the tail (checked against source). -/
@[expose] public def SignedFrame.vectors (frame : SignedFrame) (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (i : Fin (m₀ s j)) :
    ℂ ⊗[ℚ] HQ (Q₀ s j).X 1 := (frame.basis s j i).val

private def cupInOrder (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (cup : CupProduct X) :
    ∀ {r : ℕ} (p : Fin r → ℕ), (∀ j, HQ X (p j)) → HQ X (∑ j, p j)
  | 0, p, _ =>
    HQ.castEquiv X (Fin.sum_univ_zero p).symm (unitClass X)
  | _ + 1, p, a =>
    cup.cup (Fin.sum_univ_succ p).symm (a 0)
      (cupInOrder X cup (fun j => p j.succ) (fun j => a j.succ))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Rational external product of the pullbacks along the actual ordered projections.
Source: G34 v1.5, §4.2, Proposition 4.6, definition of the dual (checked against source). -/
public def rationalExternal {r : ℕ} (Q : Fin r → AbelianQuotient.Variety) (p : Fin r → ℕ)
    (a : ∀ j, HQ (Q j).X (p j)) : HQ (orderedProductVariety Q).X (∑ j, p j) :=
  let product := orderedProductVariety Q
  cupInOrder product.X (cupProductOf product.X) p
    (fun j => homPullback (cfd_proj r (fun j => (Q j).X) j) (p j) (a j))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The rational Schoen factors and the cycle-span evidence for their external product
in the contraction degree.
Source: G34 v1.5, §4.2, Proposition 4.6 and Lemma 4.4 (checked against source). -/
public structure SchoenDual (frame : SignedFrame) where
  factor : ∀ s j, HQ (Q₀ s j).X (rank s (row(j)))
  nonzero : ∀ s j, factor s j ≠ 0
  weil : ∀ s j, ((1 : ℂ) ⊗ₜ[ℚ] factor s j) ∈
    ⨆ t : (ZMod (order(j)))ˣ,
      g32p_wedgeClasses (Q₀ s j).X
        ((frame.action s j).eigenspace (frame.root j ^ t.val.val)) (rank s (row(j)))
  degree : ∀ s, (∑ j, rank s (row(j))) = 2 * (d s - k s)
  algebraic : ∀ s, HQ.castEquiv (B s).X (degree s)
    (rationalExternal (Q₀ s) (fun j => rank s (row(j))) (factor s)) ∈
      algebraicCycleClassSpan (B s).X (d s - k s)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Extend the specified rational external product to complex coefficients.
Source: G34 v1.5, §4.2, Proposition 4.6, definition of the dual (checked against source). -/
@[expose] public def SchoenDual.value {frame : SignedFrame} (y : SchoenDual frame)
    (s : PrintedCoverIndex) : ℂ ⊗[ℚ] HQ (B s).X (2 * (d s - k s)) :=
  (1 : ℂ) ⊗ₜ[ℚ] HQ.castEquiv (B s).X (y.degree s)
    (rationalExternal (Q₀ s) (fun j => rank s (row(j))) (y.factor s))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The same Prym-head and ordered-complement product used in the contraction.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
@[expose] public def coupledProduct (s : PrintedCoverIndex) : AbelianQuotient.Variety where
  X := ((P₀).fiber s).X ⊗ (B s).X
  group := inferInstance
  commutative := inferInstance
  integral := inferInstance
  smooth := inferInstance
  projective := inferInstance

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The printed Jacobian polarization and positive power retraction of the coupled product.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
public structure MilneData (s : PrintedCoverIndex) where
  pol : HQ (MarkedOccurrenceData.jac s).X 2
  nondegenerate : IsNondegenerate
    (polarizationVec (torusCohomology_cupProductOf (MarkedOccurrenceData.jac s).X) pol)
  positive : PolarizationPositive (finiteBetti_abelian (MarkedOccurrenceData.jac s).X)
    (spec_bettiDeRhamIso_abelian (MarkedOccurrenceData.jac s).X)
    (hodgeDecomposition_of_abelian (MarkedOccurrenceData.jac s).X)
    (torusCohomology_cupProductOf (MarkedOccurrenceData.jac s).X) nondegenerate
  inc : (coupledProduct s).X ⟶ g3_power (MarkedOccurrenceData.jac s).X
    (markedOrderedComplementCount + 1)
  proj : g3_power (MarkedOccurrenceData.jac s).X
    (markedOrderedComplementCount + 1) ⟶ (coupledProduct s).X
  incMon : IsMonHom inc
  scale : ℕ
  scalePositive : 0 < scale
  retract : inc ≫ proj = 𝟙 (coupledProduct s).X ^ scale

set_option quotPrecheck false in
local notation "P(" s ")" => ((P₀).fiber s)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The coupled correspondence class in the contraction degree.
Source: G34 v1.5, §4.2, Proposition 4.6, definition of Γ (checked against source). -/
@[expose] public def coupled (frame : SignedFrame) (s : PrintedCoverIndex)
    (hc : 2 * 4 + 2 * k s = 2 * (4 + k s))
    (x : ℂ ⊗[ℚ] HQ (P(s)).X (2 * 4)) :
    ℂ ⊗[ℚ] HQ (coupledProduct s).X (2 * (4 + k s)) :=
  (HQ.castEquiv (coupledProduct s).X hc).toLinearMap.baseChange ℂ
    (cq8_crossC (P(s)).X (B s).X (2 * 4) (2 * k s) x (z s (frame.vectors s)))


set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Top-degree cup nonvanishing for the supplied tail and dual on one printed fibre.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 3 (checked against source). -/
@[expose] public def PairingAt (s : PrintedCoverIndex)
    (vectors : ∀ j, Fin (m₀ s j) → ℂ ⊗[ℚ] HQ (Q₀ s j).X 1)
    (dual : ℂ ⊗[ℚ] HQ (B s).X (2 * (d s - k s))) : Prop :=
  ∀ hv : 2 * k s + 2 * (d s - k s) = 2 * d s,
    (cupProductOf (B s).X).cupC hv (z s vectors) dual ≠ 0

/-- The exact pairing input to the printed Corollary 4.7 assembly.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 3 (checked against source). -/
@[expose] public def PairingContract (frame : SignedFrame) (y : SchoenDual frame) : Prop :=
  ∀ s, PairingAt s (frame.vectors s) (y.value s)

private theorem cup_cast_right (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (cup : CupProduct X)
    {i j j' n : ℕ} (h : j = j') (e : i + j = n) (e' : i + j' = n)
    (a : HQ X i) (b : HQ X j) :
    cup.cup e a b = cup.cup e' a (HQ.castEquiv X h b) := by
  subst j'
  rfl

private theorem cast_roundtrip (X : Over (Spec ↧ℂ)) {m n : ℕ}
    (h : m = n) (e : n = m) (a : HQ X m) :
    HQ.castEquiv X e (HQ.castEquiv X h a) = a := by
  subst n
  rfl

set_option maxHeartbeats 400000 in
private theorem cupInOrder_algebraic (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (cup : CupProduct X)
    (hm : CycleClassMultiplicative cup) :
    ∀ {r : ℕ} (p q : Fin r → ℕ) (eqDegree : ∀ j, p j = 2 * q j)
      (a : ∀ j, HQ X (p j)) (ha : ∀ j, HQ.castEquiv X (eqDegree j) (a j) ∈
        algebraicCycleClassSpan X (q j))
      (h : (∑ j, p j) = 2 * ∑ j, q j),
      HQ.castEquiv X h (cupInOrder X cup p a) ∈ algebraicCycleClassSpan X (∑ j, q j) := by
  intro r
  induction r with
  | zero =>
    intro p q eqDegree a ha h
    have zero_case (n : ℕ) (hn : n = 0) (e : (∑ j, p j) = 2 * n) :
        HQ.castEquiv X e (HQ.castEquiv X (Fin.sum_univ_zero p).symm (unitClass X)) ∈
          algebraicCycleClassSpan X n := by
      subst n
      have he := cast_roundtrip X (Fin.sum_univ_zero p).symm
        (show (∑ j, p j) = 0 from e) (unitClass X)
      exact Eq.mpr (congrArg (fun v : HQ X 0 => v ∈ algebraicCycleClassSpan X 0) he)
        unitClass_mem_algebraicCycleClassSpan
    exact zero_case _ (Fin.sum_univ_zero q) h
  | succ r ih =>
    intro p q eqDegree a ha h
    obtain rfl : p = fun j => 2 * q j := funext eqDegree
    have htail : (∑ j : Fin r, 2 * q j.succ) = 2 * ∑ j : Fin r, q j.succ :=
      (Finset.mul_sum ..).symm
    have hmem := ih (fun j => 2 * q j.succ) (fun j => q j.succ) (fun _ => rfl)
      (fun j => a j.succ) (fun j => ha j.succ) htail
    have hhead := ha 0
    simp only [HQ.castEquiv_apply_self] at hhead
    have htarget : 2 * q 0 + 2 * (∑ j : Fin r, q j.succ) = 2 * ∑ j, q j := by
      rw [Fin.sum_univ_succ q, Nat.mul_add]
    have heq : HQ.castEquiv X h (cupInOrder X cup (fun j => 2 * q j) a) =
        cup.cup htarget (a 0)
          (HQ.castEquiv X htail (cupInOrder X cup (fun j => 2 * q j.succ)
            (fun j => a j.succ))) := by
      rw [cupInOrder, CupProduct.castEquiv_cup]
      exact cup_cast_right X cup htail _ htarget _ _
    rw [heq]
    exact hm.mem_of_eq htarget _ _ hhead hmem

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem ordered_proj_pullback_algebraic {r : ℕ} (Q : Fin r → AbelianQuotient.Variety)
    (j : Fin r) (p : ℕ) (v : HQ (Q j).X (2 * p))
    (hv : v ∈ algebraicCycleClassSpan (Q j).X p) :
    homPullback (cfd_proj r (fun i => (Q i).X) j) (2 * p) v ∈
      algebraicCycleClassSpan (orderedProductVariety Q).X p := by
  rw [← g32c_cycleSpan_eq] at hv ⊢
  let A := Q j
  let product := orderedProductVariety Q
  exact @cfd_hom_pullback_span A.X A.group A.commutative A.integral A.smooth A.projective
    product.X product.group product.commutative product.integral product.smooth product.projective
    (cfd_proj r (fun i => (Q i).X) j) (g32c_finite_projection_hom r (fun i => (Q i).X) j) p v hv

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The complexification of the supplied rational subspace `paperWeil` equals the sum of the
rank-degree eigenspace wedge classes of the frame, on each selected quotient.
By `SchoenWeilComparison.unique` this determines `paperWeil` as the unique rational form of that
sum. Identifying it with the paper's transported space `W_F(P_i)` needs the separate
computation that the paper's space complexifies to the same sum.
Source: G34 v1.5, §4.2, Lemma 4.4 and Proposition 4.6, Step 3 (checked against source). -/
public def SchoenWeilComparison (frame : SignedFrame)
    (paperWeil : ∀ s j, Submodule ℚ (HQ (Q₀ s j).X (rank s (row(j))))) : Prop :=
  ∀ s j, (paperWeil s j).baseChange ℂ =
    ⨆ t : (ZMod (order(j)))ˣ,
      g32p_wedgeClasses (Q₀ s j).X
        ((frame.action s j).eigenspace (frame.root j ^ t.val.val)) (rank s (row(j)))

private theorem mem_of_tmul_mem_baseChange {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ V) (x : V) (hx : (1 : ℂ) ⊗ₜ[ℚ] x ∈ W.baseChange ℂ) : x ∈ W := by
  have hle : W.baseChange ℂ ≤ LinearMap.ker (W.mkQ.baseChange ℂ) := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    change W.mkQ.baseChange ℂ (1 ⊗ₜ[ℚ] v) = 0
    rw [LinearMap.baseChange_tmul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr hv, TensorProduct.tmul_zero]
  have hz := hle hx
  rw [LinearMap.mem_ker, LinearMap.baseChange_tmul] at hz
  have hq : W.mkQ x = 0 := by simpa using hz
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The rational subspace in the Weil-space comparison is unique: two rational subspaces whose
complexifications both equal the eigenspace wedge sum of the frame coincide.
Source: G34 v1.5, §4.2, Lemma 4.4 and Proposition 4.6, Step 3 (checked against source). -/
public theorem SchoenWeilComparison.unique {frame : SignedFrame}
    {W₁ W₂ : ∀ s j, Submodule ℚ (HQ (Q₀ s j).X (rank s (row(j))))}
    (h₁ : SchoenWeilComparison frame W₁) (h₂ : SchoenWeilComparison frame W₂) : W₁ = W₂ := by
  funext s j
  have hbc : (W₁ s j).baseChange ℂ = (W₂ s j).baseChange ℂ := (h₁ s j).trans (h₂ s j).symm
  apply le_antisymm
  · intro x hx
    apply mem_of_tmul_mem_baseChange
    rw [← hbc]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hx
  · intro x hx
    apply mem_of_tmul_mem_baseChange
    rw [hbc]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hx

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Individually algebraic rational Schoen classes on the selected quotients.
Source: G34 v1.5, §4.2, Lemma 4.4 and Proposition 4.6, Spaces, classes and degrees
(checked against source). -/
public structure SchoenFactors
    (paperWeil : ∀ s j, Submodule ℚ (HQ (Q₀ s j).X (rank s (row(j))))) where
  factor : ∀ s j, HQ (Q₀ s j).X (rank s (row(j)))
  nonzero : ∀ s j, factor s j ≠ 0
  weil : ∀ s j, factor s j ∈ paperWeil s j
  degree : ∀ s, (∑ j, rank s (row(j))) = 2 * (d s - k s)
  algebraic : ∀ s j, HQ.castEquiv (Q₀ s j).X
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (marked_retained_rank_mod_two s (row(j))))).symm
      (factor s j) ∈ algebraicCycleClassSpan (Q₀ s j).X (rank s (row(j)) / 2)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Pull back each algebraic factor and multiply in the specified order.
Source: G34 v1.5, §4.2, Proposition 4.6, Spaces, classes and degrees (checked against source). -/
@[expose] public def SchoenFactors.toSchoenDual {frame : SignedFrame}
    {paperWeil : ∀ s j, Submodule ℚ (HQ (Q₀ s j).X (rank s (row(j))))}
    (y : SchoenFactors paperWeil) (hWeil : SchoenWeilComparison frame paperWeil) :
    SchoenDual frame where
  factor := y.factor
  nonzero := y.nonzero
  weil := by
    intro s j
    have hm : ((1 : ℂ) ⊗ₜ[ℚ] y.factor s j) ∈ (paperWeil s j).baseChange ℂ :=
      Submodule.tmul_mem_baseChange_of_mem 1 (y.weil s j)
    rwa [hWeil s j] at hm
  degree := y.degree
  algebraic := by
    intro s
    let p (j : Fin markedOrderedComplementCount) := rank s (row(j))
    let q (j : Fin markedOrderedComplementCount) := p j / 2
    have eqDegree (j : Fin markedOrderedComplementCount) : p j = 2 * q j :=
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (marked_retained_rank_mod_two s (row(j))))).symm
    have hs : (∑ j, p j) = 2 * ∑ j, q j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => eqDegree j
    have hq : (∑ j, q j) = d s - k s := by
      have hd := y.degree s
      change (∑ j, p j) = _ at hd
      omega
    have hpull (j : Fin markedOrderedComplementCount) :
        HQ.castEquiv (B s).X (eqDegree j)
          (homPullback (cfd_proj _ (fun i => (Q₀ s i).X) j) (p j) (y.factor s j)) ∈
          algebraicCycleClassSpan (B s).X (q j) := by
      let proj := cfd_proj _ (fun i => (Q₀ s i).X) j
      have hcast (n l : ℕ) (h : n = l) (v : HQ (Q₀ s j).X n) :
          HQ.castEquiv (B s).X h (homPullback proj n v) =
            homPullback proj l (HQ.castEquiv (Q₀ s j).X h v) := by
        subst l
        rfl
      rw [hcast]
      exact ordered_proj_pullback_algebraic (Q₀ s) j (q j)
        (HQ.castEquiv (Q₀ s j).X (eqDegree j) (y.factor s j)) (y.algebraic s j)
    have ha := cupInOrder_algebraic (B s).X (cupProductOf (B s).X)
      (hc9k_cycleClassMultiplicative (B s).X) p q eqDegree _ hpull hs
    have transport (n n' : ℕ) (h : n = n') (v : HQ (B s).X (∑ j, p j))
        (e : (∑ j, p j) = 2 * n) (e' : (∑ j, p j) = 2 * n')
        (hv : HQ.castEquiv (B s).X e v ∈ algebraicCycleClassSpan (B s).X n) :
        HQ.castEquiv (B s).X e' v ∈ algebraicCycleClassSpan (B s).X n' := by
      subst n'
      exact hv
    exact transport _ _ hq _ hs (y.degree s) ha

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Equality of the Milne polarization with a given degree-two class. The paper-facing adapter
applies it only to the class of the supplied `ThetaPolarization`, where it holds by `rfl`; no
comparison with the canonical theta class of the Jacobian is stated or used.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
public def CanonicalPolarization (s : PrintedCoverIndex) (a : MilneData s)
    (thetaClass : HQ (MarkedOccurrenceData.jac s).X 2) : Prop :=
  a.pol = thetaClass

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Coordinatewise agreement of the Milne retraction with given ambient endomorphisms at the
common denominator `a.scale`. The paper-facing adapter applies it only to the supplied
`IdempotentImageRetraction.numerator`; no comparison with the paper's marked idempotents is
stated or used.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
public def MarkedIdempotentRetraction (s : PrintedCoverIndex) (a : MilneData s)
    (numerator : Fin (markedOrderedComplementCount + 1) →
      AbelianEnd (MarkedOccurrenceData.jac s).X) : Prop :=
  ∀ j, a.proj ≫ a.inc ≫ g3_proj (MarkedOccurrenceData.jac s).X _ j =
    g3_proj (MarkedOccurrenceData.jac s).X _ j ≫ (numerator j).hom

set_option maxHeartbeats 400000 in
/-- A supplied degree-two class on the printed Jacobian with the polarization laws needed by
Milne. It is not identified with the canonical theta class: that identification is not made here, is not
a binder of the adapter, and none of the proofs here needs it.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
public structure ThetaPolarization (s : PrintedCoverIndex) where
  thetaClass : HQ (MarkedOccurrenceData.jac s).X 2
  nondegenerate : IsNondegenerate
    (polarizationVec (torusCohomology_cupProductOf (MarkedOccurrenceData.jac s).X) thetaClass)
  positive : PolarizationPositive (finiteBetti_abelian (MarkedOccurrenceData.jac s).X)
    (spec_bettiDeRhamIso_abelian (MarkedOccurrenceData.jac s).X)
    (hodgeDecomposition_of_abelian (MarkedOccurrenceData.jac s).X)
    (torusCohomology_cupProductOf (MarkedOccurrenceData.jac s).X) nondegenerate

set_option maxHeartbeats 400000 in
/-- Common-denominator retraction maps onto the coupled product, with supplied coordinate
numerators. The numerators are not identified with the paper's marked idempotents: that
identification is not made here, is not a binder of the adapter, and none of the proofs here needs it.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
public structure IdempotentImageRetraction (s : PrintedCoverIndex) where
  inc : (coupledProduct s).X ⟶ g3_power (MarkedOccurrenceData.jac s).X
    (markedOrderedComplementCount + 1)
  proj : g3_power (MarkedOccurrenceData.jac s).X
    (markedOrderedComplementCount + 1) ⟶ (coupledProduct s).X
  incMon : IsMonHom inc
  denominator : ℕ
  denominatorPositive : 0 < denominator
  retract : inc ≫ proj = 𝟙 (coupledProduct s).X ^ denominator
  numerator : Fin (markedOrderedComplementCount + 1) → AbelianEnd (MarkedOccurrenceData.jac s).X
  coordinate : ∀ j, proj ≫ inc ≫ g3_proj (MarkedOccurrenceData.jac s).X _ j =
    g3_proj (MarkedOccurrenceData.jac s).X _ j ≫ (numerator j).hom

set_option maxHeartbeats 400000 in
/-- Supply Milne's polarization and retraction from the paper-facing data.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
@[expose] public def MilneData.ofPaper {s : PrintedCoverIndex}
    (pol : ThetaPolarization s) (ret : IdempotentImageRetraction s) : MilneData s where
  pol := pol.thetaClass
  nondegenerate := pol.nondegenerate
  positive := pol.positive
  inc := ret.inc
  proj := ret.proj
  incMon := ret.incMon
  scale := ret.denominator
  scalePositive := ret.denominatorPositive
  retract := ret.retract

set_option maxHeartbeats 400000 in
/-- The coordinate comparison travels with the retraction used by the Milne adapter.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem MilneData.ofPaper_marked {s : PrintedCoverIndex}
    (pol : ThetaPolarization s) (ret : IdempotentImageRetraction s) :
    MarkedIdempotentRetraction s (MilneData.ofPaper pol ret) ret.numerator :=
  ret.coordinate

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The symplectic centralizer of the printed deck action for a given class `thetaClass` on the
complex first cohomology of the printed Jacobian. At the canonical theta class it is the paper's
`U(ℂ)`; here the class is an argument.
Source: G34 v1.5, §4.2, Proposition 4.6, Steps 1–2 (checked against source). -/
@[expose] public def paperU (s : PrintedCoverIndex) (thetaClass : HQ (MarkedOccurrenceData.jac s).X 2) :
    Set (Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)) :=
  {u | IsUnit u ∧
    (∀ g : PrintedReflectionGroup,
      let cover := markedPrintedGeometricPrymFamily.cover s
      let deck := curveJacobianAlgebraicDeck cover.C cover.holomorphic_action g
      u ∘ₗ (homPullback deck.hom 1).baseChange ℂ =
        (homPullback deck.hom 1).baseChange ℂ ∘ₗ u) ∧
    exteriorPower.map 2 u (HodgeBlocks.complexifyWedge 2 (polarizationVec
      (torusCohomology_cupProductOf (MarkedOccurrenceData.jac s).X) thetaClass)) =
    HodgeBlocks.complexifyWedge 2 (polarizationVec
      (torusCohomology_cupProductOf (MarkedOccurrenceData.jac s).X) thetaClass)}

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Milne's group for a polarization equal to the given class lies in `paperU` for that class.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem milne_mem_paperU (s : PrintedCoverIndex) (a : MilneData s)
    (thetaClass : HQ (MarkedOccurrenceData.jac s).X 2)
    (hcanonical : CanonicalPolarization s a thetaClass)
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X a.pol) :
    u ∈ paperU s thetaClass := by
  refine ⟨hu.1, ?_, ?_⟩
  · intro g
    let cover := markedPrintedGeometricPrymFamily.cover s
    let deck := curveJacobianAlgebraicDeck cover.C cover.holomorphic_action g
    exact hu.2.1 deck.hom deck.isMonHom
  · have heq : a.pol = thetaClass := hcanonical
    rw [← heq]
    exact hu.2.2

/-- Each frame vector lies in the eigenspace sum with the signed index excluded. -/
example (frame : SignedFrame) (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    (i : Fin (m₀ s j)) :
    frame.vectors s j i ∈ (show Submodule ℂ (ℂ ⊗[ℚ] HQ (Q₀ s j).X 1) from
      ⨆ t : {t : (ZMod (order(j)))ˣ // t.val ≠
          (if 0 ≤ expansion.weight (row(j)).val then -1 else 1)},
        (frame.action s j).eigenspace (frame.root j ^ (t.val.val).val)) :=
  (frame.basis s j i).property

/-- With no factors the rational external product is the unit class. -/
example (Q : Fin 0 → AbelianQuotient.Variety) (p : Fin 0 → ℕ) (a : ∀ j, HQ (Q j).X (p j)) :
    rationalExternal Q p a =
      HQ.castEquiv (orderedProductVariety Q).X (Fin.sum_univ_zero p).symm
        (unitClass (orderedProductVariety Q).X) := rfl

/-- The complexified dual lies in the complexified algebraic span. -/
example {frame : SignedFrame} (y : SchoenDual frame) (s : PrintedCoverIndex) :
    y.value s ∈ (algebraicCycleClassSpan (B s).X (d s - k s)).baseChange ℂ :=
  Submodule.tmul_mem_baseChange_of_mem 1 (y.algebraic s)

/-- The coupled class of the zero head class is zero. -/
example (frame : SignedFrame) (s : PrintedCoverIndex) (hc : 2 * 4 + 2 * k s = 2 * (4 + k s)) :
    coupled frame s hc 0 = 0 := by
  simp only [coupled, map_zero, LinearMap.zero_apply]
  exact map_zero _

/-- The derived dual has the supplied factors and their complexified external product. -/
example {frame : SignedFrame}
    {paperWeil : ∀ s j, Submodule ℚ (HQ (Q₀ s j).X (rank s (row(j))))}
    (y : SchoenFactors paperWeil) (hWeil : SchoenWeilComparison frame paperWeil)
    (s : PrintedCoverIndex) :
    (y.toSchoenDual hWeil).value s = (1 : ℂ) ⊗ₜ[ℚ] HQ.castEquiv (B s).X (y.degree s)
      (rationalExternal (Q₀ s) (fun j => rank s (row(j))) (y.factor s)) := rfl

/-- The adapter's polarization comparison holds for the supplied class and fails for any other. -/
example (s : PrintedCoverIndex) (pol : ThetaPolarization s) (ret : IdempotentImageRetraction s)
    (θ : HQ (MarkedOccurrenceData.jac s).X 2) (hθ : θ ≠ pol.thetaClass) :
    CanonicalPolarization s (MilneData.ofPaper pol ret) pol.thetaClass ∧
      ¬ CanonicalPolarization s (MilneData.ofPaper pol ret) θ :=
  ⟨rfl, fun h => hθ h.symm⟩

/-- The derived Milne data use the supplied class, maps and denominator. -/
example (s : PrintedCoverIndex) (pol : ThetaPolarization s) (ret : IdempotentImageRetraction s) :
    (MilneData.ofPaper pol ret).pol = pol.thetaClass ∧ (MilneData.ofPaper pol ret).proj = ret.proj ∧
      (MilneData.ofPaper pol ret).scale = ret.denominator :=
  ⟨rfl, rfl, rfl⟩

/-- The retraction comparison holds for the supplied numerators of the derived Milne data. -/
example (s : PrintedCoverIndex) (pol : ThetaPolarization s) (ret : IdempotentImageRetraction s) :
    MarkedIdempotentRetraction s (MilneData.ofPaper pol ret) ret.numerator :=
  MilneData.ofPaper_marked pol ret

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The identity lies in the centralizer for every class. -/
example (s : PrintedCoverIndex) (θ : HQ (MarkedOccurrenceData.jac s).X 2) :
    (1 : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)) ∈ paperU s θ := by
  refine ⟨isUnit_one, fun g => (LinearMap.id_comp _).trans (LinearMap.comp_id _).symm, ?_⟩
  exact LinearMap.congr_fun (exteriorPower.map_id (n := 2)) _

end Prop46

local notation "J(" s ")" => MarkedOccurrenceData.jac s
local notation "R" => (markedOrderedComplementCount + 1)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Obtain the same-product cross membership from Step 1 fixedness and Step 2 realization.
Source: G34 v1.5, §4.2, Proposition 4.6, Steps 1–2 (checked against source). -/
public theorem g34_actual_cross_mem_of_fixed_realization
    (frame : Prop46.SignedFrame)
    (milne : ∀ s, Prop46.MilneData s)
    (lift : ∀ s, (ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)) →
      ⋀[ℂ]^(2 * (4 + k s)) (Fin R → ℂ ⊗[ℚ] HQ (J(s)).X 1))
    (hfixed : ∀ s (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)),
      x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8 →
      ∀ u ∈ g32p_lefschetz (J(s)).X (milne s).pol,
        exteriorPower.map (2 * (4 + k s)) (g32p_diag (J(s)).X u R) (lift s x) = lift s x)
    (hrealize : ∀ s (hc : 2 * 4 + 2 * k s = 2 * (4 + k s))
      (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)),
      x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8 →
      (homPullback (milne s).proj (2 * (4 + k s))).baseChange ℂ (Prop46.coupled frame s hc x) =
        g32p_powerClass (J(s)).X R (2 * (4 + k s)) (lift s x)) :
    ∀ s (hc : 2 * 4 + 2 * k s = 2 * (4 + k s)),
      ∀ x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8,
        Prop46.coupled frame s hc x ∈
          (algebraicCycleClassSpan (Prop46.coupledProduct s).X (4 + k s)).baseChange ℂ := by
  intro s hc x hx
  let a := milne s
  exact @milne_algebraic_on_retract (J(s)) (Prop46.coupledProduct s)
    a.pol a.nondegenerate a.positive R (4 + k s) a.inc a.proj a.incMon
    a.scale a.scalePositive a.retract (Prop46.coupled frame s hc x) (lift s x)
    (hfixed s x hx) (hrealize s hc x hx)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Implication from the paper's signed frame, rational dual, nonzero pairing,
and the fixed ambient realization to the Corollary 4.7 supply.

Source: G34 v1.5, §4.2, Corollary 4.7 and Proposition 4.6, Steps 1–3
(checked against source). -/
public theorem g34_actual_Cor47_of_premises
    (frame : Prop46.SignedFrame)
    (y : Prop46.SchoenDual frame)
    (milne : ∀ s, Prop46.MilneData s)
    (lift : ∀ s, (ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)) →
      ⋀[ℂ]^(2 * (4 + k s)) (Fin R → ℂ ⊗[ℚ] HQ (J(s)).X 1))
    (hpair : ∀ s (hv : 2 * k s + 2 * (d s - k s) = 2 * d s),
      (cupProductOf (B s).X).cupC hv (z s (frame.vectors s)) (y.value s) ≠ 0)
    (hfixed : ∀ s (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)),
      x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8 →
      ∀ u ∈ g32p_lefschetz (J(s)).X (milne s).pol,
        exteriorPower.map (2 * (4 + k s)) (g32p_diag (J(s)).X u R) (lift s x) = lift s x)
    (hrealize : ∀ s (hc : 2 * 4 + 2 * k s = 2 * (4 + k s))
      (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)),
      x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8 →
      (homPullback (milne s).proj (2 * (4 + k s))).baseChange ℂ (Prop46.coupled frame s hc x) =
        g32p_powerClass (J(s)).X R (2 * (4 + k s)) (lift s x)) :
    g34s_Prop46 P₀ := by
  refine @g34_prop46_of_ordered_complement markedOrderedComplementCount
    Q₀ m₀ g34_actual_prop46_total g34_actual_prop46_degrees.2 frame.vectors
    B d k (fun s => z s (frame.vectors s))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl)
    y.value (fun s => Submodule.tmul_mem_baseChange_of_mem 1 (y.algebraic s)) hpair ?_
  exact g34_actual_cross_mem_of_fixed_realization frame milne lift hfixed hrealize

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The exterior lift on the printed Jacobian power used in both paper steps.
Source: G34 v1.5, §4.2, Proposition 4.6, Steps 1–2 (checked against source). -/
public abbrev AmbientLift :=
  ∀ s, (ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)) →
    ⋀[ℂ]^(2 * (4 + k s)) (Fin R → ℂ ⊗[ℚ] HQ (J(s)).X 1)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Realize the pullback of the coupled class by the cup image of the chosen lift.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (checked against source). -/
@[expose] public def CrossRealization (frame : SignedFrame) (milne : ∀ s, MilneData s)
    (lift : AmbientLift) : Prop :=
  ∀ s (hc : 2 * 4 + 2 * k s = 2 * (4 + k s))
    (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)),
    x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8 →
    (homPullback (milne s).proj (2 * (4 + k s))).baseChange ℂ (coupled frame s hc x) =
      g32p_powerClass (J(s)).X R (2 * (4 + k s)) (lift s x)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Fixedness under the paper centralizer at one ambient exterior vector.
Source: G34 v1.5, §4.2, Proposition 4.6, Steps 1–2 (checked against source). -/
@[expose] public def UFixedAt (s : PrintedCoverIndex) (thetaClass : HQ (J(s)).X 2)
    (n : ℕ) (v : ⋀[ℂ]^n (Fin R → ℂ ⊗[ℚ] HQ (J(s)).X 1)) : Prop :=
  ∀ u ∈ paperU s thetaClass, exteriorPower.map n (g32p_diag (J(s)).X u R) v = v

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The paper's Step 1 on the exterior lift of the pulled-back correspondence.
Source: G34 v1.5, §4.2, Proposition 4.6, Steps 1–2 (checked against source). -/
@[expose] public def UFixedness (thetaClass : ∀ s, HQ (J(s)).X 2) (lift : AmbientLift) : Prop :=
  ∀ s (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)),
    x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8 →
    UFixedAt s (thetaClass s) (2 * (4 + k s)) (lift s x)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Restrict fixedness of an ambient vector to the group used by Milne.
Source: G34 v1.5, §4.2, Proposition 4.6, Steps 1–2 (checked against source). -/
public theorem milne_fixed_of_UFixedAt
    (s : PrintedCoverIndex) (a : MilneData s) (thetaClass : HQ (J(s)).X 2)
    (hcanonical : CanonicalPolarization s a thetaClass)
    (n : ℕ) (v : ⋀[ℂ]^n (Fin R → ℂ ⊗[ℚ] HQ (J(s)).X 1))
    (hfixed : UFixedAt s thetaClass n v) :
    ∀ u ∈ g32p_lefschetz (J(s)).X a.pol,
      exteriorPower.map n (g32p_diag (J(s)).X u R) v = v := by
  intro u hu
  exact hfixed u (milne_mem_paperU s a thetaClass hcanonical u hu)

/-- The zero lift is an ambient lift. -/
example : AmbientLift := fun _ _ => 0

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The zero exterior vector is fixed by the centralizer. -/
example (s : PrintedCoverIndex) (θ : HQ (J(s)).X 2) (n : ℕ) :
    UFixedAt s θ n 0 := fun u _ => map_zero _

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The zero lift satisfies the fixedness contract for every class. -/
example (θ : ∀ s, HQ (J(s)).X 2) : UFixedness θ (fun _ _ => 0) :=
  fun _ _ _ _ _ => map_zero _

end Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Implication from the paper-facing contracts to the Corollary 4.7 supply: the individually
algebraic Schoen factors with the rational Weil-space comparison, a supplied polarization, the
idempotent-image retraction, `U`-fixedness of the ambient lift for the supplied class (`hU`, the unfolded
`Prop46.UFixedness`) and the cup-image realization (`hreal`, the unfolded
`Prop46.CrossRealization`). The Milne inputs are derived from these contracts. The supplied
class and numerators are not compared with the canonical theta class or the paper's marked
idempotents; the proof does not need those comparisons.

Source: G34 v1.5, §4.2, Corollary 4.7 and Proposition 4.6, Steps 1–3 (checked against source). -/
public theorem g34_actual_Cor47_of_paper_premises
    (frame : Prop46.SignedFrame)
    (paperWeil : ∀ s j, Submodule ℚ (HQ (Q₀ s j).X (rank s (row(j)))))
    (hWeil : Prop46.SchoenWeilComparison frame paperWeil)
    (factors : Prop46.SchoenFactors paperWeil)
    (pol : ∀ s, Prop46.ThetaPolarization s)
    (ret : ∀ s, Prop46.IdempotentImageRetraction s)
    (lift : ∀ s, (ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)) →
      ⋀[ℂ]^(2 * (4 + k s)) (Fin R → ℂ ⊗[ℚ] HQ (J(s)).X 1))
    (hpair : Prop46.PairingContract frame (factors.toSchoenDual hWeil))
    (hU : ∀ s (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)),
      x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8 →
      ∀ u ∈ Prop46.paperU s (pol s).thetaClass,
        exteriorPower.map (2 * (4 + k s)) (g32p_diag (J(s)).X u R) (lift s x) = lift s x)
    (hreal : ∀ s (hc : 2 * 4 + 2 * k s = 2 * (4 + k s))
      (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)),
      x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8 →
      (homPullback (Prop46.MilneData.ofPaper (pol s) (ret s)).proj (2 * (4 + k s))).baseChange ℂ
          (Prop46.coupled frame s hc x) =
        g32p_powerClass (J(s)).X R (2 * (4 + k s)) (lift s x)) :
    g34s_Prop46 P₀ := by
  refine g34_actual_Cor47_of_premises frame (factors.toSchoenDual hWeil)
    (fun s => Prop46.MilneData.ofPaper (pol s) (ret s)) lift hpair ?_ hreal
  intro s x hx u hu
  exact hU s x hx u (Prop46.milne_mem_paperU s (Prop46.MilneData.ofPaper (pol s) (ret s))
    (pol s).thetaClass rfl u hu)

#print axioms g34_actual_Cor47_of_paper_premises
#print axioms Prop46.SchoenFactors.toSchoenDual
#print axioms Prop46.MilneData.ofPaper_marked
#print axioms Prop46.milne_mem_paperU
#print axioms Prop46.milne_fixed_of_UFixedAt
#print axioms Prop46.SchoenWeilComparison.unique
#print axioms g34_actual_cross_mem_of_fixed_realization
#print axioms g34_actual_Cor47_of_premises

end HodgeLean.Foundations.Program.G34Native
