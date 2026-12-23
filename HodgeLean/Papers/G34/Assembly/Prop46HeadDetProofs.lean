module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46HeadStable
public import HodgeLean.Papers.G34.Assembly.Prop46MilneForm
public import HodgeLean.Papers.G34.Assembly.Prop46HeadPullback
public import HodgeLean.Foundations.Library.Representation.MultiplicityDeterminantEval
public import HodgeLean.Foundations.Library.Representation.SupplierSimpleEndomorphisms
public import HodgeLean.Foundations.Program.G34Native.PrintedQuadraticScalars
public import HodgeLean.Foundations.Program.G34Native.PrintedConjugateConstituent
public import HodgeLean.Foundations.Program.G34Native.CurveFactorRestrictionAction
public import HodgeLean.Foundations.Library.Representation.IsotypicRestrictionEval

/-! # Proofs for the head determinant (h46 unit HF-4.7c)

The proofs of `Prop46.head_det` and `Prop46.head_eval`. Route. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34

namespace Prop46.HeadDetProofs

set_option maxHeartbeats 400000 in
/-- Orientation of HF-4.7c. On a simple `τ` whose character is the complex conjugate of the printed character, the
quadratic element `z⁻¹ − z` of the centre acts by `i√3`: the central word `z` acts by the
conjugate scalar of its printed value (Schur), and on the printed constituent `z − z⁻¹ = i√3`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §3, Lemma 3.3 (checked against source);
Serre, *Linear representations of finite groups* (1977), §2.2 (citation not checked against the text);
`supplier_simple_intertwining_scalar`, `printedQuadratic_scalar`. -/
public theorem conj_quadratic_scalar (τ : FDRep ℂ PrintedReflectionGroup) [Simple τ]
    (hchar : ∀ g, τ.character g = star ((FDRep.of printedRepresentation).character g)) :
    τ.ρ printedQuadraticScalar⁻¹ - τ.ρ printedQuadraticScalar =
      HodgeBlocks.WeilAction.omegaC 3 • LinearMap.id := by
  have hcen : ∀ c : PrintedReflectionGroup, (∀ g, c * g = g * c) →
      ∃ t : ℂ, τ.ρ c = t • LinearMap.id := by
    intro c hc
    obtain ⟨t, ht⟩ := supplier_simple_intertwining_scalar τ
      (⟨τ.ρ c, fun g => by
        rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, hc]⟩ :
        Representation.IntertwiningMap τ.ρ τ.ρ)
    refine ⟨t, LinearMap.ext fun v => ?_⟩
    have h := congrArg (fun ψ : Representation.IntertwiningMap τ.ρ τ.ρ => ψ v) ht
    exact h
  obtain ⟨a, ha⟩ := hcen printedQuadraticScalar printedQuadraticScalar_central
  obtain ⟨b, hb⟩ := hcen printedQuadraticScalar⁻¹ fun g =>
    (show Commute printedQuadraticScalar g from printedQuadraticScalar_central g).inv_left.eq
  have htr : ∀ g, LinearMap.trace ℂ τ (τ.ρ g) =
      star (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation g)) := fun g => hchar g
  have h1 := htr 1
  rw [τ.ρ.map_one, printedRepresentation.map_one, LinearMap.trace_one, LinearMap.trace_one,
    Module.finrank_fin_fun, Nat.cast_ofNat, star_ofNat] at h1
  have hA := htr printedQuadraticScalar
  rw [ha, map_smul, LinearMap.trace_id, smul_eq_mul, h1] at hA
  have hB := htr printedQuadraticScalar⁻¹
  rw [hb, map_smul, LinearMap.trace_id, smul_eq_mul, h1] at hB
  have hP : printedRepresentation printedQuadraticScalar -
      printedRepresentation printedQuadraticScalar⁻¹ =
        HodgeBlocks.WeilAction.omegaC 3 • LinearMap.id :=
    (printedQuadraticCoefficient_representation printedRepresentation).symm.trans
      printedQuadratic_scalar
  have hP' := congrArg (LinearMap.trace ℂ (Fin 6 → ℂ)) hP
  rw [map_sub, map_smul, LinearMap.trace_id, Module.finrank_fin_fun, smul_eq_mul,
    Nat.cast_ofNat] at hP'
  have hS : star (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation printedQuadraticScalar)) -
      star (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation printedQuadraticScalar⁻¹)) =
        star (HodgeBlocks.WeilAction.omegaC 3) * 6 := by
    rw [← star_sub, hP', star_mul', star_ofNat]
  have hc := printedQuadratic_scalar_conjugate
  rw [ha, hb, ← sub_smul]
  congr 1
  linear_combination (1 / 6 : ℂ) * hB - (1 / 6 : ℂ) * hA - (1 / 6 : ℂ) * hS - hc

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The group-ring sums of the deck representation on `ℂ ⊗ H¹(J(s))` are base changes of the
rational group-ring actions `CurveFactorRestriction.groupRingH1`.
Source: `curveJacobian_algebraicDeck_pullback`, `LinearMap.baseChangeHom`. -/
public theorem groupRing_baseChange (s : PrintedCoverIndex) (a : PrintedReflectionGroup → ℤ) :
    (∑ g, ((a g⁻¹ : ℤ) : ℂ) • markedJacobianRep s g) =
      (CurveFactorRestriction.groupRingH1 (markedPrintedGeometricPrymFamily.cover s) a).baseChange ℂ := by
  have h : (CurveFactorRestriction.groupRingH1 (markedPrintedGeometricPrymFamily.cover s) a).baseChange ℂ =
      LinearMap.baseChangeHom ℚ ℂ _ _
        (CurveFactorRestriction.groupRingH1 (markedPrintedGeometricPrymFamily.cover s) a) := rfl
  rw [h, CurveFactorRestriction.groupRingH1, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_zsmul, LinearMap.baseChangeHom_apply, Int.cast_smul_eq_zsmul]
  exact congrArg (fun F => a g⁻¹ • F)
    (congrArg (LinearMap.baseChange ℂ) (curveJacobian_algebraicDeck_pullback _ _ g))

set_option maxHeartbeats 400000 in
/-- A rational natural multiple of the identity stays one after base change. -/
public theorem baseChange_nsmul_id {M : Type} [AddCommGroup M] [Module ℚ M] (k : ℕ) :
    (k • (LinearMap.id : M →ₗ[ℚ] M)).baseChange ℂ = (k : ℂ) • LinearMap.id := by
  rw [show (k • (LinearMap.id : M →ₗ[ℚ] M)).baseChange ℂ =
      LinearMap.baseChangeHom ℚ ℂ M M (k • LinearMap.id) from rfl, map_nsmul,
    LinearMap.baseChangeHom_apply, LinearMap.baseChange_id, Nat.cast_smul_eq_nsmul]

set_option maxHeartbeats 400000 in
/-- **Family form of the head evaluation.** For a geometric Prym family `F`, a fibre `s` and any
linear map `i` from `H¹` of the cover's Jacobian to `H¹` of the fibre that restricts period
characters to the factor lattice, and a representation `ρ` on `ℂ ⊗ H¹(J)` whose group-ring sums of
`e*`, `q*` are the complexified `CurveFactorRestriction.groupRingH1`: if `q*` acts on a simple `τ`
by `omegaC 3`, `e*` has rank one on `τ` and every other simple constituent is killed by `e*` or has
a `q*`-scalar `≠ omegaC 3`, then some `x ∈ τ` makes `φ ↦ i_ℂ (φ x)` injective on `Hom_G(τ, ρ)` with
image `W.Vs` of the fibre. Stated for a variable family, so the fibre `F.toPrymFamily.fiber s` and
the factor fibre `(F.factor s).fiber (F.cover s)` are identified by unfolding `toPrymFamily` only.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source, TeX
lines 300-304); Serre, *Linear representations of finite groups* (1977), §2.6 (citation not checked
against the text); `exists_eval_restrict_eigenspace'`, `CurveFactorRestriction.restrict_projector`,
`CurveFactorRestriction.groupRing_eq_extend`, `CurveFactorRestriction.restrict_extend`,
`CurveFactorRestriction.restrict_quadratic`. -/
public theorem family_head_eval {G : Type} [Group G] [Fintype G]
    {matrix : G →* Matrix (Fin 6) (Fin 6) ℂ} (F : GeometricPrymFamily G matrix) (s : F.S)
    [FiniteDimensional ℂ (ℂ ⊗[ℚ] HQ (curveJacobian (F.cover s).C).X 1)]
    (i : HQ (curveJacobian (F.cover s).C).X 1 →ₗ[ℚ] HQ (F.toPrymFamily.fiber s).X 1)
    (hi : ∀ (χ : HQ (curveJacobian (F.cover s).C).X 1) (x : (F.factor s).lattice (F.cover s)),
      (F.factor s).h1 (F.cover s) (i χ) x =
        curveJacobian_h1 (F.cover s).C χ (x : b3_periodLattice ℂ (F.cover s).C))
    (ρ : Representation ℂ G (ℂ ⊗[ℚ] HQ (curveJacobian (F.cover s).C).X 1))
    (τ : FDRep ℂ G) [Simple τ] (a q : G → ℤ)
    (ha : (F.factor s).coefficient = a) (hq : (F.factor s).quadratic_coefficient = q)
    (hE : (∑ g, ((a g⁻¹ : ℤ) : ℂ) • ρ g) =
      (CurveFactorRestriction.groupRingH1 (F.cover s) a).baseChange ℂ)
    (hK : (∑ g, ((q g⁻¹ : ℤ) : ℂ) • ρ g) =
      (CurveFactorRestriction.groupRingH1 (F.cover s) q).baseChange ℂ)
    (hτκ : (∑ g, ((q g⁻¹ : ℤ) : ℂ) • τ.ρ g) = HodgeBlocks.WeilAction.omegaC 3 • LinearMap.id)
    (hτε : Module.finrank ℂ (LinearMap.range (∑ g, ((a g⁻¹ : ℤ) : ℂ) • τ.ρ g)) = 1)
    (hother : ∀ σ : FDRep ℂ G, Simple σ → ¬ Nonempty (σ ≅ τ) →
      (∑ g, ((a g⁻¹ : ℤ) : ℂ) • σ.ρ g) = 0 ∨
        ∃ t : ℂ, t ≠ HodgeBlocks.WeilAction.omegaC 3 ∧
          (∑ g, ((q g⁻¹ : ℤ) : ℂ) • σ.ρ g) = t • LinearMap.id) :
    ∃ x : τ, Function.Injective (fun φ : rfd_mult τ ρ => i.baseChange ℂ (φ.1 x)) ∧
      ∀ y, y ∈ (F.toPrymFamily.fiber s).W.Vs ↔
        ∃ φ : rfd_mult τ ρ, i.baseChange ℂ (φ.1 x) = y := by
  subst ha hq
  obtain ⟨x, hinj, hr⟩ := exists_eval_restrict_eigenspace' ρ τ i
    (CurveFactorRestriction.extendH1 (F.cover s) (F.factor s)) (F.toPrymFamily.fiber s).W.J
    (CurveFactorRestriction.groupRingH1 (F.cover s) (F.factor s).coefficient)
    (CurveFactorRestriction.groupRingH1 (F.cover s) (F.factor s).quadratic_coefficient)
    (fun g => (((F.factor s).coefficient g⁻¹ : ℤ) : ℂ))
    (fun g => (((F.factor s).quadratic_coefficient g⁻¹ : ℤ) : ℂ))
    (F.factor s).denominator (HodgeBlocks.WeilAction.omegaC 3) (F.factor s).denominator_ne_zero
    hE hK (CurveFactorRestriction.restrict_projector i hi)
    (CurveFactorRestriction.groupRing_eq_extend i hi)
    (CurveFactorRestriction.restrict_extend i hi)
    (CurveFactorRestriction.restrict_quadratic i hi) hτκ hτε hother
  exact ⟨x, hinj, hr⟩

end Prop46.HeadDetProofs

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Proof of `Prop46.head_eval` (the `u`-independent step of HF-4.7c, through
`HeadDetProofs.family_head_eval`). Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step
2 (checked against source, TeX lines 300-304); Serre, *Linear representations of finite groups*
(1977), §2.6 (citation not checked against the text). -/
public theorem head_eval_aux (s : PrintedCoverIndex) (τ : FDRep ℂ PrintedReflectionGroup)
    [Simple τ]
    (hchar : ∀ g, τ.character g = star ((FDRep.of printedRepresentation).character g)) :
    ∃ x : τ,
      Function.Injective (fun φ : rfd_mult τ (markedJacobianRep s) =>
        (homPullback (milneHeadInc s).hom 1).baseChange ℂ (φ.1 x)) ∧
      ∀ y, y ∈ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).W.Vs ↔
        ∃ φ : rfd_mult τ (markedJacobianRep s),
          (homPullback (milneHeadInc s).hom 1).baseChange ℂ (φ.1 x) = y :=
  HeadDetProofs.family_head_eval markedPrintedGeometricPrymFamily s
    (homPullback (milneHeadInc s).hom 1)
    (fun χ x => DFunLike.congr_fun (milneHead_h1_pullback s χ) x) (markedJacobianRep s) τ
    printedPrimitiveCoefficient printedQuadraticCoefficient rfl rfl
    (HeadDetProofs.groupRing_baseChange s printedPrimitiveCoefficient)
    (HeadDetProofs.groupRing_baseChange s printedQuadraticCoefficient)
    ((PrintedConjugateConstituent.quadratic_inverse_representation τ.ρ).trans
      (HeadDetProofs.conj_quadratic_scalar τ hchar))
    (PrintedConjugateConstituent.primitive_rank τ hchar)
    (PrintedConjugateConstituent.other_constituent τ hchar)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Proof of `Prop46.head_det`. Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 1
and Step 2 (checked against source, TeX lines 298 and 304). -/
public theorem head_det_aux (s : PrintedCoverIndex) :
    ∀ (u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
      (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol)
      (τ : FDRep ℂ PrintedReflectionGroup), Simple τ →
      (∀ g, τ.character g = star ((FDRep.of printedRepresentation).character g)) →
      LinearMap.det ((HeadStable.headAct s u).restrict (HeadStable.headAct_stable s hu)) =
        rfd_det τ (markedJacobianRep s) u ((milneForm_spec s).2.2 u hu).1 := by
  intro u hu τ _hτ _hchar
  -- `i^*`, the degree-one pullback along the pinned head inclusion (HF-4.7a, HF-4.7b).
  let π : ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1 →ₗ[ℂ]
      ℂ ⊗[ℚ] HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).X 1 :=
    (homPullback (milneHeadInc s).hom 1).baseChange ℂ
  -- HF-4.1(c): `i^* ∘ u = act u 0 ∘ i^*`.
  have hπ : π ∘ₗ u = HeadStable.headAct s u ∘ₗ π :=
    MarkedCoupledTail.factorAction_inc_intertwine (markedMilneData s).pol
      (MilneAction.factorInc s 0) (MilneAction.factorProjHom s 0) (milneScale s)
      (milneScale_pos s) (MilneAction.factor_retract s 0) hu
  -- For some `x ∈ τ`, `φ ↦ i^* (φ x)` is an isomorphism of `Hom_G(τ, ℂ ⊗ H¹(J))` onto `W.Vs`
  -- (`exists_eval_restrict_eigenspace`).
  obtain ⟨x, hinj, hrange⟩ : ∃ x : τ,
      Function.Injective (fun φ : rfd_mult τ (markedJacobianRep s) => π (φ.1 x)) ∧
      ∀ y, y ∈ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).W.Vs ↔
        ∃ φ : rfd_mult τ (markedJacobianRep s), π (φ.1 x) = y :=
    head_eval_aux s τ _hchar
  exact det_restrict_eq_rfd_det_of_eval (markedJacobianRep s) τ u
    ((milneForm_spec s).2.2 u hu).1 π (HeadStable.headAct s u) hπ _
    (HeadStable.headAct_stable s hu) x hinj hrange

end Prop46

#print axioms Prop46.HeadDetProofs.conj_quadratic_scalar
#print axioms Prop46.HeadDetProofs.groupRing_baseChange
#print axioms Prop46.HeadDetProofs.family_head_eval
#print axioms Prop46.head_eval_aux
#print axioms Prop46.head_det_aux

end HodgeLean.Foundations.Program.G34Native
