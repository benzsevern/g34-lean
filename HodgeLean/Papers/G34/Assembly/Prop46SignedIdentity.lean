module
-- shake: keep-all

public import HodgeLean.Papers.G34.MarkedSignedOccurrenceDegreesDefs
public import HodgeLean.Foundations.Library.Representation.OccurringPositiveCertificate
public import HodgeLean.Foundations.Library.Representation.SupplierZeroRank
public import HodgeLean.Foundations.Library.Curves.JacobianDeckAssignment
public import HodgeLean.Foundations.Library.Curves.JacobianDeckBetti
public import HodgeLean.Foundations.Program.PrymSelectedRealizationCharactersInterfaces
public import HodgeLean.Foundations.RepFoundationsCharacters
public import HodgeLean.Adapters.HodgeFilterLatticeProofs
import HodgeLean.Foundations.Program.G34Native.PrintedCoverMultiplicity
import HodgeLean.Foundations.Program.G34Native.PrintedPairedSelector

/-! # The signed lattice identity on the actual marked Jacobian (HF-4.9)

The port of `occurringPositiveCertificate` to the fixed Brauer expansion
`MarkedSupplierProjectors.expansion` of the printed character and the deck representation `ρ_J s` on
`ℂ ⊗ H¹(J(s); ℚ)`.

* `Prop46SignedIdentity.character_eq_period`: the character of `ρ_J s` equals the character of
  the period representation `markedPeriodFDRep s`. The deck acts on `H¹` by the transpose of the
  inverse lattice action (`curveJacobianRepresentation_model`), whose rational trace is the
  integral trace of `g⁻¹` (`g32x_modelOperator_trace`); an integral character is real, so
  `χ(g⁻¹) = χ(g)`.
* `Prop46SignedIdentity.papersMult_eq_of_character_eq`: subgroup-character multiplicities depend
  only on the character.
* `Prop46.signedIdentity`: the selected nonreal coordinate of the printed constituent `σ` is the
  signed sum, over `MarkedSupplierProjectors.support`, of the supplier vectors `papersA` on the
  constituents of `ρ_J s`. The filter of `supplier_positive_certificate` is replaced by `support`:
  terms with zero weight vanish, terms of order at most two vanish
  (`supplier_real_terms_zero`), and terms of zero reference rank vanish because the rank on
  `ρ_J s` equals the period rank (`rank_eq_reference`, `character_eq_period`).

`ρ_J s` and `ω s` are taken as arguments with the defining equation of `ρ_J s` (`hρ`), so the consumer
applies the result at `Prop46.markedJacobianRep s` and `Prop46.milneForm s` (HF-4.6, HF-4.6a) by
`rfl`. Implication from `supplier_integral_brauer` and `occurringBrauer_sigma_coordinate`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

namespace Prop46SignedIdentity

/-- Subgroup-character multiplicities depend only on the character of the ambient representation.
Source: Serre, Linear Representations of Finite Groups (1977), §2.3, Theorem 4 (citation not checked
against the text); `supplier_inner_eq_hom`. -/
public theorem papersMult_eq_of_character_eq {G : Type} [Group G] (H : Subgroup G) [Fintype H]
    (V W : FDRep ℂ G) (h : ∀ g, V.character g = W.character g) (χ : H →* ℂˣ) :
    papersMult H V χ = papersMult H W χ := by
  have hV := supplier_inner_eq_hom (papersResRep H V) (papersLinRep χ)
  have hW := supplier_inner_eq_hom (papersResRep H W) (papersLinRep χ)
  have hc : (papersResRep H V).character = (papersResRep H W).character := by
    funext x
    exact h x
  rw [hc, hW] at hV
  exact_mod_cast hV.symm

section
attribute [local irreducible] b5_model b2_abelianF b5_periodEquiv

open scoped Manifold ContDiff in
set_option maxHeartbeats 400000 in
/-- The rational trace of the inverse-deck representation on `H¹` of a curve Jacobian is the
integral trace of the inverse lattice action. Source: Birkenhake–Lange, Complex Abelian Varieties,
2nd ed. (2004), §§1.2, 11.4 (citation not checked against the text);
`curveJacobianRepresentation_model`, `g32x_modelOperator_trace`. -/
public theorem curveJacobianRepresentation_trace
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {G : Type} [Group G] [MulAction G C]
    (ha : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C => g • x)) (g : G) :
    LinearMap.trace ℚ (HQ (curveJacobian C).X 1) (curveJacobianRepresentation C ha g) =
      ((LinearMap.trace ℤ (b3_periodLattice ℂ C)
        (b4_latticeAct ℂ (C := C) g⁻¹).toIntLinearMap : ℤ) : ℚ) := by
  letI : Module.Finite ℤ (b3_periodLattice ℂ C) := b3_periodLattice_finite (by simp)
  letI : Module.Free ℤ (b3_periodLattice ℂ C) := b3_periodLattice_free
  have hm : curveJacobianRepresentation C ha g =
      b63g_modelOperator (b3_periodLattice ℂ C) (b3_periodF ℂ C)
        (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C)
        (curveIntersection_riemann C) (b4_latticeAct ℂ (C := C) g⁻¹) :=
    LinearMap.ext (curveJacobianRepresentation_model C ha g)
  rw [hm]
  exact g32x_modelOperator_trace (b3_periodLattice ℂ C) (b3_periodF ℂ C)
    (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C)
    (curveIntersection_riemann C) (b4_latticeAct ℂ (C := C) g⁻¹)

end

set_option maxHeartbeats 400000 in
/-- The period character is the integral trace of the lattice action.
Source: Mathlib `LinearMap.trace_baseChange`; `markedPeriodFDRep`. -/
public theorem period_character (s : PrintedCoverIndex) (g : PrintedReflectionGroup) :
    (markedPeriodFDRep s).character g =
      ((LinearMap.trace ℤ (b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover s).C)
        (b4_latticeAct ℂ (C := (markedPrintedGeometricPrymFamily.cover s).C) g).toIntLinearMap :
          ℤ) : ℂ) := by
  letI : Module.Finite ℤ (b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover s).C) :=
    b3_periodLattice_finite (by simp)
  letI : Module.Free ℤ (b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover s).C) :=
    b3_periodLattice_free
  exact LinearMap.trace_baseChange _ ℂ

set_option maxHeartbeats 400000 in
/-- An integral character takes the same value at `g` and `g⁻¹`.
Source: Serre, Linear Representations of Finite Groups (1977), §2.1, Proposition 1 (iii)
(citation not checked against the text); `period_character`, `rfd_star_character`. -/
public theorem period_character_inv (s : PrintedCoverIndex) (g : PrintedReflectionGroup) :
    (markedPeriodFDRep s).character g⁻¹ = (markedPeriodFDRep s).character g := by
  have key : ∀ n : ℤ, star (n : ℂ) = n := fun n => star_intCast n
  refine (rfd_star_character (markedPeriodFDRep s) g).symm.trans ?_
  rw [period_character s g]
  exact key _

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The character of the deck representation is the rational trace of the inverse-deck
representation `curveJacobianRepresentation`.
Source: `curveJacobian_algebraicDeck_pullback`, Mathlib `LinearMap.trace_baseChange`. -/
public theorem deck_character (s : PrintedCoverIndex)
    (ρ : Representation ℂ PrintedReflectionGroup (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (hρ : ∀ g, ρ g = (homPullback (curveJacobianAlgebraicDeck
      (markedPrintedGeometricPrymFamily.cover s).C
      (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g).hom 1).baseChange ℂ)
    (g : PrintedReflectionGroup) :
    (FDRep.of ρ).character g = algebraMap ℚ ℂ (LinearMap.trace ℚ
      (HQ (curveJacobian (markedPrintedGeometricPrymFamily.cover s).C).X 1)
      (curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
        (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g)) := by
  letI : Module.Finite ℚ (HQ (curveJacobian (markedPrintedGeometricPrymFamily.cover s).C).X 1) :=
    (torusCohomology_cupProductOf (curveJacobian (markedPrintedGeometricPrymFamily.cover s).C).X).finite
  have hρ' : ρ g = (curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
      (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g).baseChange ℂ :=
    (hρ g).trans (congrArg (LinearMap.baseChange ℂ)
      (curveJacobian_algebraicDeck_pullback _ _ g))
  change LinearMap.trace ℂ _ (ρ g) = _
  rw [hρ']
  exact LinearMap.trace_baseChange _ ℂ

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The deck representation on `ℂ ⊗ H¹(J(s); ℚ)` has the character of the period representation.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (`G` acting on `H¹(J(C))`)
(citation not checked against the text); Birkenhake–Lange, Complex Abelian Varieties, 2nd ed.
(2004), §11.4 (citation not checked against the text); `curveJacobianRepresentation_trace`,
`period_character`, `rfd_star_character`. -/
public theorem character_eq_period (s : PrintedCoverIndex)
    (ρ : Representation ℂ PrintedReflectionGroup (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (hρ : ∀ g, ρ g = (homPullback (curveJacobianAlgebraicDeck
      (markedPrintedGeometricPrymFamily.cover s).C
      (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g).hom 1).baseChange ℂ)
    (g : PrintedReflectionGroup) :
    (FDRep.of ρ).character g = (markedPeriodFDRep s).character g := by
  have h1 := deck_character s ρ hρ g
  have h2 := curveJacobianRepresentation_trace (markedPrintedGeometricPrymFamily.cover s).C
    (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g
  have h3 := period_character s g⁻¹
  have h4 := period_character_inv s g
  refine h1.trans ((congrArg (algebraMap ℚ ℂ) h2).trans ?_)
  refine Eq.trans ?_ (h3.symm.trans h4)
  simp only [eq_ratCast, Rat.cast_intCast]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The subgroup-character multiplicities of the deck representation on `ℂ ⊗ H¹(J(s); ℚ)` are the
marked period ranks.
Source: `character_eq_period`, `papersMult_eq_of_character_eq`, `MarkedSupplierProjectors.rank`. -/
public theorem papersMult_eq_rank (s : PrintedCoverIndex)
    (ρ : Representation ℂ PrintedReflectionGroup (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (hρ : ∀ g, ρ g = (homPullback (curveJacobianAlgebraicDeck
      (markedPrintedGeometricPrymFamily.cover s).C
      (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g).hom 1).baseChange ℂ)
    (b : Fin expansion.size) :
    papersMult (expansion.subgroup b) (FDRep.of ρ) (expansion.character b) = rank s b := by
  letI : Fintype (expansion.subgroup b) := Fintype.ofFinite _
  exact papersMult_eq_of_character_eq (expansion.subgroup b) (FDRep.of ρ) (markedPeriodFDRep s)
    (character_eq_period s ρ hρ) (expansion.character b)

/-- Intertwining multiplicities of a fixed representation depend only on the character of the
target. Source: Serre, Linear Representations of Finite Groups (1977), §2.3, Theorem 4 (citation not
checked against the text); `rfd_finrank_intertwiningMap`. -/
public theorem intertwining_finrank_eq_of_trace_eq {G V W : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : FDRep ℂ G) (ρ : Representation ℂ G V) (π : Representation ℂ G W)
    (h : ∀ g, LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ W (π g)) :
    Module.finrank ℂ (Representation.IntertwiningMap τ.ρ ρ) =
      Module.finrank ℂ (Representation.IntertwiningMap τ.ρ π) := by
  rw [← Nat.cast_inj (R := ℂ), rfd_finrank_intertwiningMap, rfd_finrank_intertwiningMap]
  exact congrArg _ (Finset.sum_congr rfl fun g _ => by rw [h g])

private theorem printed_period_multiplicity (t : PrintedCoverIndex) :
    Module.finrank ℂ (rfd_mult (FDRep.of printedRepresentation) (markedPeriodFDRep t).ρ) =
      Module.finrank ℂ (b4_HomG printedRepresentation
        (fun g ↦ b4_cplxAct ℂ (C := (markedPrintedCover t).C) g) ⊤) := by
  apply LinearEquiv.finrank_eq
  exact
    { toFun := fun f ↦ ⟨f.val, fun _ ↦ Submodule.mem_top, fun g v ↦ LinearMap.congr_fun (f.property g) v⟩
      invFun := fun f ↦ ⟨f.val, fun g ↦ LinearMap.ext (f.property.2 g)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The printed reflection constituent occurs in the deck representation on `ℂ ⊗ H¹(J(s); ℚ)`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), Proposition 3.1 (citation not checked against the text);
Chevalley–Weil; `printedCover_top_multiplicity`, `character_eq_period`. -/
public theorem printedIndex_exists (s : PrintedCoverIndex)
    (ρ : Representation ℂ PrintedReflectionGroup (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (hρ : ∀ g, ρ g = (homPullback (curveJacobianAlgebraicDeck
      (markedPrintedGeometricPrymFamily.cover s).C
      (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g).hom 1).baseChange ℂ) :
    ∃ σ : OccurringCharacterIndex ρ, σ.val.val = (FDRep.of printedRepresentation).character := by
  let σr := FDRep.of printedRepresentation
  have hσ : Simple σr := supplier_simple_of_irreducible _ printedRepresentation_irreducible
  letI := hσ
  let i : SimpleCharacterIndex PrintedReflectionGroup := ⟨σr.character, σr, hσ, rfl⟩
  have ht : (simpleCharacterRep PrintedReflectionGroup i).character = σr.character :=
    simpleCharacterRep_character _ i
  obtain ⟨e⟩ := simple_iso_of_character_eq PrintedReflectionGroup _ σr ht
  have h8 : Module.finrank ℂ (rfd_mult σr (markedPeriodFDRep s).ρ) = 8 := by
    rw [printed_period_multiplicity s]
    exact printedCover_top_multiplicity (markedPrintedCover s)
      (markedPrintedGeometricPrymFamily.nielsen s)
  have hc : ∀ g, LinearMap.trace ℂ _ (ρ g) =
      LinearMap.trace ℂ _ ((markedPeriodFDRep s).ρ g) := fun g => character_eq_period s ρ hρ g
  have hp : 0 < Module.finrank ℂ (rfd_mult (simpleCharacterRep PrintedReflectionGroup i) ρ) := by
    rw [(rfd_multEquiv _ ρ).finrank_eq, rfd_finrank_congr e ρ,
      intertwining_finrank_eq_of_trace_eq σr ρ (markedPeriodFDRep s).ρ hc,
      ← (rfd_multEquiv σr _).finrank_eq, h8]
    decide
  exact ⟨⟨i, hp⟩, rfl⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The printed constituent is not self-dual: its character at the scalar `printedQuadraticScalar`
is `6ω`, which is not real.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §2 (the reflection representation is defined over
`ℚ(√−3)` and not over `ℝ`) (citation not checked against the text); `printedRepresentation_scalar`,
`printedOmega_ne_conjugate`. -/
public theorem printedIndex_not_selfDual {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ PrintedReflectionGroup V)
    (ω : LinearMap.BilinForm ℂ V) (hω : ω.Nondegenerate)
    (hωG : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y) (σ : OccurringCharacterIndex ρ)
    (hσ : σ.val.val = (FDRep.of printedRepresentation).character) :
    occurringCharacterConjugate ρ ω hω hωG σ ≠ σ := by
  intro h
  have hv := congrArg (fun j : OccurringCharacterIndex ρ => j.val.val printedQuadraticScalar) h
  change star (σ.val.val printedQuadraticScalar) = σ.val.val printedQuadraticScalar at hv
  rw [hσ] at hv
  have hh : (FDRep.of printedRepresentation).character printedQuadraticScalar =
      skelg34_omega * 6 := by
    change LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation printedQuadraticScalar) = _
    rw [printedRepresentation_scalar, map_smul, LinearMap.trace_id]
    simp only [smul_eq_mul, Module.finrank_pi, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rw [hh, star_mul, star_ofNat, mul_comm (6 : ℂ)] at hv
  exact printedOmega_ne_conjugate ((mul_right_cancel₀ (by norm_num : (6 : ℂ) ≠ 0) hv).symm)

end Prop46SignedIdentity

namespace Prop46

attribute [local instance] Classical.decEq Fintype.ofFinite

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- A Brauer term outside `support` contributes nothing to the identity at `ρ_J s`: its weight is
zero, or its character is real (`supplier_real_terms_zero`), or its rank vanishes
(`supplier_zero_rank_terms_zero` with `papersMult_eq_rank` and `rank_eq_reference`).
Source: G34 v1.5 (weil-qsqrt3-v1.5), Theorem 5.1, proof, "Terms that vanish" and "Terms with
h=0" (citation not checked against the text); `supplier_positive_certificate`. -/
public theorem term_eq_zero (s : PrintedCoverIndex)
    (ρ : Representation ℂ PrintedReflectionGroup (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (hρ : ∀ g, ρ g = (homPullback (curveJacobianAlgebraicDeck
      (markedPrintedGeometricPrymFamily.cover s).C
      (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g).hom 1).baseChange ℂ)
    (ω : LinearMap.BilinForm ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (hω : ω.Nondegenerate) (hωG : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
    (σ : OccurringCharacterIndex ρ)
    (hσ : σ.val.val = (FDRep.of printedRepresentation).character)
    (hs : occurringCharacterConjugate ρ ω hω hωG σ ≠ σ)
    (b : Fin expansion.size) (hb : b ∉ support) :
    expansion.weight b • papersA (occurringPairRep ρ ω hω hωG σ)
      (occurringPairConjugateRep ρ ω hω hωG σ) (occurringQuaternionicRep ρ)
      (expansion.subgroup b) (expansion.character b) = 0 := by
  have hn : ¬ (expansion.weight b ≠ 0 ∧ 3 ≤ orderOf (expansion.character b) ∧
      0 < rank printedCoverBase b) := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
  by_cases hw : expansion.weight b = 0
  · rw [hw]
    exact zero_smul ℤ _
  by_cases hord : 3 ≤ orderOf (expansion.character b)
  · have hr : rank printedCoverBase b = 0 := by
      by_contra h
      exact hn ⟨hw, hord, Nat.pos_of_ne_zero h⟩
    have hm : papersMult (expansion.subgroup b) (FDRep.of ρ) (expansion.character b) = 0 :=
      ((Prop46SignedIdentity.papersMult_eq_rank s ρ hρ b).trans (rank_eq_reference s b)).trans hr
    rw [supplier_zero_rank_terms_zero (occurringPairRep ρ ω hω hωG σ)
      (occurringPairConjugateRep ρ ω hω hωG σ) (occurringQuaternionicRep ρ) _ _ (FDRep.of ρ)
      (fun i => occurringCharacter_subgroup_retraction ρ i.val _)
      (fun i => occurringCharacter_subgroup_retraction ρ
        (occurringCharacterConjugate ρ ω hω hωG i.val) _)
      (fun j => occurringCharacter_subgroup_retraction ρ j.val _) hm]
    exact smul_zero _
  · have hsq : expansion.character b ^ 2 = 1 := by
      have hpos := (supplier_character_order (expansion.subgroup b) (expansion.character b)).1
      have hdvd : orderOf (expansion.character b) ∣ 2 := by
        rcases (show orderOf (expansion.character b) = 1 ∨
            orderOf (expansion.character b) = 2 by omega) with h | h <;> rw [h] <;> norm_num
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd
    have hbar (i : OccurringNonrealIndex ρ ω hω hωG σ) (g : PrintedReflectionGroup) :
        (occurringPairConjugateRep ρ ω hω hωG σ i).character g =
          (occurringPairRep ρ ω hω hωG σ i).character g⁻¹ := by
      change (simpleCharacterRep PrintedReflectionGroup
          (simpleCharacterConjugate PrintedReflectionGroup i.val.val)).character g =
        (simpleCharacterRep PrintedReflectionGroup i.val.val).character g⁻¹
      rw [simpleCharacterRep_character]
      change star (i.val.val.val g) = _
      rw [← simpleCharacterRep_character PrintedReflectionGroup i.val.val]
      exact rfd_star_character _ g
    rw [supplier_real_terms_zero (occurringPairRep ρ ω hω hωG σ)
      (occurringPairConjugateRep ρ ω hω hωG σ) (occurringQuaternionicRep ρ) hbar (occurringQuaternionic_form ρ) _ _ hsq]
    exact smul_zero _

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **HF-4.9: the signed lattice identity at `ρ_J s`.** For the printed constituent `σ` of the deck
representation `ρ_J s` on `ℂ ⊗ H¹(J(s); ℚ)` (not self-dual), the selected integral coordinate is the
signed sum, over the supplier terms in `support`, of the supplier vectors of the fixed Brauer
expansion of the printed character, in every occurring nonreal and quaternionic coordinate of
`ρ_J s`. Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 1 (the lattice identity
`e_σ = Σ n_j a(H_j, χ_j)`) and Theorem 5.1 (removal of real and zero-rank terms) (citation not
checked against the text); Serre, Linear Representations of Finite Groups (1977), §10.5, Theorem 20
(citation not checked against the text); `supplier_integral_brauer`,
`occurringBrauer_sigma_coordinate`, `rank_eq_reference`. -/
public theorem signedIdentity (s : PrintedCoverIndex)
    (ρ : Representation ℂ PrintedReflectionGroup (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (hρ : ∀ g, ρ g = (homPullback (curveJacobianAlgebraicDeck
      (markedPrintedGeometricPrymFamily.cover s).C
      (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g).hom 1).baseChange ℂ)
    (ω : LinearMap.BilinForm ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (hω : ω.Nondegenerate) (hωG : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
    (σ : OccurringCharacterIndex ρ)
    (hσ : σ.val.val = (FDRep.of printedRepresentation).character)
    (hs : occurringCharacterConjugate ρ ω hω hωG σ ≠ σ) :
    (Pi.single (⟨σ, hs, Or.inl rfl⟩ : OccurringNonrealIndex ρ ω hω hωG σ) 1,
        (0 : OccurringQuaternionicIndex ρ → ZMod 2)) =
      ∑ b ∈ support, expansion.weight b • papersA (occurringPairRep ρ ω hω hωG σ)
        (occurringPairConjugateRep ρ ω hω hωG σ) (occurringQuaternionicRep ρ)
        (expansion.subgroup b) (expansion.character b) := by
  have hbrauer (g : PrintedReflectionGroup) :
      (simpleCharacterRep PrintedReflectionGroup σ.val).character g =
        ∑ b, (expansion.weight b : ℂ) *
          papersIndCF (expansion.subgroup b) (papersLinChar (expansion.character b)) g := by
    rw [simpleCharacterRep_character, hσ]
    exact expansion.identity g
  rw [← occurringBrauer_sigma_coordinate ρ ω hω hωG σ hs,
    supplier_integral_brauer (occurringPairRep ρ ω hω hωG σ)
      (occurringPairConjugateRep ρ ω hω hωG σ) (occurringQuaternionicRep ρ)
      (simpleCharacterRep PrintedReflectionGroup σ.val) expansion.subgroup expansion.character expansion.weight
      hbrauer]
  exact (Finset.sum_subset (Finset.subset_univ _)
    (fun b _ hb => term_eq_zero s ρ hρ ω hω hωG σ hσ hs b hb)).symm

end Prop46

#print axioms Prop46SignedIdentity.papersMult_eq_of_character_eq
#print axioms Prop46SignedIdentity.curveJacobianRepresentation_trace
#print axioms Prop46SignedIdentity.period_character
#print axioms Prop46SignedIdentity.period_character_inv
#print axioms Prop46SignedIdentity.deck_character
#print axioms Prop46SignedIdentity.character_eq_period
#print axioms Prop46SignedIdentity.papersMult_eq_rank
#print axioms Prop46SignedIdentity.intertwining_finrank_eq_of_trace_eq
#print axioms Prop46SignedIdentity.printedIndex_exists
#print axioms Prop46SignedIdentity.printedIndex_not_selfDual
#print axioms Prop46.term_eq_zero
#print axioms Prop46.signedIdentity

end HodgeLean.Foundations.Program.G34Native
