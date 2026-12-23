module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors
import HodgeLean.Foundations.Library.Curves.JacobianIntegralDeckSum
import HodgeLean.Foundations.Library.Curves.JacobianDeckAssignment
import HodgeLean.Foundations.Library.Algebra.SignedCopies
import HodgeLean.Foundations.Library.Representation.SupplierSigmaCoordinate
import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedCovers
import HodgeLean.Foundations.Program.G34Native.PrintedCoverMultiplicity
import HodgeLean.Foundations.Program.G34Native.PrintedPairedSelector
import HodgeLean.Foundations.Program.PrymSelectedRealizationImageModelInterfaces

noncomputable section
open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Papers
open scoped BigOperators CategoryTheory.MonObj Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors

attribute [local instance] Classical.decEq

-- The constructed endomorphism supplies hφ in g32y_abelian_image.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example (s : PrintedCoverIndex) (k : SignedCopies support expansion.weight) :
    let D := markedPrintedGeometricPrymFamily.cover s
    let J := curveJacobian D.C
    let e := curveJacobian_mark D.C
    let b := k.1.val
    let a := cyclotomicCoefficient (expansion.subgroup b) (expansion.character b)
    let f := curveJacobianIntegralDeckSum D.C a
      (curveJacobianAlgebraicDeck D.C D.holomorphic_action)
    ∀ x l, abelianPeriod J.X (abelianEndAction J.X f x) l =
      abelianPeriod J.X x (e (b4_groupEnd ℂ a (e.symm l))) :=
  let D := markedPrintedGeometricPrymFamily.cover s
  let b := k.1.val
  let a := cyclotomicCoefficient (expansion.subgroup b) (expansion.character b)
  curveJacobian_integralDeckSum_period D.C D.holomorphic_action a
    (curveJacobianAlgebraicDeck D.C D.holomorphic_action)
    (curveJacobian_algebraicDeck_pullback D.C D.holomorphic_action)

private theorem transported_square {L M : Type} [AddCommGroup L] [AddCommGroup M]
    (e : L ≃+ M) (a : AddMonoid.End L) (N : ℕ) (h : a * a = N • a) (l : M) :
    e (a (e.symm (e (a (e.symm l))))) = N • e (a (e.symm l)) := by
  rw [e.symm_apply_apply]
  calc
    e (a (a (e.symm l))) = e (N • a (e.symm l)) :=
      congrArg (fun f : AddMonoid.End L => e (f (e.symm l))) h
    _ = N • e (a (e.symm l)) := e.toAddMonoidHom.map_nsmul N (a (e.symm l))

-- The same coefficients and marking supply hN and hsq in g32y_abelian_image.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example (s : PrintedCoverIndex) (k : SignedCopies support expansion.weight) :
    let D := markedPrintedGeometricPrymFamily.cover s
    let e := curveJacobian_mark D.C
    let b := k.1.val
    let H := expansion.subgroup b
    let a := cyclotomicCoefficient H (expansion.character b)
    let φ := fun l => e (b4_groupEnd ℂ a (e.symm l))
    0 < Nat.card H ∧ ∀ l, φ (φ l) = Nat.card H • φ l :=
  let D := markedPrintedGeometricPrymFamily.cover s
  let b := k.1.val
  let H := expansion.subgroup b
  let a := cyclotomicCoefficient H (expansion.character b)
  ⟨Nat.card_pos, transported_square (curveJacobian_mark D.C)
    (integralAction (curvePeriodAction D) a) (Nat.card H)
    (cyclotomicCoefficient_square H (expansion.character b) (curvePeriodAction D))⟩

example (s : PrintedCoverIndex) (k : SignedCopies support expansion.weight) :
    0 < rank s k.1.val := by
  rw [rank_eq_reference s k.1.val]
  exact ((Finset.mem_filter.mp k.1.property).2).2.2

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example (exponents : Fin 17 → ℕ) (hpos : ∀ j, 0 < exponents j)
    (t : ↥(marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood
      exponents))) (k : SignedCopies support expansion.weight) :
    let D := markedPlumbingTransportedFamily exponents hpos t
    let J := curveJacobian D.C
    let b := k.1.val
    let H := expansion.subgroup b
    let a := cyclotomicCoefficient H (expansion.character b)
    let f := curveJacobianIntegralDeckSum D.C a
      (curveJacobianAlgebraicDeck D.C D.holomorphic_action)
    ∃ (P : Over (Spec ↧ℂ)) (_ : GrpObj P) (_ : IsCommMonObj P)
      (_ : IsIntegral P.left) (_ : Smooth P.hom) (_ : IsProjective P.hom),
    ∃ i : P ⟶ J.X, ∃ q : J.X ⟶ P,
    IsMonHom i ∧ IsMonHom q ∧ i ≫ q = 𝟙 P ^ Nat.card H ∧
      LinearMap.range (homPullback q 1) = LinearMap.range (homPullback f.hom 1) := by
  dsimp only
  let D := markedPlumbingTransportedFamily exponents hpos t
  let J := curveJacobian D.C
  let e := curveJacobian_mark D.C
  let b := k.1.val
  let H := expansion.subgroup b
  let a := cyclotomicCoefficient H (expansion.character b)
  let f := curveJacobianIntegralDeckSum D.C a
    (curveJacobianAlgebraicDeck D.C D.holomorphic_action)
  let φ := e.toAddMonoidHom.comp ((b4_groupEnd ℂ a).comp e.symm.toAddMonoidHom)
  letI : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
  letI : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free
  let Q := curveIntersection D.C
  let hF := b3_isWeightOne (C := D.C) (Module.finrank_self ℂ)
  have hφ := curveJacobian_integralDeckSum_period D.C D.holomorphic_action a
    (curveJacobianAlgebraicDeck D.C D.holomorphic_action)
    (curveJacobian_algebraicDeck_pullback D.C D.holomorphic_action)
  have hsq := transported_square e (integralAction (curvePeriodAction D) a) (Nat.card H)
    (cyclotomicCoefficient_square H (expansion.character b) (curvePeriodAction D))
  exact @g32y_abelian_image J.X J.group J.commutative J.integral J.smooth J.projective
    (b63g_modelForm _ _ hF Q (curveIntersection_riemann D.C))
    (b63g_modelForm_riemann _ _ hF Q (curveIntersection_riemann D.C)) f φ hφ (Nat.card H)
    Nat.card_pos hsq

-- This is the signed character identity for the same enumeration.
example (s : PrintedCoverIndex) :
    let W := markedPeriodFDRep s
    let τ (i : OccurringCharacterIndex W.ρ) := simpleCharacterRep PrintedReflectionGroup i.val
    let τbar (i : OccurringCharacterIndex W.ρ) :=
      simpleCharacterRep PrintedReflectionGroup (simpleCharacterConjugate PrintedReflectionGroup i.val)
    let quaternionic (j : OccurringQuaternionicIndex W.ρ) := simpleCharacterRep PrintedReflectionGroup j.val.val
    supplierIntegralCharacter τ τbar quaternionic (FDRep.of printedRepresentation) =
      ∑ b ∈ support, expansion.weight b • HodgeLean.Papers.papersA τ τbar quaternionic
        (expansion.subgroup b) (expansion.character b) :=
  retained_identity s

example {G : Type} [Group G] [Fintype G] (H : Subgroup G) (χ : H →* ℂˣ) :
    cyclotomicCoefficient H χ 1 = ((orderOf χ).totient : ℤ) := by
  classical
  have hone : (⟨1, H.one_mem⟩ : H) = 1 := rfl
  rw [cyclotomicCoefficient, dif_pos H.one_mem]
  simp only [hone, map_one, one_pow, if_true]
  change (∑ d ∈ (orderOf χ).divisors,
    (d : ℤ) * ArithmeticFunction.moebius (orderOf χ / d)) = _
  obtain ⟨hpos, _⟩ := supplier_character_order H χ
  have ht : ∀ n : ℕ, 0 < n → (∑ d ∈ n.divisors, (d.totient : ℤ)) = (n : ℤ) := by
    intro n _
    exact_mod_cast Nat.sum_totient n
  have hm := ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.mp ht (orderOf χ) hpos
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => ArithmeticFunction.moebius x • (y : ℤ))] at hm
  calc
    _ = ∑ d ∈ (orderOf χ).divisors, ArithmeticFunction.moebius (orderOf χ / d) • (d : ℤ) :=
      Finset.sum_congr rfl fun d _ ↦
        (mul_comm (d : ℤ) (ArithmeticFunction.moebius (orderOf χ / d))).trans (zsmul_eq_mul _ _).symm
    _ = _ := hm

private theorem printed_multiplicity_finrank (t : PrintedCoverIndex) :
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
public theorem marked_retained_support_nonempty : support.Nonempty := by
  let t := printedCoverBase
  let W := markedPeriodFDRep t
  let σ := FDRep.of printedRepresentation
  have hσ : Simple σ := supplier_simple_of_irreducible _ printedRepresentation_irreducible
  letI := hσ
  let i : SimpleCharacterIndex PrintedReflectionGroup := ⟨σ.character, σ, hσ, rfl⟩
  let τ := simpleCharacterRep PrintedReflectionGroup i
  let τbar := simpleCharacterRep PrintedReflectionGroup (simpleCharacterConjugate _ i)
  have ht : τ.character = σ.character := simpleCharacterRep_character _ i
  obtain ⟨e⟩ := simple_iso_of_character_eq PrintedReflectionGroup τ σ ht
  have hp : 0 < Module.finrank ℂ (rfd_mult τ W.ρ) := by
    rw [(rfd_multEquiv τ W.ρ).finrank_eq, rfd_finrank_congr e W.ρ,
      ← (rfd_multEquiv σ W.ρ).finrank_eq]
    rw [printed_multiplicity_finrank]
    rw [printedCover_top_multiplicity (markedPrintedCover t)
      (markedPrintedGeometricPrymFamily.nielsen t)]
    decide
  let j : OccurringCharacterIndex W.ρ := ⟨i, hp⟩
  have hn : ¬ Nonempty (τbar ≅ σ) := by
    rintro ⟨eb⟩
    have hc := congrFun (FDRep.char_iso eb) printedQuadraticScalar
    change τbar.character printedQuadraticScalar = σ.character printedQuadraticScalar at hc
    rw [simpleCharacterRep_character] at hc
    change star (σ.character printedQuadraticScalar) = σ.character printedQuadraticScalar at hc
    have hh : σ.character printedQuadraticScalar = skelg34_omega * 6 := by
      change LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation printedQuadraticScalar) = _
      rw [printedRepresentation_scalar, map_smul, LinearMap.trace_id]
      simp only [smul_eq_mul, Module.finrank_pi, Module.finrank_self, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    rw [hh, star_mul, star_ofNat, mul_comm (6 : ℂ)] at hc
    exact printedOmega_ne_conjugate ((mul_right_cancel₀ (by norm_num : (6 : ℂ) ≠ 0) hc).symm)
  by_contra hempty
  have hz := congrArg (fun z : (OccurringCharacterIndex W.ρ → ℤ) ×
      (OccurringQuaternionicIndex W.ρ → ZMod 2) ↦ z.1 j) (retained_identity_aux t)
  have hs : support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
  rw [show (∑ b ∈ support, expansion.weight b •
      papersA (fun i : OccurringCharacterIndex W.ρ ↦ simpleCharacterRep _ i.val)
        (fun i : OccurringCharacterIndex W.ρ ↦ simpleCharacterRep _ (simpleCharacterConjugate _ i.val))
        (fun i : OccurringQuaternionicIndex W.ρ ↦ simpleCharacterRep _ i.val.val)
        (expansion.subgroup b) (expansion.character b)) = 0 by rw [hs, Finset.sum_empty]] at hz
  change (Module.finrank ℂ (τ ⟶ σ) : ℤ) - Module.finrank ℂ (τbar ⟶ σ) = 0 at hz
  rw [FDRep.finrank_hom_simple_simple, FDRep.finrank_hom_simple_simple,
    if_pos ⟨e⟩, if_neg hn] at hz
  norm_num at hz

#print axioms marked_retained_support_nonempty

end HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors
