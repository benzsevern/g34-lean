module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
public import HodgeLean.Foundations.Program.TorusAlgebraization

/-! # Contracts at the two HMWC continuity consumers

The checks take the statements as arguments. The contracts and the consumer
types are available through the definitions module. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian TopologicalSpace
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.Checks

open G34PaperHmwc G34PaperModuliA2W BoundaryPeriodTorus

local notation "B" => wtr_Domain 4
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "F" => boundary_g34_universalFamily

variable {n : ℕ} {hn : 3 ≤ n}

/-- The explicit graph factor at the actual origin and the zero lattice vector. -/
theorem graphCubeFactor_zero_at_origin :
    graphPolarizationFactor origin 0 (-((2 : ℂ)⁻¹ • graphPeriodShift origin 0)) ^ 3 = 1 := by
  simp [graphPolarizationFactor, b5_chi, b5_refinement]

/-- A negative value for the normalized action at the zero lattice vector would fail. -/
theorem graphCubeFactor_zero_at_origin_ne_neg_one :
    graphPolarizationFactor origin 0 (-((2 : ℂ)⁻¹ • graphPeriodShift origin 0)) ^ 3 ≠ -1 := by
  rw [graphCubeFactor_zero_at_origin]
  norm_num

local notation "Q" => weil_period_E (weil_period_diag 3 1)

local notation "firstPeriod" => (Pi.single (Sum.inl 0, 0) (1 : ℤ) : Λ)
local notation "secondPeriod" => (Pi.single (Sum.inl 0, 1) (1 : ℤ) : Λ)

private theorem orderedPair_value : Q firstPeriod secondPeriod = 1 := by
  decide +kernel

/-- On the first ordered coordinate pair the graph form and its triple give 1 and 3.
Source: G34 v1.5, §2.1, TeX lines 139–150. -/
theorem graphChern_single_ne_cube :
    (Q firstPeriod secondPeriod : ℚ) = 1 ∧
      3 * (Q firstPeriod secondPeriod : ℚ) = 3 ∧
      (Q firstPeriod secondPeriod : ℚ) ≠ 3 * (Q firstPeriod secondPeriod : ℚ) := by
  rw [orderedPair_value]
  norm_num

private theorem factor_at_negativeHalfPeriod (l : Λ) :
    graphPolarizationFactor origin l (-((2 : ℂ)⁻¹ • graphPeriodShift origin l)) =
      (b5_chi Λ Q l : ℂ) := by
  simp only [graphPolarizationFactor, neg_add_cancel, map_zero, LinearMap.zero_apply,
    mul_zero, Complex.exp_zero, mul_one]

private theorem semicharacter_sq (l : Λ) : (b5_chi Λ Q l : ℂ) ^ 2 = 1 := by
  rw [b5_chi, Circle.coe_exp, pow_two, ← Complex.exp_add]
  let t : ℂ := (Real.pi * (b5_refinement Λ Q l : ℝ) : ℝ)
  change Complex.exp (t * Complex.I + t * Complex.I) = 1
  have h : t * Complex.I + t * Complex.I =
      (b5_refinement Λ Q l : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp only [t]
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private theorem semicharacter_add (l v : Λ) :
    (b5_chi Λ Q (l + v) : ℂ) =
      (b5_chi Λ Q l : ℂ) * (b5_chi Λ Q v : ℂ) *
        Complex.exp ((Real.pi * (Q l v : ℝ) : ℝ) * Complex.I) := by
  exact congrArg ((↑) : Circle → ℂ)
    (b5_semicharacter Λ (filtration origin) (graphPolarization_weightOne origin)
      Q (graphPolarization_riemann origin) l v)

private theorem not_double_of_coordinate_one {l : Λ} (p : (Fin 4 ⊕ Fin 4) × Fin 2)
    (hp : l p = 1) : ∀ v : Λ, l ≠ v + v := by
  intro v h
  have hv : l p = v p + v p := congrFun h p
  omega

/-- One of the two first coordinate periods or their sum represents a nonzero
half-period with cubic graph value −1, independently of the choice of integral basis.
Source: G34 v1.5, §2.1, TeX lines 139–150 and §6, proof of thm:transfer, TeX lines 369–371. -/
theorem graphCubeFactor_neg_one_at_origin :
    ∃ l : Λ, (∀ v : Λ, l ≠ v + v) ∧
      graphPolarizationFactor origin l (-((2 : ℂ)⁻¹ • graphPeriodShift origin l)) ^ 3 = -1 := by
  have witness (l : Λ) (p : (Fin 4 ⊕ Fin 4) × Fin 2)
      (hp : l p = 1) (hχ : (b5_chi Λ Q l : ℂ) = -1) :
      (∀ v : Λ, l ≠ v + v) ∧
        graphPolarizationFactor origin l (-((2 : ℂ)⁻¹ • graphPeriodShift origin l)) ^ 3 = -1 := by
    refine ⟨not_double_of_coordinate_one p hp, ?_⟩
    rw [factor_at_negativeHalfPeriod, hχ]
    norm_num
  rcases sq_eq_one_iff.mp (semicharacter_sq firstPeriod) with hfirst | hfirst
  · rcases sq_eq_one_iff.mp (semicharacter_sq secondPeriod) with hsecond | hsecond
    · refine ⟨firstPeriod + secondPeriod, witness _ (Sum.inl 0, 0) (by decide +kernel) ?_⟩
      rw [semicharacter_add, hfirst, hsecond, orderedPair_value]
      simpa only [Int.cast_one, mul_one, one_mul, Complex.ofReal_mul, Complex.ofReal_one] using
        Complex.exp_pi_mul_I
    · exact ⟨secondPeriod, witness _ (Sum.inl 0, 1) (by decide +kernel) hsecond⟩
  · exact ⟨firstPeriod, witness _ (Sum.inl 0, 0) (by decide +kernel) hfirst⟩

/-- On the fixed origin torus the parity character is a nontrivial flat two-torsion
twist. The twisted semicharacter obeys the law with the same Chern form and gives
the opposite value at the first marked half-period.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Theorem 2.2.3
and Proposition 4.7.2. -/
theorem fixedTorus_twist_changes_sign :
    ∃ χ : AddChar Λ ℂ, (∀ l, χ l ^ 2 = 1) ∧
      (∀ l v,
        χ (l + v) * (b5_chi Λ Q (l + v) : ℂ) =
          (χ l * (b5_chi Λ Q l : ℂ)) * (χ v * (b5_chi Λ Q v : ℂ)) *
            Complex.exp ((Real.pi * (Q l v : ℝ) : ℝ) * Complex.I)) ∧
      χ firstPeriod * (b5_chi Λ Q firstPeriod : ℂ) ≠ (b5_chi Λ Q firstPeriod : ℂ) := by
  let parity : AddChar Λ ℂ :=
    { toFun := fun l ↦ (-1 : ℂ) ^ l (Sum.inl 0, 0)
      map_zero_eq_one' := zpow_zero _
      map_add_eq_mul' := fun l v ↦
        zpow_add₀ (neg_ne_zero.mpr one_ne_zero) (l (Sum.inl 0, 0)) (v (Sum.inl 0, 0)) }
  refine ⟨parity, ?_, ?_, ?_⟩
  · intro l
    change (((-1 : ℂ) ^ l (Sum.inl 0, 0)) ^ (2 : ℕ)) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  · intro l v
    rw [AddChar.map_add_eq_mul, semicharacter_add]
    ac_rfl
  · change (-1 : ℂ) ^ firstPeriod (Sum.inl 0, 0) * _ ≠ _
    rw [show firstPeriod (Sum.inl 0, 0) = 1 by decide +kernel, zpow_one, neg_one_mul]
    exact fun h ↦ (b5_chi Λ Q firstPeriod).coe_ne_zero (CharZero.neg_eq_self_iff.mp h)

/-- A line with this Chern number on the nonpositive side and its square on the
positive side of zero gives a pairing that cannot be locally constant.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §2.2. -/
theorem jumpingChernPairing_not_locallyConstant :
    ¬ IsLocallyConstant (fun x : ℝ ↦
      if x ≤ 0 then (Q firstPeriod secondPeriod : ℚ) else 2 * (Q firstPeriod secondPeriod : ℚ)) := by
  intro h
  have he := h.apply_eq_of_preconnectedSpace (0 : ℝ) 1
  rw [orderedPair_value] at he
  norm_num at he

/-- A1 supplies the group compatibility on the very comparison controlled by the premise. -/
theorem pointedCover_at_normalizedProduct (a1 : PointedCoverMultiplication) (C : Cover hn)
    (hz : ∀ m, FramedZeroAt m (C.obj m) (C.objIso m)) (m : B) :
    IsMonHom (C.fibreIso m).hom := (a1 C hz).1 m

/-- A2 supplies the affine family at each point of the lifted cover. -/
theorem classifiedAffineFamily_at_levelAndChern (a2 : ClassifiedAffineFamilies) (C : Cover hn)
    [LocallyOfFiniteType C.base.hom] (hq : Continuous C.lift) (m : B) :
    ∃ U : Opens B, m ∈ U ∧ Nonempty (AffineFamily C U) := a2 C hq m

/-- A3 supplies the product of the ordinary cover used to read the ordered level points. -/
theorem normalizedMarkedProduct_at_level (a3 : NormalizedMarkedProducts) (C : Cover hn)
    [Smooth C.base.hom] (hq : Continuous C.lift) (hp : ∀ m, IsMonHom (C.fibreIso m).hom) :
    Nonempty (MarkedProduct C) := a3 C hq hp

/-- A4 and A5 turn the particular level condition of row 1 into a fibre of a locally constant function. -/
theorem levelCoordinates_feed_clopenLocus (a4 : LocallyConstantLevelCoordinates)
    (a5 : PrescribedLevelCoordinates) (C : Cover hn) (P : MarkedProduct C)
    (D : ∀ m : B, ∃ U : Opens B, m ∈ U ∧ Nonempty (AffineFamily C U))
    (hp : ∀ m, IsMonHom (C.fibreIso m).hom)
    (hlc : ComparisonLocallyConstant C.base C.family C.lift C.fibreIso) (i : Fin (2 * 8)) :
    IsClopen {m : B | FramedLevelAt m (C.obj m) (C.objIso m) i} := by
  have heq : {m : B | FramedLevelAt m (C.obj m) (C.objIso m) i} =
      {m : B | (P.mark.fibre m).symm (C.levelPoint m i) =
        graphPeriodPoint origin ((n : ℝ)⁻¹) (levelVector i)} := by
    ext m
    exact (a5 C P hp hlc).2 m i
  rw [heq]
  exact (a4 C P D i).1.isClopen_fiber _

/-- B1 and B2 supply a locally constant equality test for the two actual fibre lines. -/
theorem chernPairings_feed_cubicLocus (b1 : FlatTransportedChernPairing) (b2 : CubicChernPairing)
    (C : Cover hn) (P : MarkedProduct C)
    (D : ∀ m : B, ∃ U : Opens B, m ∈ U ∧ Nonempty (AffineFamily C U)) (hP : GraphTransport C P) :
    IsLocallyConstant (fun m ↦
      graphChernPairing m (C.transportedLine m) = graphChernPairing m (graphCubicLine m)) := by
  have hchart : (fun m ↦ graphChernPairing m (graphCubicLine m)) =
      (fun _ : B ↦ fun l v : Λ ↦ 3 * (weil_period_E (weil_period_diag 3 1) l v : ℚ)) := by
    funext m l v
    exact b2 m l v
  have hconst : IsLocallyConstant (fun m ↦ graphChernPairing m (graphCubicLine m)) := by
    rw [hchart]
    exact IsLocallyConstant.const _
  exact (b1 C P D hP).comp₂ hconst (· = ·)

/-- The symmetric restriction preserves the lift over the same neighbourhood. -/
theorem symmetricRestriction_factors_lift (b3a : SymmetricRestrictions) (C : Cover hn)
    {U : Opens B} (D : AffineFamily C U)
    (hs : ∀ w : U, Polarisation.IsSymmetric (C.obj w.val).f (C.obj w.val).L (C.obj w.val).pol) :
    ∃ R : SymmetricRestriction D, ∀ w,
      (R.family.q w).left ≫ Spec.map R.quotient = (D.q w).left := by
  obtain ⟨R⟩ := b3a C D hs
  exact ⟨R, R.lift_eq⟩

/-- The inversion supplied on the restricted family is the identity at zero. -/
theorem restrictedInversion_fixed_zero (b3a : RestrictedNormalizedInversions)
    {C : Cover hn} {U : Opens B} {D : AffineFamily C U} (R : SymmetricRestriction D) :
    ∃ N : NormalizedInversion (lineOfInvertible R.family.X.pol_isInvertible)
        (Polarisation.negMor R.family.X.f R.family.X.L) (R.family.X.L.one (𝟙 _)).1,
      fixedLineAction _ _ _ N.zero_fixed N.iso = Iso.refl _ := by
  obtain ⟨N⟩ := b3a R
  exact ⟨N, N.normalized⟩

/-- The action supplier gives étaleness over the restricted chart. -/
theorem halfPeriodKernelAction_etale (b3b : HalfPeriodKernelActions)
    {C : Cover hn} {U : Opens B} {D : AffineFamily C U} (E : SymmetricFamily D) :
    Etale (E.family.X.L.schemeKerStr 2) := by
  obtain ⟨K⟩ := b3b E
  exact K.etale

/-- The marked lift of the first period lies over the restricted classifying map. -/
theorem markedHalfPeriodLifts_over_chart (b3b : ContinuousMarkedHalfPeriodLifts)
    (C : Cover hn) (P : MarkedProduct C)
    (hp : ∀ m, IsMonHom (C.fibreIso m).hom) (hP : GraphTransport C P)
    {U : Opens B} {D : AffineFamily C U} (E : SymmetricFamily D) (w : U) :
    ∃ lift : C(U, ComplexPoint E.family.twoTorsion),
      (lift w).left ≫ E.family.X.L.schemeKerStr 2 = (E.family.q w).left := by
  obtain ⟨M⟩ := b3b C P hp hP E
  exact ⟨M.lift firstPeriod, M.lift_over w firstPeriod⟩

/-- The split chart-line suppliers give the normalized graph signs on the actual origin line. -/
theorem cubicInversion_graphSigns_at_origin (hN : CubicNormalizedInversions) (hS : CubicGraphSignValues) :
    GraphSigns origin (graphCubicLine origin) (fun l ↦
      graphPolarizationFactor origin l (-((2 : ℂ)⁻¹ • graphPeriodShift origin l)) ^ 3) := by
  obtain ⟨N⟩ := hN origin
  exact ⟨N, hS origin N⟩

/-- B3a and B3b supply a kernel over the symmetric restriction of the actual chart. -/
theorem finiteEtaleHalfPeriodAction_at_symmetricChart (b3a : NormalizedSymmetricFamilies)
    (b3b : FiniteEtaleHalfPeriodActions) (C : Cover hn) (P : MarkedProduct C)
    (hp : ∀ m, IsMonHom (C.fibreIso m).hom) (hP : GraphTransport C P)
    {U : Opens B} (D : AffineFamily C U)
    (hs : ∀ w : U, Polarisation.IsSymmetric (C.obj w.val).f (C.obj w.val).L (C.obj w.val).pol) :
    ∃ E : SymmetricFamily D, Nonempty (HalfPeriodAction E) := by
  obtain ⟨E⟩ := b3a C D hs
  exact ⟨E, b3b C P hp hP E⟩

/-- B4, B5 and both B6 statements give the cubic test from the local line data of row 6. -/
theorem signs_feed_cubicLocus (b4 : CubicAgreementCriterion) (b5 : FlatTransportedSigns)
    (b6a : CubicHalfPeriodActions) (b6b : FlatCubicSigns) (C : Cover hn)
    (hp : ∀ m, IsMonHom (C.fibreIso m).hom)
    (D : ∀ m : B, ∃ (U : Opens B) (_ : m ∈ U) (D : AffineFamily C U) (E : SymmetricFamily D),
      Nonempty (HalfPeriodAction E))
    (hchern : IsLocallyConstant (fun m ↦
      graphChernPairing m (C.transportedLine m) = graphChernPairing m (graphCubicLine m))) :
    IsClopen {m : B | FramedCubicAt m (C.obj m) (C.objIso m)} := by
  obtain ⟨signs, hsigns, hactual⟩ := b5 C hp D
  have hclopen := (hchern.comp₂ (hsigns.comp₂ b6b (· = ·)) And).isClopen_fiber True
  convert hclopen using 1
  ext m
  change FramedCubicAt m (C.obj m) (C.objIso m) ↔ (_ ∧ _) = True
  exact (b4 C m _ _ (hactual m) (b6a m)).trans
    ⟨fun h ↦ propext ⟨fun _ ↦ True.intro, fun _ ↦ h⟩, fun h ↦ h.symm ▸ True.intro⟩

#print axioms symmetricRestriction_factors_lift
#print axioms restrictedInversion_fixed_zero
#print axioms halfPeriodKernelAction_etale
#print axioms markedHalfPeriodLifts_over_chart
#print axioms cubicInversion_graphSigns_at_origin
#print axioms graphChern_single_ne_cube
#print axioms graphCubeFactor_neg_one_at_origin
#print axioms fixedTorus_twist_changes_sign
#print axioms jumpingChernPairing_not_locallyConstant
#print axioms graphCubeFactor_zero_at_origin
#print axioms graphCubeFactor_zero_at_origin_ne_neg_one
#print axioms pointedCover_at_normalizedProduct
#print axioms classifiedAffineFamily_at_levelAndChern
#print axioms normalizedMarkedProduct_at_level
#print axioms levelCoordinates_feed_clopenLocus
#print axioms chernPairings_feed_cubicLocus
#print axioms finiteEtaleHalfPeriodAction_at_symmetricChart
#print axioms signs_feed_cubicLocus

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.Checks
