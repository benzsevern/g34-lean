module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46EigenDims
public import HodgeLean.Foundations.Program.MilneScalarDescent
public import Mathlib.RingTheory.IntegralDomain

/-!
# Tail eigenspace transport (HF-4.5)

For a copy `j` with subgroup `H = expansion.subgroup (row j)`, character
`χ = expansion.character (row j)` of order `m` and a unit `t ∈ (ℤ/m)ˣ`, the complexified quotient
pullback `pull = (π^*) ⊗ ℂ : ℂ ⊗ H¹(Q₀ s j) → ℂ ⊗ H¹(J(s))` carries the `root^t`-eigenspace of the
canonical frame action onto the `χ^t`-eigenspace of `H` on `ℂ ⊗ H¹(J(s))`.

* `Prop46TailEigen.cyclotomicCoefficient_mul_ker`: the cyclotomic coefficient is constant on
  `ker χ`-cosets, so `ker χ` fixes every quotient class
  (`Prop46TailEigen.deck_ker_comp_pullback`).
* `Prop46TailEigen.cyclotomicCoefficient_character_sum`: `∑_{h ∈ H} c(h) χ(h)^{-t} = |H|` for `t`
  prime to `m` (orthogonality of the characters `χ^{t'} χ^{-t}` of `H`), so the numerator acts by
  `|H|` on a `χ^t`-eigenvector, which therefore lies in `range pull`.
* `Prop46.tailEigenspace_map_pullback`: the transport identity.

The deck representation enters as a binder `ρ` with `hρ : ρ g = (deck g)^* ⊗ ℂ`, satisfied by
`rfl` by any representation built from the complexified deck pullback.
Implication from `markedComplementQuotient_h1`, `markedComplementQuotient_numerator_eq`,
`CyclotomicNumeratorDeck.numerator_pullback` and `PrimitiveCyclicProjector.coeff_eq_sum_pow`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

set_option quotPrecheck false in
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1
set_option quotPrecheck false in
local notation "order(" j ")" => (OrderedSupplierRank.chart (row(j))).m

namespace Prop46TailEigen

/-- The cyclotomic coefficient is constant on cosets of `ker χ`.
Source: `MarkedSupplierProjectors.cyclotomicCoefficient` (it depends on `h` only through
`χ(h)`). -/
public theorem cyclotomicCoefficient_mul_ker {G : Type} [Group G] (H : Subgroup G)
    (χ : H →* ℂˣ) (k : H) (hk : χ k = 1) (h : G) :
    cyclotomicCoefficient H χ (h * (k : G)) = cyclotomicCoefficient H χ h := by
  classical
  by_cases hh : h ∈ H
  · have hhk : h * (k : G) ∈ H := H.mul_mem hh k.2
    have he : χ ⟨h * k, hhk⟩ = χ ⟨h, hh⟩ := by
      rw [show (⟨h * k, hhk⟩ : H) = ⟨h, hh⟩ * k from rfl, map_mul, hk, mul_one]
    simp only [cyclotomicCoefficient, dif_pos hh, dif_pos hhk, he]
  · have hhk : h * (k : G) ∉ H := fun hm => hh (by simpa using H.mul_mem hm (H.inv_mem k.2))
    simp only [cyclotomicCoefficient, dif_neg hh, dif_neg hhk]

/-- The cyclotomic coefficient vanishes off the subgroup.
Source: `MarkedSupplierProjectors.cyclotomicCoefficient`. -/
public theorem cyclotomicCoefficient_of_not_mem {G : Type} [Group G] (H : Subgroup G)
    (χ : H →* ℂˣ) {g : G} (hg : g ∉ H) : cyclotomicCoefficient H χ g = 0 := by
  simp only [cyclotomicCoefficient, dif_neg hg]

/-- **Character sum.** For `n` prime to the order of `χ`, `∑_{h ∈ H} c(h) χ(h)^{-n} = |H|`: the
coefficient is `∑_{t} χ(h)^t` over the exponents prime to the order, and the character `χ^t χ^{-n}`
of `H` sums to `|H|` if `t = n` and to `0` otherwise. Source: Serre, *Linear Representations of
Finite Groups* (1977), §2.3 (orthogonality of characters), citation not checked against the text;
`PrimitiveCyclicProjector.coeff_eq_sum_pow`, Mathlib `sum_hom_units`. -/
public theorem cyclotomicCoefficient_character_sum {G : Type} [Group G] [Fintype G] (H : Subgroup G)
    {inst : Fintype H} (χ : H →* ℂˣ) {n : ℕ}
    (hn : n ∈ PrimitiveCyclicProjector.coprimeExponents (orderOf χ)) :
    ∑ h : H, (cyclotomicCoefficient H χ h : ℂ) * (((χ h : ℂˣ) : ℂ) ^ n)⁻¹ =
      (Nat.card H : ℂ) := by
  classical
  have hS : ∀ h : H, (cyclotomicCoefficient H χ h : ℂ) * (((χ h : ℂˣ) : ℂ) ^ n)⁻¹ =
      ∑ t ∈ PrimitiveCyclicProjector.coprimeExponents (orderOf χ),
        (((χ ^ t * (χ ^ n)⁻¹) h : ℂˣ) : ℂ) := by
    intro h
    have hc : (cyclotomicCoefficient H χ h : ℂ) =
        ∑ t ∈ PrimitiveCyclicProjector.coprimeExponents (orderOf χ), ((χ h : ℂˣ) : ℂ) ^ t :=
      PrimitiveCyclicProjector.coeff_eq_sum_pow H χ h
    rw [hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, MonoidHom.pow_apply,
      Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
  have hinner : ∀ t ∈ PrimitiveCyclicProjector.coprimeExponents (orderOf χ),
      ∑ h : H, (((χ ^ t * (χ ^ n)⁻¹) h : ℂˣ) : ℂ) = if t = n then (Nat.card H : ℂ) else 0 := by
    intro t ht
    have hiff : (Units.coeHom ℂ).comp (χ ^ t * (χ ^ n)⁻¹) = 1 ↔ t = n := by
      constructor
      · intro h1
        have hψ : χ ^ t * (χ ^ n)⁻¹ = 1 := by
          refine MonoidHom.ext fun h => Units.ext ?_
          exact DFunLike.congr_fun h1 h
        have hmod := (pow_eq_pow_iff_modEq).1 (mul_inv_eq_one.1 hψ)
        exact Nat.ModEq.eq_of_lt_of_lt hmod (Finset.mem_range.1 (Finset.mem_filter.1 ht).1)
          (Finset.mem_range.1 (Finset.mem_filter.1 hn).1)
      · rintro rfl
        rw [mul_inv_cancel, MonoidHom.comp_one]
    have hsum := sum_hom_units ((Units.coeHom ℂ).comp (χ ^ t * (χ ^ n)⁻¹))
    simp only [MonoidHom.comp_apply, Units.coeHom_apply] at hsum
    rw [hsum]
    by_cases htn : t = n
    · rw [if_pos (hiff.2 htn), if_pos htn, Nat.card_eq_fintype_card]
    · rw [if_neg (mt hiff.1 htn), if_neg htn, Nat.cast_zero]
  rw [Finset.sum_congr rfl fun h _ => hS h, Finset.sum_comm, Finset.sum_congr rfl hinner,
    Finset.sum_ite_eq', if_pos hn]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **`ker χ` fixes the quotient classes.** For `k ∈ H` with `χ(k) = 1`, the deck representation
of `k` is the identity on the image of the quotient pullback: the numerator acts by `|H|` there
and `ρ(k)` fixes the numerator, whose coefficient is constant on `ker χ`-cosets.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.1 (`P_χ` factors through `H/ker χ`) and §4.2,
Proposition 4.6, Step 2, TeX lines 228-232, 288 and 304 (checked against source);
`markedComplementQuotient_numerator_eq`, `CyclotomicNumeratorDeck.numerator_pullback`. -/
public theorem deck_ker_comp_pullback (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (k : expansion.subgroup (row(j)))
    (hk : expansion.character (row(j)) k = 1) :
    curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
        (markedPrintedGeometricPrymFamily.cover s).holomorphic_action
        (k : PrintedReflectionGroup) ∘ₗ homPullback (markedComplementQuotient s j).map.hom 1 =
      homPullback (markedComplementQuotient s j).map.hom 1 := by
  have hn : homPullback (MarkedOccurrenceData.numerator s (row(j))).hom 1 =
      ∑ h, (MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
          (expansion.character (row(j)).val) h : ℚ) •
        curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
          (markedPrintedGeometricPrymFamily.cover s).holomorphic_action h⁻¹ :=
    CyclotomicNumeratorDeck.numerator_pullback _ _ _
  have hk' : expansion.character (row(j)) k⁻¹ = 1 := by rw [map_inv, hk, inv_one]
  have hRN : curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
        (markedPrintedGeometricPrymFamily.cover s).holomorphic_action (k : PrintedReflectionGroup) *
        ∑ h, (MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
          (expansion.character (row(j)).val) h : ℚ) •
        curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
          (markedPrintedGeometricPrymFamily.cover s).holomorphic_action h⁻¹ =
      ∑ h, (MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
          (expansion.character (row(j)).val) h : ℚ) •
        curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
          (markedPrintedGeometricPrymFamily.cover s).holomorphic_action h⁻¹ := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight ((k : PrintedReflectionGroup)⁻¹)) _ _ fun h => ?_
    have hc : MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
        (expansion.character (row(j)).val) (h * (k : PrintedReflectionGroup)⁻¹) =
        MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
        (expansion.character (row(j)).val) h :=
      cyclotomicCoefficient_mul_ker _ _ k⁻¹ hk' h
    show _ = (MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
        (expansion.character (row(j)).val) (h * (k : PrintedReflectionGroup)⁻¹) : ℚ) •
      curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
        (markedPrintedGeometricPrymFamily.cover s).holomorphic_action
        (h * (k : PrintedReflectionGroup)⁻¹)⁻¹
    rw [hc, mul_smul_comm, ← map_mul, mul_inv_rev, inv_inv]
  refine LinearMap.ext fun w => ?_
  have hx := Prop46.markedComplementQuotient_numerator_eq s j w
  rw [hn] at hx
  have key : (Nat.card (expansion.subgroup (row(j)).val) : ℚ) •
      curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
        (markedPrintedGeometricPrymFamily.cover s).holomorphic_action (k : PrintedReflectionGroup)
        (homPullback (markedComplementQuotient s j).map.hom 1 w) =
      (Nat.card (expansion.subgroup (row(j)).val) : ℚ) •
        homPullback (markedComplementQuotient s j).map.hom 1 w := by
    rw [← map_smul, ← hx, ← Module.End.mul_apply, hRN, hx]
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') key

end Prop46TailEigen

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **HF-4.5, tail eigenspace transport.** The complexified quotient pullback carries the
`root^t`-eigenspace of the canonical frame action on `ℂ ⊗ H¹(Q₀ s j)` onto the `χ^t`-eigenspace of
the copy's subgroup `H` on `ℂ ⊗ H¹(J(s))`, for every unit `t` modulo the order of `χ`. Source: G34
v1.5 (weil-qsqrt3-v1.5), §4.1 (`H/ker χ` cyclic of order `m`, the spaces `V_t`) and §4.2,
Proposition 4.6 (the eigenspaces `V_{i,t}` of dimension `h_i`) and Step 2 (`H¹(Y′) = e′H¹(J(C))`
inside `H¹(J(C))`), TeX lines 228-232, 288 and 304 of weil-qsqrt3-v1.5.tex (checked against source);
template `g32rep_proj_eigen` (G32 v0.16, Subsection 4.1). -/
public theorem tailEigenspace_map_pullback (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    (ρ : Representation ℂ PrintedReflectionGroup (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (hρ : ∀ g, ρ g = (homPullback (curveJacobianAlgebraicDeck
      (markedPrintedGeometricPrymFamily.cover s).C
      (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g).hom 1).baseChange ℂ)
    (t : (ZMod (order(j)))ˣ) :
    (Module.End.eigenspace (canonicalSignedFrame.action s j)
        (canonicalSignedFrame.root j ^ (t : ZMod (order(j))).val)).map
        ((homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ) =
      rfd_eigen ρ (expansion.subgroup (row(j)))
        (expansion.character (row(j)) ^ (t : ZMod (order(j))).val) := by
  classical
  haveI : NeZero (order(j)) := ⟨by
    have := (OrderedSupplierRank.chart (row(j))).three_le
    omega⟩
  set n : ℕ := (t : ZMod (order(j))).val with hn_def
  have hn : n ∈ PrimitiveCyclicProjector.coprimeExponents
      (orderOf (expansion.character (row(j)))) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (ZMod.val_lt _), (ZMod.val_coe_unit_coprime t).symm⟩
  -- the deck representation on the image of the quotient pullback
  have hker : ∀ k : expansion.subgroup (row(j)), expansion.character (row(j)) k = 1 →
      ρ (k : PrintedReflectionGroup) ∘ₗ
        (homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ =
        (homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ := by
    intro k hk
    rw [hρ, curveJacobian_algebraicDeck_pullback, ← LinearMap.baseChange_comp,
      Prop46TailEigen.deck_ker_comp_pullback s j k hk]
  have hgen : ρ (canonicalGenerator j : PrintedReflectionGroup) ∘ₗ
        (homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ =
      (homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ ∘ₗ
        canonicalSignedFrame.action s j := by
    rw [hρ]
    exact canonicalSignedFrame.deck_intertwines s j
  have hinj : Function.Injective
      ((homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (markedComplementQuotient_h1 s j).1
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩ h
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hy
    have hy' : canonicalSignedFrame.action s j y =
        (((expansion.character (row(j)) (canonicalGenerator j) : ℂˣ) : ℂ) ^ n) • y := hy
    have hv : ρ (canonicalGenerator j : PrintedReflectionGroup)
        ((homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ y) =
        (((expansion.character (row(j)) (canonicalGenerator j) : ℂˣ) : ℂ) ^ n) •
          (homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ y := by
      rw [← LinearMap.comp_apply, hgen, LinearMap.comp_apply, hy', map_smul]
    have hpow : ∀ b : ℕ, (ρ (canonicalGenerator j : PrintedReflectionGroup) ^ b)
        ((homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ y) =
        ((((expansion.character (row(j)) (canonicalGenerator j) : ℂˣ) : ℂ) ^ n) ^ b) •
          (homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ y := by
      intro b
      induction b with
      | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
      | succ b ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, ← pow_succ]
    have hχm : ((expansion.character (row(j)) h : ℂˣ) : ℂ) ^ (order(j)) = 1 := by
      show ((expansion.character (row(j)) h : ℂˣ) : ℂ) ^ orderOf (expansion.character (row(j))) = 1
      rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, pow_orderOf_eq_one,
        MonoidHom.one_apply, Units.val_one]
    obtain ⟨a, -, ha⟩ := (canonicalGenerator_primitive j).eq_pow_of_pow_eq_one hχm
    have hu : expansion.character (row(j)) (canonicalGenerator j) ^ a =
        expansion.character (row(j)) h := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact ha)
    have hk : expansion.character (row(j)) (h * (canonicalGenerator j ^ a)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_pow, hu, mul_inv_cancel]
    have hk' : ρ ((h * (canonicalGenerator j ^ a)⁻¹ : expansion.subgroup (row(j))) :
        PrintedReflectionGroup)
        ((homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ y) =
        (homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ y :=
      LinearMap.congr_fun (hker _ hk) y
    have hsplit : (h : PrintedReflectionGroup) =
        ((h * (canonicalGenerator j ^ a)⁻¹ : expansion.subgroup (row(j))) :
          PrintedReflectionGroup) * (canonicalGenerator j : PrintedReflectionGroup) ^ a := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, SubmonoidClass.coe_pow, inv_mul_cancel_right]
    show ρ (h : PrintedReflectionGroup)
        ((homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ y) =
      (((expansion.character (row(j)) ^ n) h : ℂˣ) : ℂ) •
        (homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ y
    rw [hsplit, map_mul, map_pow, Module.End.mul_apply, hpow a, map_smul, hk',
      MonoidHom.pow_apply, Units.val_pow_eq_pow_val, ← ha, ← pow_mul, ← pow_mul, mul_comm]
  · intro w hw
    -- the numerator acts by `|H|` on a `χ^n`-eigenvector
    have hn' : homPullback (MarkedOccurrenceData.numerator s (row(j))).hom 1 =
        ∑ h, (MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
            (expansion.character (row(j)).val) h : ℚ) •
          curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
            (markedPrintedGeometricPrymFamily.cover s).holomorphic_action h⁻¹ :=
      CyclotomicNumeratorDeck.numerator_pullback _ _ _
    have hNC : (homPullback (MarkedOccurrenceData.numerator s (row(j))).hom 1).baseChange ℂ =
        ∑ h, (MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
            (expansion.character (row(j)).val) h : ℚ) • ρ h⁻¹ := by
      rw [hn']
      refine (map_sum (LinearMap.baseChangeHom ℚ ℂ _ _) _ Finset.univ).trans
        (Finset.sum_congr rfl fun h _ => ?_)
      change ((MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
            (expansion.character (row(j)).val) h : ℚ) •
          curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
            (markedPrintedGeometricPrymFamily.cover s).holomorphic_action h⁻¹).baseChange ℂ = _
      rw [LinearMap.baseChange_smul, hρ, curveJacobian_algebraicDeck_pullback]
    have hNw : (homPullback (MarkedOccurrenceData.numerator s (row(j))).hom 1).baseChange ℂ w =
        (Nat.card (expansion.subgroup (row(j)).val) : ℂ) • w := by
      rw [hNC, LinearMap.sum_apply,
        ← Fintype.sum_subtype_add_sum_subtype (fun h => h ∈ expansion.subgroup (row(j)).val)]
      have h0 : ∑ h : {h // h ∉ expansion.subgroup (row(j)).val},
          ((MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
            (expansion.character (row(j)).val) h : ℚ) • ρ (h : PrintedReflectionGroup)⁻¹) w =
          0 := Finset.sum_eq_zero fun h _ => by
        rw [LinearMap.smul_apply, Prop46TailEigen.cyclotomicCoefficient_of_not_mem _ _ h.2,
          Int.cast_zero, zero_smul]
      rw [h0, add_zero]
      have h1 : ∀ h : expansion.subgroup (row(j)).val,
          ((MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
            (expansion.character (row(j)).val) h : ℚ) • ρ (h : PrintedReflectionGroup)⁻¹) w =
          ((MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
            (expansion.character (row(j)).val) h : ℂ) *
            (((expansion.character (row(j)) h : ℂˣ) : ℂ) ^ n)⁻¹) • w := by
        intro h
        rw [LinearMap.smul_apply,
          show (h : PrintedReflectionGroup)⁻¹ = ((h⁻¹ : expansion.subgroup (row(j)).val) :
            PrintedReflectionGroup) from rfl, hw h⁻¹, MonoidHom.pow_apply, map_inv, inv_pow,
          Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Int.cast_smul_eq_zsmul ℚ,
          ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
      rw [Finset.sum_congr rfl fun h _ => h1 h, ← Finset.sum_smul]
      congr 1
      exact Prop46TailEigen.cyclotomicCoefficient_character_sum _ _ hn
    -- hence it lies in the image of the quotient pullback
    have hrange : LinearMap.range (homPullback (markedComplementQuotient s j).map.hom 1) =
        LinearMap.ker (homPullback (AbelianQuotient.projectorDifference
          (MarkedOccurrenceData.numerator s (row(j)))
          (Nat.card (expansion.subgroup (row(j)).val))).hom 1) := by
      rw [(markedComplementQuotient_h1 s j).2, markedOrderedComplements_eq,
        AbelianQuotient.ker_imageSubvariety_inclusion_pullback]
    have hmem : w ∈ LinearMap.range
        ((homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ) := by
      rw [m2_range_baseChange, hrange, ← m2_ker_baseChange,
        LinearMap.mem_ker, AbelianQuotient.projectorDifference_pullback,
        LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_id,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hNw,
        Nat.cast_smul_eq_nsmul ℚ, Nat.cast_smul_eq_nsmul ℂ, sub_self]
    obtain ⟨y, rfl⟩ := hmem
    refine ⟨y, ?_, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
    apply hinj
    rw [← LinearMap.comp_apply, ← hgen, LinearMap.comp_apply, hw (canonicalGenerator j),
      map_smul, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    rfl

#print axioms Prop46TailEigen.cyclotomicCoefficient_character_sum
#print axioms Prop46TailEigen.deck_ker_comp_pullback
#print axioms tailEigenspace_map_pullback

end Prop46

end HodgeLean.Foundations.Program.G34Native
