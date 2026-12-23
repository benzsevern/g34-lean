module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Representation.IsotypicVanishing
public import HodgeLean.Foundations.Library.NumberTheory.EisensteinRootOfUnity
public import HodgeLean.Foundations.Program.G34Native.CurveSingularGroupRing
public import HodgeLean.Foundations.Program.G34Native.PrintedFactorRank
public import HodgeLean.Foundations.Program.G34Native.PrintedQuadraticSupport
public import HodgeLean.Foundations.Program.G34Native.PrintedQuadraticScalars

@[expose] public section

/-! # Proof obligations for `PrintedCentralFactorScalar`

One target per statement of the specification `PrintedCentralFactorScalar`, the split of leaf 5c
(`printed_central_factor_scalar_aux` of `MarkedReferenceAppendixCells`): the period-lattice
vanishing of a group-ring element that vanishes on the representation of a curve factor and on
its conjugate, the quadratic entries of the printed matrices, the sixth roots of unity among the
quadratic numbers, the scalar of a central element on the printed representation, the central
element on the singular image of the printed factor as a signed power of the central word, and
the central word on that image as `(J - 1) / 2`.
-/

set_option maxHeartbeats 400000
noncomputable section
open scoped TensorProduct
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Papers HodgeLean.RealDefs

namespace HodgeLean.Foundations.Program.G34Native.PrintedCentralFactorScalar

/-- A complex number of the form `x + y ω` with `x y : ℚ` and `ω = skelg34_omega`.
Source: G34 v1.5, Appendix A (`K = ℚ(ω)`, the field of the printed matrices). -/
def IsQuadraticEntry (z : ℂ) : Prop :=
  ∃ x y : ℚ, z = (x : ℂ) + (y : ℂ) * skelg34_omega

theorem isQuadraticEntry_ratCast (q : ℚ) : IsQuadraticEntry (q : ℂ) := ⟨q, 0, by simp⟩

theorem isQuadraticEntry_zero : IsQuadraticEntry 0 := ⟨0, 0, by simp⟩

theorem isQuadraticEntry_one : IsQuadraticEntry 1 := ⟨1, 0, by simp⟩

theorem isQuadraticEntry_omega : IsQuadraticEntry skelg34_omega := ⟨0, 1, by simp⟩

theorem isQuadraticEntry_add {a b : ℂ} (ha : IsQuadraticEntry a) (hb : IsQuadraticEntry b) :
    IsQuadraticEntry (a + b) := by
  obtain ⟨x, y, rfl⟩ := ha
  obtain ⟨x', y', rfl⟩ := hb
  exact ⟨x + x', y + y', by push_cast; ring⟩

theorem isQuadraticEntry_neg {a : ℂ} (ha : IsQuadraticEntry a) : IsQuadraticEntry (-a) := by
  obtain ⟨x, y, rfl⟩ := ha
  exact ⟨-x, -y, by push_cast; ring⟩

theorem isQuadraticEntry_sub {a b : ℂ} (ha : IsQuadraticEntry a) (hb : IsQuadraticEntry b) :
    IsQuadraticEntry (a - b) := by
  obtain ⟨x, y, rfl⟩ := ha
  obtain ⟨x', y', rfl⟩ := hb
  exact ⟨x - x', y - y', by push_cast; ring⟩

theorem isQuadraticEntry_mul {a b : ℂ} (ha : IsQuadraticEntry a) (hb : IsQuadraticEntry b) :
    IsQuadraticEntry (a * b) := by
  obtain ⟨x, y, rfl⟩ := ha
  obtain ⟨x', y', rfl⟩ := hb
  refine ⟨x * x' - y * y', x * y' + y * x' - y * y', ?_⟩
  push_cast
  linear_combination ((y : ℂ) * (y' : ℂ)) * g34h_omega_sq_add

theorem isQuadraticEntry_sum {ι : Type} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, IsQuadraticEntry (f i)) : IsQuadraticEntry (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsQuadraticEntry (fun _ _ ↦ isQuadraticEntry_add) isQuadraticEntry_zero h

/-- The entries of the printed roots and of their conjugates lie in `ℚ(ω)`.
Source: G34 v1.5, Appendix A, paragraph "The tuple" (entries in `ℤ[ω]`). -/
theorem isQuadraticEntry_root (i : Fin 10) (k : Fin 6) :
    IsQuadraticEntry (g34h_root skelg34_omega i k) ∧
      IsQuadraticEntry (g34h_root (-1 - skelg34_omega) i k) := by
  have rootEntry (w : ℂ) (hw : IsQuadraticEntry w) : IsQuadraticEntry (g34h_root w i k) := by
    have hnegOne := isQuadraticEntry_neg isQuadraticEntry_one
    have hneg := isQuadraticEntry_neg hw
    have hadd := isQuadraticEntry_add isQuadraticEntry_one hw
    have hsub := isQuadraticEntry_sub hnegOne hw
    fin_cases i <;> fin_cases k <;>
      simp only [g34h_root, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
      first
      | exact isQuadraticEntry_zero
      | exact isQuadraticEntry_one
      | exact hnegOne
      | exact hw
      | exact hneg
      | exact hadd
      | exact hsub
  exact ⟨rootEntry _ isQuadraticEntry_omega,
    rootEntry _ (isQuadraticEntry_sub (isQuadraticEntry_neg isQuadraticEntry_one)
      isQuadraticEntry_omega)⟩

/-- The entries of each printed reflection lie in `ℚ(ω)`.
Source: G34 v1.5, Appendix A (every `⟨v_i, v_i⟩` is 2 or 6). -/
theorem isQuadraticEntry_refl (i : Fin 10) (a b : Fin 6) :
    IsQuadraticEntry (g34h_refl skelg34_omega i a b) := by
  have hN : g34h_rootNorm skelg34_omega i =
      (((![6, 2, 2, 6, 6, 6, 2, 6, 2, 2] : Fin 10 → ℚ) i : ℚ) : ℂ) := by
    rw [g34h_rootNorm_eq_aux skelg34_omega g34h_omega_sq_add i]
    fin_cases i <;> simp
  rw [g34h_refl, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, hN, smul_eq_mul]
  apply isQuadraticEntry_sub
  · rw [Matrix.one_apply]
    split_ifs
    · exact isQuadraticEntry_one
    · exact isQuadraticEntry_zero
  · apply isQuadraticEntry_mul
    · have h2 := isQuadraticEntry_ratCast (2 / (![6, 2, 2, 6, 6, 6, 2, 6, 2, 2] : Fin 10 → ℚ) i)
      rw [Rat.cast_div, Rat.cast_ofNat] at h2
      exact h2
    · exact isQuadraticEntry_mul (isQuadraticEntry_root i a).1 (isQuadraticEntry_root i b).2

theorem isQuadraticEntry_matrix_mul {M N : Matrix (Fin 6) (Fin 6) ℂ}
    (hM : ∀ a b, IsQuadraticEntry (M a b)) (hN : ∀ a b, IsQuadraticEntry (N a b)) (a b : Fin 6) :
    IsQuadraticEntry ((M * N) a b) := by
  rw [Matrix.mul_apply]
  exact isQuadraticEntry_sum _ _ fun c _ ↦ isQuadraticEntry_mul (hM a c) (hN c b)

theorem curveFactor_groupEnd_eq_zero_aux {G : Type} [Group G] [Fintype G] {r : ℕ}
    (D : GaloisCurveCover G r) (B : CurveFactorData D) (a : G → ℤ)
    (ha : ∑ g, (a g : ℂ) • B.representation g = 0)
    (hb : ∑ g, (a g : ℂ) • HurwitzPrymRex_barRep B.representation g = 0)
    (x : b3_periodLattice ℂ D.C) :
    b4_groupEnd ℂ B.coefficient (b4_groupEnd ℂ a x) = 0 := by
  let L := b3_periodLattice ℂ D.C
  letI : Module.Finite ℤ L := b3_periodLattice_finite (by simp)
  letI : Module.Free ℤ L := b3_periodLattice_free
  have h := HodgeLean.Foundations.Representation.IsotypicVanishing.groupRing_comp_eq_zero_of_kills_other
    (curveComplexPeriodAction D) B.representation (HurwitzPrymRex_barRep B.representation)
    (fun g ↦ (B.coefficient g : ℂ)) (fun g ↦ (a g : ℂ)) B.kills_other ha hb
  change (∑ g, (B.coefficient g : ℂ) • b4_cplxAct ℂ (C := D.C) g) ∘ₗ
    (∑ g, (a g : ℂ) • b4_cplxAct ℂ (C := D.C) g) = 0 at h
  rw [← b4_cplxMap_groupEnd, ← b4_cplxMap_groupEnd] at h
  have hx := LinearMap.congr_fun h ((1 : ℂ) ⊗ₜ[ℤ] x)
  apply b2a_incl_injective
  simpa only [LinearMap.comp_apply, b2a_cplxMap_tmul, LinearMap.zero_apply,
    TensorProduct.tmul_zero] using hx

theorem printedMatrix_entry_quadratic_aux (g : PrintedReflectionGroup) (i j : Fin 6) :
    ∃ x y : ℚ, printedMatrix g i j = (x : ℂ) + (y : ℂ) * skelg34_omega := by
  have hG : ∀ M ∈ g34h_G, ∀ a b, IsQuadraticEntry (M a b) := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact isQuadraticEntry_refl k
    | one =>
      intro a b
      rw [Matrix.one_apply]
      split_ifs
      · exact isQuadraticEntry_one
      · exact isQuadraticEntry_zero
    | mul x y _ _ hx hy => exact isQuadraticEntry_matrix_mul hx hy
  have hmem : printedMatrix g ∈ g34h_G := by
    have h : printedMatrix g ∈ Set.range printedMatrix := ⟨g, rfl⟩
    rw [printedMatrix_range] at h
    exact h
  exact hG _ hmem i j

theorem quadratic_root_of_unity_aux (t : ℂ) (x y : ℚ)
    (ht : t = (x : ℂ) + (y : ℂ) * skelg34_omega) (m : ℕ) (hm : 0 < m) (h1 : t ^ m = 1) :
    ∃ n : ℕ, t = (-skelg34_omega) ^ n :=
  HodgeLean.Foundations.NumberTheory.EisensteinRootOfUnity.eq_neg_omega_pow_of_pow_eq_one
    t x y ht m hm h1

theorem printedRepresentation_central_aux (c : PrintedReflectionGroup)
    (hc : ∀ g, c * g = g * c) :
    ∃ n : ℕ, printedRepresentation c = (-skelg34_omega) ^ n • LinearMap.id := by
  have : printedRepresentation.IsIrreducible := printedRepresentation_irreducible
  obtain ⟨t, ht⟩ :=
    HodgeLean.Foundations.Representation.IsotypicVanishing.central_scalar_of_irreducible
      printedRepresentation c hc
  have hentry : ∀ (g : PrintedReflectionGroup) (s : ℂ),
      printedRepresentation g = s • LinearMap.id → printedMatrix g 0 0 = s := by
    intro g s hs
    have h := congrArg (fun f : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) ↦ f (Pi.single 0 1) 0) hs
    simpa [printedRepresentation_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using h
  have hcn : ∀ n : ℕ, printedRepresentation (c ^ n) = t ^ n • LinearMap.id := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, map_one, pow_zero, one_smul] <;> rfl
    | succ n ih =>
      rw [pow_succ, map_mul, ih, ht, pow_succ]
      apply LinearMap.ext
      intro v
      change t ^ n • (t • v) = (t ^ n * t) • v
      exact (mul_smul _ _ _).symm
  have hpow : t ^ orderOf c = 1 := by
    have h := hentry _ _ (hcn (orderOf c))
    rw [pow_orderOf_eq_one, map_one, Matrix.one_apply_eq] at h
    exact h.symm
  obtain ⟨x, y, hxy⟩ := printedMatrix_entry_quadratic_aux c 0 0
  obtain ⟨n, hn⟩ := quadratic_root_of_unity_aux t x y (by rw [← hentry c t ht, hxy])
    (orderOf c) (orderOf_pos c) hpow
  exact ⟨n, by rw [ht, hn]⟩

private theorem sum_single_sub_zsmul {G A : Type*} [Fintype G] [DecidableEq G]
    [AddCommGroup A] (f : G → A) (c z : G) (k : ℤ) :
    (∑ g, ((if g = c then (1 : ℤ) else 0) - (if g = z then k else 0)) • f g) = f c - k • f z := by
  simp only [sub_smul, Finset.sum_sub_distrib, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem iterate_pairing {G A X R : Type*} [Monoid G] [AddCommMonoid X]
    (pair : A → X → R) (pull : A → A) (σ : G →* AddMonoid.End X) (z : G)
    (h : ∀ a x, pair (pull a) x = pair a (σ z x))
    (n : ℕ) (a : A) (x : X) :
    pair (pull^[n] a) x = pair a (σ (z ^ n) x) := by
  induction n generalizing a with
  | zero => rw [Function.iterate_zero_apply, pow_zero, map_one]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, h, pow_succ', map_mul]
    rfl

private theorem character_eq_zero_of_projector_eq_zero {X : Type*} [AddCommGroup X]
    (χ : X →+ ℚ) (E : AddMonoid.End X) (d : ℕ) (hd : d ≠ 0)
    (he : ∀ y, χ (E y) = d • χ y) (x : X) (hx : E x = 0) : χ x = 0 := by
  have hh := he x
  rw [hx, map_zero, ← Nat.cast_smul_eq_nsmul ℚ] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_left (Nat.cast_ne_zero.mpr hd)

private theorem integralAction_cubic_apply {G X : Type} [Group G] [Fintype G]
    [AddCommGroup X] (σ : G →* AddMonoid.End X) (a : G → ℤ) (z : G)
    (hz : ∀ g, g * z = z * g)
    (h : (1 + σ z + (σ z) ^ 2) * integralAction σ a = 0) (x : X) :
    integralAction σ a (x + σ z x + (σ z ^ 2) x) = 0 := by
  let E := integralAction σ a
  let f := σ z
  have hcomm : Commute E f := by
    change Commute (∑ g, a g • σ g) f
    refine Commute.sum_left _ _ _ fun g _ ↦ ?_
    have hg : Commute (σ g) f := (show Commute g z from hz g).map σ
    change (a g • σ g) * f = f * (a g • σ g)
    rw [smul_mul_assoc, mul_smul_comm, hg.eq]
  have hpoly : Commute E (1 + f + f ^ 2) :=
    ((Commute.one_right E).add_right hcomm).add_right (hcomm.pow_right 2)
  have hh := DFunLike.congr_fun (hpoly.eq.trans h) x
  exact hh

private theorem character_eq_zsmul_of_sub_eq_zero {X : Type*} [AddCommGroup X]
    (χ : X →+ ℚ) (c z : X) (k : ℤ) (h : χ (c - k • z) = 0) :
    χ c = (k : ℚ) • χ z := by
  rw [map_sub, map_zsmul, sub_eq_zero, ← Int.cast_smul_eq_zsmul ℚ] at h
  exact h

private theorem character_quadratic_of_cubic {X : Type*} [AddCommGroup X]
    (χ : X →+ ℚ) (x y z : X) (h : χ (x + y + z) = 0) :
    (2 : ℚ) • χ y = χ (y - z) - χ x := by
  rw [map_add, map_add] at h
  rw [map_sub, smul_eq_mul]
  linarith only [h]

private theorem printedRepresentation_sub_power (c : PrintedReflectionGroup) (n : ℕ)
    (hn : printedRepresentation c = (-skelg34_omega) ^ n • LinearMap.id) :
    printedRepresentation c - ((-1 : ℤ) ^ n) •
      printedRepresentation (printedQuadraticScalar ^ n) = 0 := by
  let z := printedQuadraticScalar
  let k : ℤ := (-1) ^ n
  have hz : printedRepresentation (z ^ n) = skelg34_omega ^ n • LinearMap.id := by
    rw [map_pow]
    change printedRepresentation printedQuadraticScalar ^ n = _
    rw [printedRepresentation_scalar]
    clear hn k
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul] <;> rfl
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      apply LinearMap.ext
      intro v
      change skelg34_omega ^ n • (skelg34_omega • v) =
        (skelg34_omega ^ n * skelg34_omega) • v
      exact (mul_smul _ _ _).symm
  have hdiff : printedRepresentation c - k • printedRepresentation (z ^ n) = 0 := by
    rw [hn, hz, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, sub_eq_zero]
    rw [show (-skelg34_omega) = (-1 : ℂ) * skelg34_omega by simp, mul_pow]
    simp only [k, Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact hdiff

private theorem bar_sum_eq_zero {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (a : G → ℤ)
    (ha : ∑ g, (a g : ℂ) • ρ g = 0) :
    ∑ g, (a g : ℂ) • HurwitzPrymRex_barRep ρ g = 0 := by
  apply LinearMap.ext
  intro v
  apply HurwitzPrymRex_Bar.ext
  change HurwitzPrymRex_Bar.addEquiv
    ((∑ g, (a g : ℂ) • HurwitzPrymRex_barRep ρ g) v) = _
  have hv := LinearMap.congr_fun ha v.val
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Int.cast_smul_eq_zsmul,
    map_sum, map_zsmul, LinearMap.zero_apply] at hv ⊢
  exact hv

private theorem deck_period_action_from_vanishing {G : Type} [Group G] [Fintype G] {r : ℕ}
    (D : GaloisCurveCover G r) (B : CurveFactorData D)
    (c z : G) (n : ℕ) [DecidableEq G]
    (ha : ∑ g, (↑((if g = c then 1 else 0) -
      (if g = z ^ n then (-1 : ℤ) ^ n else 0) : ℤ) : ℂ) • B.representation g = 0)
    (v : HQ (B.fiber D).X 1) :
    let pull (g : G) := cohomologyMap ℚ 1
      (TopCat.ofHom ⟨fun x : D.C ↦ g • x, (D.holomorphic_action g).continuous⟩)
    pull c (B.toSingularH1 D v) =
      ((-1 : ℚ) ^ n) • (⇑(pull z))^[n] (B.toSingularH1 D v) := by
  let k : ℤ := (-1) ^ n
  let a : G → ℤ := fun g ↦ (if g = c then 1 else 0) - (if g = z ^ n then k else 0)
  have hb := bar_sum_eq_zero B.representation a ha
  let u := B.toSingularH1 D v
  let pull (g : G) := cohomologyMap ℚ 1
    (TopCat.ofHom ⟨fun x : D.C ↦ g • x, (D.holomorphic_action g).continuous⟩)
  change pull c u = ((-1 : ℚ) ^ n) • (⇑(pull z))^[n] u
  have hiter := iterate_pairing (fun α x ↦ curveSingularPeriods D α x)
    (⇑(pull z)) (curvePeriodAction D) z (curveSingularPeriods_deck D z) n u
  have he := (B.mem_singularH1_range_iff D u).mp ⟨v, rfl⟩
  apply (curveSingularPeriods D).injective
  apply AddMonoidHom.ext
  intro x
  have hx := curveFactor_groupEnd_eq_zero_aux D B a ha hb x
  have hzero := character_eq_zero_of_projector_eq_zero
    (curveSingularPeriods D u) (b4_groupEnd ℂ B.coefficient)
    B.denominator B.denominator_ne_zero he (b4_groupEnd ℂ a x) hx
  have hl : b4_groupEnd ℂ (C := D.C) a =
      curvePeriodAction D c - k • curvePeriodAction D (z ^ n) :=
    sum_single_sub_zsmul (curvePeriodAction D) c (z ^ n) k
  have hzero' : curveSingularPeriods D u
      (curvePeriodAction D c x - k • curvePeriodAction D (z ^ n) x) = 0 :=
    (congrArg (fun E : AddMonoid.End (b3_periodLattice ℂ D.C) ↦
      curveSingularPeriods D u (E x)) hl).symm.trans hzero
  have hresult := character_eq_zsmul_of_sub_eq_zero (curveSingularPeriods D u)
    (curvePeriodAction D c x) (curvePeriodAction D (z ^ n) x) k hzero'
  let P := curveSingularPeriods D
  have hk : (k : ℚ) = (-1 : ℚ) ^ n := by
    simp only [k, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hscalar :
      P (((-1 : ℚ) ^ n) • (⇑(pull z))^[n] u) x =
        ((-1 : ℚ) ^ n) • P ((⇑(pull z))^[n] u) x :=
    DFunLike.congr_fun (map_smul P ((-1 : ℚ) ^ n) ((⇑(pull z))^[n] u)) x
  calc
    P (pull c u) x = P u (curvePeriodAction D c x) :=
      curveSingularPeriods_deck D c u x
    _ = (k : ℚ) • P u (curvePeriodAction D (z ^ n) x) := hresult
    _ = ((-1 : ℚ) ^ n) • P ((⇑(pull z))^[n] u) x := by rw [hk, hiter x]
    _ = _ := hscalar.symm

theorem printed_singular_central_power_aux {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r) (c : PrintedReflectionGroup)
    (hc : ∀ g, c * g = g * c) :
    ∃ n : ℕ, ∀ v : HQ ((printedCurveFactor D).fiber D).X 1,
      cohomologyMap ℚ 1 (TopCat.ofHom
          ⟨fun x : D.C => c • x, (D.holomorphic_action c).continuous⟩)
          ((printedCurveFactor D).toSingularH1 D v) =
        ((-1 : ℚ) ^ n) • (⇑(cohomologyMap ℚ 1 (TopCat.ofHom
          ⟨fun x : D.C => printedQuadraticScalar • x,
            (D.holomorphic_action printedQuadraticScalar).continuous⟩)))^[n]
          ((printedCurveFactor D).toSingularH1 D v) := by
  classical
  obtain ⟨n, hn⟩ := printedRepresentation_central_aux c hc
  refine ⟨n, deck_period_action_from_vanishing D (printedCurveFactor D) c printedQuadraticScalar n ?_⟩
  let z := printedQuadraticScalar
  let k : ℤ := (-1) ^ n
  let a : PrintedReflectionGroup → ℤ := fun g ↦ (if g = c then 1 else 0) - (if g = z ^ n then k else 0)
  change ∑ g, (a g : ℂ) • printedRepresentation g = 0
  have h := sum_single_sub_zsmul printedRepresentation c (z ^ n) k
  simpa only [Int.cast_smul_eq_zsmul] using
    h.trans (printedRepresentation_sub_power c n hn)

private theorem printed_quadratic_periods {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r)
    (v : HQ ((printedCurveFactor D).fiber D).X 1) (x : b3_periodLattice ℂ D.C) :
    let u := (printedCurveFactor D).toSingularH1 D v
    (2 : ℚ) • curveSingularPeriods D u (curvePeriodAction D printedQuadraticScalar x) =
      curveSingularPeriods D u (b4_groupEnd ℂ printedQuadraticCoefficient x) -
        curveSingularPeriods D u x := by
  let B := printedCurveFactor D
  let u := B.toSingularH1 D v
  let f := curvePeriodAction D printedQuadraticScalar
  have he := (B.mem_singularH1_range_iff D u).mp ⟨v, rfl⟩
  have hc : b4_groupEnd ℂ B.coefficient (x + f x + (f ^ 2) x) = 0 :=
    integralAction_cubic_apply (curvePeriodAction D) printedPrimitiveCoefficient
      printedQuadraticScalar (fun g ↦ (printedQuadraticScalar_central g).symm)
      (printedPrimitiveCoefficient_cubic_action (curvePeriodAction D)) x
  have hsum := character_eq_zero_of_projector_eq_zero
    (curveSingularPeriods D u) (b4_groupEnd ℂ B.coefficient)
    B.denominator B.denominator_ne_zero he (x + f x + (f ^ 2) x) hc
  have hh := character_quadratic_of_cubic (curveSingularPeriods D u)
    x (f x) ((f ^ 2) x) hsum
  have hq : b4_groupEnd ℂ (C := D.C) printedQuadraticCoefficient x = f x - (f ^ 2) x :=
    DFunLike.congr_fun (printedQuadraticCoefficient_cubic D) x
  let χ : b3_periodLattice ℂ D.C →+ ℚ := curveSingularPeriods D u
  have hd : χ (f x - (f ^ 2) x) = χ (b4_groupEnd ℂ printedQuadraticCoefficient x) :=
    congrArg (fun y : b3_periodLattice ℂ D.C ↦ χ y) hq.symm
  exact hh.trans (congrArg (fun t : ℚ ↦ t - χ x) hd)

theorem printed_singular_quadraticScalar_aux {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r)
    (v : HQ ((printedCurveFactor D).fiber D).X 1) :
    (2 : ℚ) • cohomologyMap ℚ 1 (TopCat.ofHom
          ⟨fun x : D.C => printedQuadraticScalar • x,
            (D.holomorphic_action printedQuadraticScalar).continuous⟩)
          ((printedCurveFactor D).toSingularH1 D v) =
      (printedCurveFactor D).toSingularH1 D (((printedCurveFactor D).fiber D).W.J v) -
        (printedCurveFactor D).toSingularH1 D v := by
  let B := printedCurveFactor D
  let u := B.toSingularH1 D v
  let z := printedQuadraticScalar
  let pull := cohomologyMap ℚ 1
    (TopCat.ofHom ⟨fun x : D.C ↦ z • x, (D.holomorphic_action z).continuous⟩)
  let P := curveSingularPeriods D
  let q := curveSingularGroupRing D B.quadratic_coefficient u
  have hJ : B.toSingularH1 D ((B.fiber D).W.J v) = q :=
    (B.toSingularH1_quadratic D v).trans
      (DFunLike.congr_fun (B.singularQuadratic_eq_groupRing D) u)
  change (2 : ℚ) • pull u = B.toSingularH1 D ((B.fiber D).W.J v) - u
  rw [hJ]
  apply P.injective
  apply AddMonoidHom.ext
  intro x
  have hs : P ((2 : ℚ) • pull u) x = (2 : ℚ) • P (pull u) x :=
    DFunLike.congr_fun (map_smul P (2 : ℚ) (pull u)) x
  have hsub : P (q - u) x = P q x - P u x :=
    DFunLike.congr_fun (map_sub P q u) x
  have hq : P q x = P u (b4_groupEnd ℂ B.quadratic_coefficient x) :=
    curveSingularPeriods_groupRing D B.quadratic_coefficient u x
  calc
    P ((2 : ℚ) • pull u) x = (2 : ℚ) • P (pull u) x := hs
    _ = (2 : ℚ) • P u (curvePeriodAction D z x) :=
      congrArg ((2 : ℚ) • ·) (curveSingularPeriods_deck D z u x)
    _ = P u (b4_groupEnd ℂ B.quadratic_coefficient x) - P u x :=
      printed_quadratic_periods D v x
    _ = P q x - P u x := congrArg (fun t : ℚ ↦ t - P u x) hq.symm
    _ = _ := hsub.symm

end HodgeLean.Foundations.Program.G34Native.PrintedCentralFactorScalar
