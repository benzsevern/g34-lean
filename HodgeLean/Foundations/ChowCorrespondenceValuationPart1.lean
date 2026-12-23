module

public import HodgeLean.Foundations.Library.Mathlib.CyclePushforwardCore
public import HodgeLean.Foundations.Library.Curves.CurveValuation

@[expose] public section

/-! # Orders of vanishing as sums over valuations

Helpers for rational equivalence, pure commutative algebra. For a local domain `O` with
an algebra map to a field `F`, `a2r_Dom O F` is the set of proper valuation subrings of `F`
dominating `O`, `a2r_resDeg O v` the residue degree of `v` over `O` and `a2r_vord v x` the
integer order of `x` at a discrete valuation subring `v`. A prime `P` of a domain `R` whose
localization is a DVR gives the valuation subring `a2r_locVal P`; every proper valuation subring
containing `R` and centred at `P` equals it.
-/

noncomputable section
open IsLocalRing HodgeLean.Foundations.Curves

namespace HodgeLean.Adapters

/-! ## Integer orders, dominating valuation subrings and residue degrees -/

/-- The integer-valued order of vanishing `Ring.ordFrac` on the fraction field of a
one-dimensional Noetherian domain, with the junk value `0` at `0`. On a stalk of a scheme it is
Mathlib's `Scheme.ord`.
Source: Fulton, *Intersection Theory*, second edition, §1.2; Stacks Project, Tag 02MD. -/
def a2r_ordZ (R K : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [Field K] [Algebra R K] [IsFractionRing R K] (x : K) : ℤ :=
  Multiplicative.toAdd ((Ring.ordFrac R x).unzeroD 1)

open Classical in
/-- The order of `x` at a discrete valuation subring `v` of `F` (junk value `0` when `v` is not a
DVR).
Source: Fulton, *Intersection Theory*, second edition, §1.2. -/
def a2r_vord {F : Type*} [Field F] (v : ValuationSubring F) (x : F) : ℤ :=
  if h : IsDiscreteValuationRing v then haveI := h; a2r_ordZ v F x else 0

/-- The condition that `v` contains the image of `O` and that the maximal ideal of `O` maps into
the maximal ideal of `v`. -/
def a2r_Dominates (O : Type*) [CommRing O] [IsLocalRing O] {F : Type*} [Field F] [Algebra O F]
    (v : ValuationSubring F) : Prop :=
  ∀ a : O, algebraMap O F a ∈ v ∧ (a ∈ maximalIdeal O → v.valuation (algebraMap O F a) < 1)

/-- The proper valuation subrings of `F` dominating the local ring `O`.
Source: Zariski–Samuel, *Commutative Algebra* II, Chapter VI, §2 (centres of valuations). -/
def a2r_Dom (O F : Type*) [CommRing O] [IsLocalRing O] [Field F] [Algebra O F] :
    Set (ValuationSubring F) :=
  {v | v ≠ ⊤ ∧ a2r_Dominates O v}

/-- The ring map from `O` to a valuation subring containing its image. -/
def a2r_domHom {O F : Type*} [CommRing O] [Field F] [Algebra O F] (v : ValuationSubring F)
    (h : ∀ a : O, algebraMap O F a ∈ v) : O →+* v :=
  (algebraMap O F).codRestrict v h

theorem a2r_domHom_isLocalHom {O F : Type*} [CommRing O] [IsLocalRing O] [Field F] [Algebra O F]
    (v : ValuationSubring F) (h : a2r_Dominates O v) :
    IsLocalHom (a2r_domHom v fun a => (h a).1) := by
  constructor
  intro a ha
  by_contra hna
  have h1 := (h a).2 hna
  rw [ValuationSubring.valuation_eq_one_iff] at ha
  exact absurd ha (ne_of_lt h1)

open Classical in
/-- The residue degree `[κ(v) : κ(O)]` of a valuation subring `v` dominating `O` (junk value `0`
otherwise, and `0` when the extension is infinite).
Source: Zariski–Samuel, *Commutative Algebra* II, Chapter VI, §11. -/
def a2r_resDeg (O : Type*) [CommRing O] [IsLocalRing O] {F : Type*} [Field F] [Algebra O F]
    (v : ValuationSubring F) : ℕ :=
  if h : a2r_Dominates O v then
    haveI := a2r_domHom_isLocalHom v h
    letI := (ResidueField.map (a2r_domHom v fun a => (h a).1)).toAlgebra
    Module.finrank (ResidueField O) (ResidueField v)
  else 0

theorem a2r_resDeg_of {O : Type*} [CommRing O] [IsLocalRing O] {F : Type*} [Field F]
    [Algebra O F] (v : ValuationSubring F) (h : a2r_Dominates O v) :
    a2r_resDeg O v = (haveI := a2r_domHom_isLocalHom v h
      letI := (ResidueField.map (a2r_domHom v fun a => (h a).1)).toAlgebra
      Module.finrank (ResidueField O) (ResidueField v)) :=
  dite_eq_left h

/-! ## Elementary facts on valuation subrings -/

/-- For `y ≠ 0`, `v(y) < 1` exactly when `y ∈ v` and `y⁻¹ ∉ v`. -/
theorem a2r_valuation_lt_one_iff {F : Type*} [Field F] (v : ValuationSubring F) {y : F}
    (hy : y ≠ 0) : v.valuation y < 1 ↔ y ∈ v ∧ y⁻¹ ∉ v := by
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff,
    map_inv₀]
  have h0 : v.valuation y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  constructor
  · intro h
    refine ⟨h.le, fun h' => ?_⟩
    exact absurd h (not_lt.mpr ((inv_le_one₀ (pos_iff_ne_zero.mpr h0)).mp h'))
  · rintro ⟨h1, h2⟩
    refine lt_of_le_of_ne h1 fun h => h2 ?_
    rw [h, inv_one]

/-- A valuation subring containing all of `F` is `⊤`. -/
theorem a2r_eq_top_of_forall_mem {F : Type*} [Field F] (v : ValuationSubring F)
    (h : ∀ x : F, x ∈ v) : v = ⊤ :=
  eq_top_iff.mpr fun x _ => h x

/-- Two valuation subrings `u ≤ w` of `F` such that every element of the maximal ideal of `u`
is a non-unit of `w` are equal. -/
theorem a2r_eq_of_le_of_dominates {F : Type*} [Field F] (u w : ValuationSubring F) (hle : u ≤ w)
    (hdom : ∀ x : F, x ≠ 0 → u.valuation x < 1 → w.valuation x < 1) : u = w := by
  refine le_antisymm hle fun x hx => ?_
  by_contra hxu
  have hx0 : x ≠ 0 := by rintro rfl; exact hxu u.zero_mem
  have hinv : x⁻¹ ∈ u := (u.mem_or_inv_mem x).resolve_left hxu
  have hlt : u.valuation x⁻¹ < 1 := by
    rw [a2r_valuation_lt_one_iff u (inv_ne_zero hx0), inv_inv]
    exact ⟨hinv, hxu⟩
  have := hdom x⁻¹ (inv_ne_zero hx0) hlt
  rw [a2r_valuation_lt_one_iff w (inv_ne_zero hx0), inv_inv] at this
  exact this.2 hx

/-! ## Localizations at primes as valuation subrings -/

section loc

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]

/-- The localization of `R` at a prime, as a subalgebra of the fraction field `F`. -/
def a2r_locSub (P : Ideal R) [P.IsPrime] : Subalgebra R F :=
  Localization.subalgebra.ofField F P.primeCompl P.primeCompl_le_nonZeroDivisors

instance a2r_locSub_algebra (P : Ideal R) [P.IsPrime] : Algebra R (a2r_locSub (F := F) P) :=
  Subalgebra.algebra _

instance a2r_locSub_isLocalization (P : Ideal R) [P.IsPrime] :
    IsLocalization.AtPrime (a2r_locSub (F := F) P) P :=
  Localization.subalgebra.isLocalization_ofField F P.primeCompl P.primeCompl_le_nonZeroDivisors

instance a2r_locSub_isLocalRing (P : Ideal R) [P.IsPrime] :
    IsLocalRing (a2r_locSub (F := F) P) :=
  IsLocalization.AtPrime.isLocalRing _ P

theorem a2r_mem_locSub (P : Ideal R) [P.IsPrime] {x : F} :
    x ∈ a2r_locSub P ↔ ∃ (a s : R) (_ : s ∈ P.primeCompl),
      x = algebraMap R F a * (algebraMap R F s)⁻¹ := Iff.rfl

/-- The localization at a prime whose localization is a valuation ring, as a valuation subring
of `F`. -/
def a2r_locVal (P : Ideal R) [P.IsPrime] (hP : IsDiscreteValuationRing (a2r_locSub (F := F) P)) :
    ValuationSubring F :=
  have := hP
  valuationSubringOfFractionRing (a2r_locSub (F := F) P) F

theorem a2r_mem_locVal (P : Ideal R) [P.IsPrime]
    (hP : IsDiscreteValuationRing (a2r_locSub (F := F) P)) {x : F} :
    x ∈ a2r_locVal P hP ↔ x ∈ a2r_locSub P := by
  have := hP
  rw [a2r_locVal, mem_valuationSubringOfFractionRing]
  exact ⟨fun ⟨r, hr⟩ => hr ▸ r.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

theorem a2r_algebraMap_mem_locSub (P : Ideal R) [P.IsPrime] (a : R) :
    algebraMap R F a ∈ a2r_locSub P :=
  (a2r_mem_locSub P).mpr ⟨a, 1, P.primeCompl.one_mem, by simp⟩

/-- For `a ≠ 0` in `R`: `a ∈ P` exactly when `a⁻¹` is not in the localization at `P`. -/
theorem a2r_mem_prime_iff (P : Ideal R) [P.IsPrime] {a : R} (ha : a ≠ 0) :
    a ∈ P ↔ (algebraMap R F a)⁻¹ ∉ a2r_locSub P := by
  have ha' : algebraMap R F a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr ha
  constructor
  · intro haP h
    have hu : IsUnit (algebraMap R (a2r_locSub (F := F) P) a) := by
      refine IsUnit.of_mul_eq_one (⟨_, h⟩ : a2r_locSub (F := F) P) (Subtype.ext ?_)
      change algebraMap R F a * (algebraMap R F a)⁻¹ = 1
      rw [mul_inv_cancel₀ ha']
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (a2r_locSub (F := F) P) P a).mp hu haP
  · intro h
    by_contra haP
    have hu := (IsLocalization.AtPrime.isUnit_to_map_iff (a2r_locSub (F := F) P) P a).mpr haP
    apply h
    have h1 : algebraMap _ F (algebraMap R (a2r_locSub (F := F) P) a) *
        algebraMap _ F (↑hu.unit⁻¹ : a2r_locSub (F := F) P) = 1 := by
      rw [← map_mul, IsUnit.mul_val_inv, map_one]
    have h2 := (eq_inv_of_mul_eq_one_right h1).symm
    change (algebraMap R F a)⁻¹ = _ at h2
    rw [h2]
    exact (↑hu.unit⁻¹ : a2r_locSub (F := F) P).2

/-- The prime is recovered from its valuation subring. -/
theorem a2r_locVal_injective {P Q : Ideal R} [P.IsPrime] [Q.IsPrime]
    (hP : IsDiscreteValuationRing (a2r_locSub (F := F) P))
    (hQ : IsDiscreteValuationRing (a2r_locSub (F := F) Q))
    (h : a2r_locVal P hP = a2r_locVal Q hQ) : P = Q := by
  ext a
  by_cases ha : a = 0
  · simp [ha]
  rw [a2r_mem_prime_iff (F := F) P ha, a2r_mem_prime_iff (F := F) Q ha, ← a2r_mem_locVal P hP,
    ← a2r_mem_locVal Q hQ, h]

/-- **Central lemma.** A proper valuation subring of `F` containing `R`, in which every element
outside `P` is a unit, is the localization of `R` at `P`, provided this localization is a DVR.
Source: Atiyah–Macdonald, Proposition 5.18 and Theorem 9.2. -/
theorem a2r_eq_locVal (P : Ideal R) [P.IsPrime]
    (hP : IsDiscreteValuationRing (a2r_locSub (F := F) P)) (v : ValuationSubring F) (hv : v ≠ ⊤)
    (hR : ∀ a, algebraMap R F a ∈ v) (hunit : ∀ s, s ∉ P → (algebraMap R F s)⁻¹ ∈ v) :
    v = a2r_locVal P hP := by
  have := hP
  have hsub : ∀ r : a2r_locSub (F := F) P, algebraMap (a2r_locSub (F := F) P) F r ∈ v := by
    intro r
    obtain ⟨a, s, hs, hr⟩ := (a2r_mem_locSub P).mp r.2
    change r.1 ∈ v
    rw [hr]
    exact mul_mem (hR a) (hunit s hs)
  ext x
  rw [a2r_mem_locVal]
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_mem_valuationSubring v hsub hv hx
    rw [← hr]
    exact r.2
  · intro hx
    exact hsub ⟨x, hx⟩

theorem a2r_locVal_ne_top (P : Ideal R) [P.IsPrime] (hP0 : P ≠ ⊥)
    (hP : IsDiscreteValuationRing (a2r_locSub (F := F) P)) : a2r_locVal P hP ≠ ⊤ := by
  intro h
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have := (a2r_mem_prime_iff (F := F) P ha0).mp haP
  apply this
  rw [← a2r_mem_locVal P hP, h]
  trivial

end loc

/-! ## The integer order -/

section ordZ

variable {R K : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem a2r_ordFrac_ne_zero {x : K} (hx : x ≠ 0) : Ring.ordFrac R x ≠ 0 := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  simp only [map_div₀, Ring.ordFrac_eq_ord R]
  exact div_ne_zero (Ring.ordMonoidWithZeroHom_ne_zero (mem_nonZeroDivisors_of_ne_zero ha))
    (Ring.ordMonoidWithZeroHom_ne_zero hb)

theorem a2r_ordFrac_eq (x : K) (hx : x ≠ 0) :
    Ring.ordFrac R x = ((Multiplicative.ofAdd (a2r_ordZ R K x) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  rw [a2r_ordZ, ofAdd_toAdd, WithZero.unzeroD_eq_unzero (a2r_ordFrac_ne_zero hx),
    WithZero.coe_unzero]

theorem a2r_ordZ_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    a2r_ordZ R K (x * y) = a2r_ordZ R K x + a2r_ordZ R K y := by
  have h := map_mul (Ring.ordFrac R) x y
  rw [a2r_ordFrac_eq x hx, a2r_ordFrac_eq y hy, a2r_ordFrac_eq _ (mul_ne_zero hx hy),
    ← WithZero.coe_mul, ← ofAdd_add] at h
  exact Multiplicative.ofAdd.injective (WithZero.coe_injective h)

theorem a2r_ordZ_one : a2r_ordZ R K 1 = 0 := by
  have h := a2r_ordFrac_eq (R := R) (1 : K) one_ne_zero
  rw [map_one, ← WithZero.coe_one, ← ofAdd_zero] at h
  exact (Multiplicative.ofAdd.injective (WithZero.coe_injective h)).symm

theorem a2r_ordZ_inv {x : K} (hx : x ≠ 0) : a2r_ordZ R K x⁻¹ = - a2r_ordZ R K x := by
  have h := a2r_ordZ_mul (R := R) hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, a2r_ordZ_one] at h
  omega

theorem a2r_ordZ_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    a2r_ordZ R K (x / y) = a2r_ordZ R K x - a2r_ordZ R K y := by
  rw [div_eq_mul_inv, a2r_ordZ_mul hx (inv_ne_zero hy), a2r_ordZ_inv hy, sub_eq_add_neg]

theorem a2r_ordZ_zero : a2r_ordZ R K 0 = 0 := by
  simp [a2r_ordZ, WithZero.unzeroD]

theorem a2r_ordZ_algebraMap {a : R} (ha : a ≠ 0) :
    a2r_ordZ R K (algebraMap R K a) = ((Ring.ord R a).toNat : ℤ) := by
  have hnzd : a ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero ha
  have h := a2r_ordFrac_eq (R := R) (algebraMap R K a)
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha)
  rw [Ring.ordFrac_eq_ord R,
    Ring.ordMonoidWithZeroHom_eq_coe R hnzd (ENat.natCast_toNat (Ring.ord_ne_top hnzd)).symm] at h
  exact (Multiplicative.ofAdd.injective (WithZero.coe_injective h)).symm

end ordZ

/-- The integer order depends only on the image of the ring in its fraction field.
Source: Stacks Project, Tag 02MD. -/
theorem a2r_ordZ_eq_of_range_eq {R S K : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] [CommRing S] [IsDomain S] [IsNoetherianRing S] [Ring.KrullDimLE 1 S]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra S K] [IsFractionRing S K]
    (h : ∀ x, (∃ r, algebraMap R K r = x) ↔ ∃ s, algebraMap S K s = x) (x : K) :
    a2r_ordZ R K x = a2r_ordZ S K x := by
  by_cases hx : x = 0
  · rw [hx, a2r_ordZ_zero, a2r_ordZ_zero]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨a', ha'⟩ := (h (algebraMap R K a)).mp ⟨a, rfl⟩
  obtain ⟨b', hb'⟩ := (h (algebraMap R K b)).mp ⟨b, rfl⟩
  have hinjR := IsFractionRing.injective R K
  have hinjS := IsFractionRing.injective S K
  have ha'0 : a' ≠ 0 := by
    rintro rfl; rw [map_zero] at ha'; exact ha (hinjR (by rw [← ha', map_zero]))
  have hb'0 : b' ≠ 0 := by
    rintro rfl; rw [map_zero] at hb'; exact hb0 (hinjR (by rw [← hb', map_zero]))
  have hA := (map_ne_zero_iff _ hinjR).mpr ha
  have hB := (map_ne_zero_iff _ hinjR).mpr hb0
  rw [a2r_ordZ_div hA hB, a2r_ordZ_div hA hB, a2r_ordZ_algebraMap ha, a2r_ordZ_algebraMap hb0,
    ← ha', ← hb', a2r_ordZ_algebraMap ha'0, a2r_ordZ_algebraMap hb'0,
    ord_eq_of_range_eq (algebraMap R K) (algebraMap S K) hinjR hinjS h ha'.symm,
    ord_eq_of_range_eq (algebraMap R K) (algebraMap S K) hinjR hinjS h hb'.symm]

/-- A ring isomorphic to a DVR is a DVR. -/
theorem a2r_isDVR_of_ringEquiv {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing R] (e : R ≃+* S) : IsDiscreteValuationRing S := by
  have : IsLocalRing S := IsLocalRing.of_surjective' e.toRingHom e.surjective
  have : IsPrincipalIdealRing S := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  refine { not_a_field' := ?_ }
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (IsDiscreteValuationRing.not_a_field R)
  intro h
  have : e r ∈ maximalIdeal S := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply (mem_maximalIdeal r).mp hr
    simpa using hu.map e.symm.toRingHom
  rw [h, Submodule.mem_bot, map_eq_zero_iff e e.injective] at this
  exact hr0 this

/-- **Image transport.** If an injective ring map `j : A → F` from a DVR `A` with fraction field
`F` has image `v`, the order at `v` is the order on `A`. -/
theorem a2r_vord_eq_of_range {F A : Type*} [Field F] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra A F] [IsFractionRing A F] (v : ValuationSubring F)
    (hv : ∀ x, x ∈ v ↔ ∃ a, algebraMap A F a = x) (x : F) :
    a2r_vord v x = a2r_ordZ A F x := by
  let j : A →+* v := (algebraMap A F).codRestrict v fun a => (hv _).mpr ⟨a, rfl⟩
  have hj : Function.Bijective j := by
    refine ⟨fun a b hab => IsFractionRing.injective A F (congrArg Subtype.val hab), fun y => ?_⟩
    obtain ⟨a, ha⟩ := (hv y).mp y.2
    exact ⟨a, Subtype.ext ha⟩
  have hdvr : IsDiscreteValuationRing v := a2r_isDVR_of_ringEquiv (RingEquiv.ofBijective j hj)
  rw [a2r_vord, dite_eq_left hdvr]
  refine (a2r_ordZ_eq_of_range_eq (fun y => ?_) x).symm
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨j a, rfl⟩
  · rintro ⟨w, rfl⟩
    exact (hv _).mp w.2

/-! ## Lengths -/

/-- Length along a chain of submodules `A ≤ B ≤ M`. -/
theorem a2r_length_quotient_chain {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (A B : Submodule R M) (h : A ≤ B) :
    Module.length R (M ⧸ A) =
      Module.length R (B ⧸ A.comap B.subtype) + Module.length R (M ⧸ B) := by
  let f : (B ⧸ A.comap B.subtype) →ₗ[R] M ⧸ A :=
    (A.comap B.subtype).mapQ A B.subtype le_rfl
  let g : (M ⧸ A) →ₗ[R] M ⧸ B := A.mapQ B LinearMap.id h
  refine Module.length_eq_add_of_exact f g ?_ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
    ext x
    simp
  · intro y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective B y
    exact ⟨Submodule.mkQ A m, rfl⟩
  · intro y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective A y
    constructor
    · intro hm
      have hmB : m ∈ B := by
        simpa [g, Submodule.Quotient.mk_eq_zero] using hm
      exact ⟨Submodule.mkQ _ ⟨m, hmB⟩, rfl⟩
    · rintro ⟨z, hz⟩
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ z
      rw [← hz]
      simp [f, g, Submodule.Quotient.mk_eq_zero]

/-- A finitely generated module annihilated by a non-zero-divisor of a one-dimensional Noetherian
ring has finite length. -/
theorem a2r_isFiniteLength_of_smul_eq_zero {R Q : Type*} [CommRing R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] [AddCommGroup Q] [Module R Q] [Module.Finite R Q] {c : R}
    (hc : c ∈ nonZeroDivisors R) (hQ : ∀ q : Q, c • q = 0) : IsFiniteLength R Q := by
  have hM : Module.IsTorsionBySet R Q (Ideal.span {c} : Set R) := by
    intro q ⟨r, hr⟩
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    change (d * c) • q = 0
    rw [mul_smul, hQ, smul_zero]
  let := hM.module
  have : IsScalarTower R (R ⧸ Ideal.span {c}) Q := hM.isScalarTower
  have hfl := isFiniteLength_quotient_span_singleton R hc
  rw [isFiniteLength_iff_isNoetherian_isArtinian] at hfl
  have : IsArtinian R (R ⧸ Ideal.span {c}) := hfl.2
  have : IsArtinianRing (R ⧸ Ideal.span {c}) := isArtinian_of_tower R hfl.2
  have : Module.Finite (R ⧸ Ideal.span {c}) Q := Module.Finite.of_restrictScalars_finite R _ _
  have : IsArtinian (R ⧸ Ideal.span {c}) Q := inferInstance
  have : IsArtinian R Q :=
    isArtinian_of_surjective_algebraMap (R := R ⧸ Ideal.span {c}) (S := R)
      Ideal.Quotient.mk_surjective
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨inferInstance, this⟩

/-- **Step A of the normalization formula.** If `B ⊇ O` is a finite extension of domains whose
conductor contains a non-zero-divisor `c`, then `ℓ_O(O/a) = ℓ_O(B/aB)` for every `a ≠ 0`.
Source: Fulton, *Intersection Theory*, second edition, Lemma A.2. -/
theorem a2r_length_quot_eq {O B : Type*} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    [Ring.KrullDimLE 1 O] [CommRing B] [IsDomain B] [Algebra O B] [Module.Finite O B]
    (hinj : Function.Injective (algebraMap O B)) {c : O} (hc : c ≠ 0)
    (hcB : ∀ x : B, ∃ r : O, c • x = algebraMap O B r) {a : O} (ha : a ≠ 0) :
    Module.length O (O ⧸ Ideal.span {a}) =
      Module.length O (B ⧸ (Ideal.span {algebraMap O B a}).restrictScalars O) := by
  set a' := algebraMap O B a with ha'def
  have ha' : a' ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha
  let N : Submodule O B := LinearMap.range (Algebra.linearMap O B)
  let μ : B →ₗ[O] B := LinearMap.mulLeft O a'
  let A1 : Submodule O B := N.map μ
  let Bs : Submodule O B := LinearMap.range μ
  have hA1N : A1 ≤ N := by
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    refine ⟨a * r, ?_⟩
    simp [μ, a', map_mul]
  have hA1B : A1 ≤ Bs := LinearMap.map_le_range
  have h1 := a2r_length_quotient_chain A1 N hA1N
  have h2 := a2r_length_quotient_chain A1 Bs hA1B
  -- `N / A1 ≅ O / aO`
  let eN : O ≃ₗ[O] N := LinearEquiv.ofInjective (Algebra.linearMap O B) hinj
  have hmap1 : (A1.comap N.subtype).map eN.symm.toLinearMap = Ideal.span {a} := by
    ext r
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hn
      have : eN.symm n = a * s := by
        apply eN.injective
        rw [LinearEquiv.apply_symm_apply]
        apply Subtype.ext
        have hs' : (n : B) = μ (Algebra.linearMap O B s) := hs.symm
        rw [hs']
        change _ = algebraMap O B (a * s)
        simp [μ, a', map_mul]
      rw [LinearEquiv.coe_coe, this]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a)
    · intro hr
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      refine ⟨eN (s * a), ?_, by simp⟩
      refine ⟨algebraMap O B s, ⟨s, rfl⟩, ?_⟩
      change _ = algebraMap O B (s * a)
      simp [μ, a', map_mul, mul_comm]
  let e1 : (N ⧸ A1.comap N.subtype) ≃ₗ[O] O ⧸ Ideal.span {a} :=
    Submodule.Quotient.equiv _ _ eN.symm hmap1
  -- `B / N ≅ Bs / A1`
  have hμinj : Function.Injective μ := fun x y hxy => mul_left_cancel₀ ha' hxy
  let eμ : B ≃ₗ[O] Bs := LinearEquiv.ofInjective μ hμinj
  have hmap2 : N.map eμ.toLinearMap = A1.comap Bs.subtype := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨n, hn, hnx⟩
      have : μ n = x := congrArg Subtype.val hnx
      change x ∈ A1
      rw [← this]
      exact ⟨n, hn, rfl⟩
    · intro hxA
      obtain ⟨n, hn, hnx⟩ := hxA
      exact ⟨n, hn, Subtype.ext hnx⟩
  let e2 : (B ⧸ N) ≃ₗ[O] Bs ⧸ A1.comap Bs.subtype := Submodule.Quotient.equiv _ _ eμ hmap2
  -- finiteness of `B / N`
  have hfin : Module.length O (B ⧸ N) ≠ ⊤ := by
    rw [Module.length_ne_top_iff]
    refine a2r_isFiniteLength_of_smul_eq_zero (mem_nonZeroDivisors_of_ne_zero hc) fun q => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N q
    obtain ⟨r, hr⟩ := hcB x
    rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hr]
    exact ⟨r, rfl⟩
  have hBs : Bs = (Ideal.span {a'}).restrictScalars O := by
    ext x
    simp only [Bs, LinearMap.mem_range, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, mul_comm _ _⟩
    · rintro ⟨y, rfl⟩; exact ⟨y, mul_comm _ _⟩
  have key : Module.length O (O ⧸ Ideal.span {a}) + Module.length O (B ⧸ N) =
      Module.length O (B ⧸ Bs) + Module.length O (B ⧸ N) := by
    rw [← e1.length_eq, ← h1, h2, ← e2.length_eq, add_comm]
  rw [← hBs]
  exact WithTop.add_right_cancel hfin key

open UniqueFactorizationMonoid in
/-- In a Dedekind domain, the multiplicity of a maximal ideal `P` in `(s)` is the length-based
order of `s` in the localization at `P`.
Source: Neukirch, *Algebraic Number Theory*, I, Proposition 11.5; Stacks Project, Tag 02MD. -/
theorem a2r_ord_localization_eq_count {S : Type*} [CommRing S] [IsDedekindDomain S] (P : Ideal S)
    [P.IsMaximal] (hP : P ≠ ⊥) (Sₚ : Type*) [CommRing Sₚ] [IsDomain Sₚ] [Algebra S Sₚ]
    [IsLocalization.AtPrime Sₚ P] [IsLocalRing Sₚ] {s : S} (hs : s ≠ 0) :
    Ring.ord Sₚ (algebraMap S Sₚ s) =
      (Multiset.count P (normalizedFactors (Ideal.span {s})) : ℕ∞) := by
  have hI : Ideal.span {s} ≠ ⊥ := by simpa using hs
  obtain ⟨I, hPI, h⟩ := Ideal.eq_prime_pow_mul_coprime hI P
  have hIP : ¬ I ≤ P := by
    intro hle
    rw [sup_of_le_left hle] at hPI
    exact (Ideal.IsMaximal.ne_top inferInstance) hPI
  have hSₚ := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP Sₚ
  apply_fun Ideal.map (algebraMap S Sₚ) at h
  rw [Ideal.map_mul, Ideal.map_pow, IsLocalization.AtPrime.map_eq_top_of_not_le Sₚ hIP,
    Ideal.mul_top, IsLocalization.AtPrime.map_eq_maximalIdeal P Sₚ, Ideal.map_span,
    Set.image_singleton] at h
  rw [Ring.ord, h, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

/-- If every maximal ideal of `S` contains the image of the maximal ideal of `O`, the structure
map to a localization of `S` at a maximal ideal is local. -/
theorem a2r_isLocalHom_localization {O S : Type*} [CommRing O] [IsLocalRing O] [CommRing S]
    [Algebra O S] (P : Ideal S) [P.IsMaximal] (hmax : ∀ a ∈ maximalIdeal O, algebraMap O S a ∈ P) :
    IsLocalHom (algebraMap O (Localization.AtPrime P)) := by
  constructor
  intro a ha
  by_contra hna
  rw [IsScalarTower.algebraMap_apply O S (Localization.AtPrime P)] at ha
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P _).mp ha
    (hmax a hna)

/-- `ℓ_O(S / P^n) = n · [κ(P) : κ(O)]` for a maximal ideal `P ≠ 0` of a Dedekind domain. -/
theorem a2r_length_quot_pow {O S : Type*} [CommRing O] [IsLocalRing O] [CommRing S]
    [IsDedekindDomain S] [Algebra O S] (P : Ideal S) [P.IsMaximal] (hP : P ≠ ⊥)
    [IsLocalHom (algebraMap O (Localization.AtPrime P))] (n : ℕ) :
    Module.length O (S ⧸ P ^ n) =
      n * Module.length (ResidueField O) (ResidueField (Localization.AtPrime P)) := by
  have hdvr := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP
    (Localization.AtPrime P)
  let e := IsLocalization.AtPrime.equivQuotMaximalIdealPow P (Localization.AtPrime P) n
  rw [(e.toLinearEquiv.restrictScalars O).length_eq,
    IsLocalRing.length_restrictScalars O (Localization.AtPrime P),
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

open Classical in
/-- The length `ℓ_{κ(O)}(κ(S_P))` of the residue field of `S_P` over that of `O`, for a prime `P`
of an `O`-algebra `S` with local structure map (junk value `0` otherwise). -/
def a2r_locLen (O : Type*) [CommRing O] [IsLocalRing O] {S : Type*} [CommRing S] [Algebra O S]
    (P : Ideal S) : ℕ∞ :=
  if h : P.IsPrime then
    haveI := h
    if h2 : IsLocalHom (algebraMap O (Localization.AtPrime P)) then
      haveI := h2
      Module.length (ResidueField O) (ResidueField (Localization.AtPrime P))
    else 0
  else 0

theorem a2r_locLen_of {O : Type*} [CommRing O] [IsLocalRing O] {S : Type*} [CommRing S]
    [Algebra O S] (P : Ideal S) [P.IsPrime] [IsLocalHom (algebraMap O (Localization.AtPrime P))] :
    a2r_locLen O P = Module.length (ResidueField O) (ResidueField (Localization.AtPrime P)) := by
  rw [a2r_locLen, dite_eq_left ‹_›, dite_eq_left ‹_›]

open UniqueFactorizationMonoid in
/-- **Step B of the normalization formula.** For a nonzero ideal `I` of a Dedekind domain `S`
over a local ring `O`, all of whose maximal ideals lie over the maximal ideal of `O`:
`ℓ_O(S/I) = ∑_P v_P(I) [κ(P) : κ(O)]`.
Source: Fulton, *Intersection Theory*, second edition, Lemma A.3 and Example A.3.1. -/
theorem a2r_length_quot_dedekind {O S : Type*} [CommRing O] [IsLocalRing O] [CommRing S]
    [IsDedekindDomain S] [Algebra O S]
    (hmax : ∀ P : Ideal S, P.IsMaximal → ∀ a ∈ maximalIdeal O, algebraMap O S a ∈ P)
    {I : Ideal S} (hI : I ≠ ⊥) :
    Module.length O (S ⧸ I) = ∑ P ∈ (normalizedFactors I).toFinset,
      (Multiset.count P (normalizedFactors I) : ℕ∞) * a2r_locLen O P := by
  rw [← factors_eq_normalizedFactors]
  let e₀ := IsDedekindDomain.quotientEquivPiFactors hI
  let e : (S ⧸ I) ≃ₗ[O] ((P : (factors I).toFinset) →
      S ⧸ (P : Ideal S) ^ Multiset.count (P : Ideal S) (factors I)) :=
    { e₀ with
      map_smul' := by
        intro r y
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [RingHom.id_apply]
        change e₀ (r • Ideal.Quotient.mk I x) = r • e₀ (Ideal.Quotient.mk I x)
        rw [show (r • Ideal.Quotient.mk I x : S ⧸ I) = Ideal.Quotient.mk I (algebraMap O S r * x)
          by rw [Algebra.smul_def, map_mul]; rfl]
        rw [IsDedekindDomain.quotientEquivPiFactors_mk,
          IsDedekindDomain.quotientEquivPiFactors_mk]
        ext P
        simp [Algebra.smul_def] }
  rw [e.length_eq, Module.length_pi_of_fintype]
  rw [← Finset.sum_coe_sort (factors I).toFinset]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hPprime : Prime (P : Ideal S) := prime_of_factor _ (Multiset.mem_toFinset.mp P.2)
  have hP0 : (P : Ideal S) ≠ ⊥ := hPprime.ne_zero
  have : (P : Ideal S).IsPrime := Ideal.isPrime_of_prime hPprime
  have : (P : Ideal S).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  have := a2r_isLocalHom_localization (P : Ideal S) (hmax _ inferInstance)
  rw [a2r_length_quot_pow (P : Ideal S) hP0, a2r_locLen_of]

/-! ## Valuations dominating a local ring and the maximal ideals of its integral closure -/

section correspondence

variable {O S F : Type*} [CommRing O] [IsLocalRing O] [Field F] [Algebra O F]
  [CommRing S] [Algebra O S] [Algebra S F] [IsScalarTower O S F]
  [IsFractionRing S F]

/-- The localization of `S` at a maximal ideal lying over the maximal ideal of `O` dominates
`O`. -/
theorem a2r_locVal_mem_Dom [IsDomain S] (P : Ideal S) [P.IsPrime] (hP0 : P ≠ ⊥)
    (hP : IsDiscreteValuationRing (a2r_locSub (F := F) P))
    (hmax : ∀ a ∈ maximalIdeal O, algebraMap O S a ∈ P) :
    a2r_locVal P hP ∈ a2r_Dom O F := by
  refine ⟨a2r_locVal_ne_top P hP0 hP, fun a => ⟨?_, fun ha => ?_⟩⟩
  · rw [IsScalarTower.algebraMap_apply O S F, a2r_mem_locVal]
    exact a2r_algebraMap_mem_locSub P _
  · rw [IsScalarTower.algebraMap_apply O S F]
    by_cases h0 : algebraMap O S a = 0
    · rw [h0, map_zero, map_zero]; exact zero_lt_one
    have h0' : algebraMap S F (algebraMap O S a) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S F)).mpr h0
    rw [a2r_valuation_lt_one_iff _ h0', a2r_mem_locVal, a2r_mem_locVal]
    exact ⟨a2r_algebraMap_mem_locSub P _, (a2r_mem_prime_iff P h0).mp (hmax a ha)⟩

/-- Every proper valuation subring of `F` dominating `O` is the localization of the integral
closure `S` at a maximal ideal.
Source: Atiyah–Macdonald, Proposition 5.18, Corollary 5.22 and Theorem 9.2. -/
theorem a2r_exists_locVal_of_mem_Dom [IsDedekindDomain S] [Algebra.IsIntegral O S]
    (hO : maximalIdeal O ≠ ⊥) (hinj : Function.Injective (algebraMap O S))
    (v : ValuationSubring F) (hv : v ∈ a2r_Dom O F) :
    ∃ (P : Ideal S) (_ : P.IsMaximal) (_ : P ≠ ⊥)
      (hP : IsDiscreteValuationRing (a2r_locSub (F := F) P)), v = a2r_locVal P hP := by
  obtain ⟨hvtop, hdom⟩ := hv
  have hS : ∀ s : S, algebraMap S F s ∈ v := by
    intro s
    have hint : IsIntegral O (algebraMap S F s) :=
      (Algebra.IsIntegral.isIntegral (R := O) s).map (IsScalarTower.toAlgHom O S F)
    let j : O →+* v := a2r_domHom v fun a => (hdom a).1
    let := j.toAlgebra
    have : IsScalarTower O v F := .of_algebraMap_eq fun a => rfl
    obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := v) (K := F)).mp
      (hint.tower_top (A := v))
    rw [← hw]
    exact w.2
  let ι : S →+* v := (algebraMap S F).codRestrict v hS
  let P : Ideal S := (maximalIdeal v).comap ι
  have hPprime : P.IsPrime := Ideal.comap_isPrime ι (maximalIdeal v)
  have hmO : ∀ a ∈ maximalIdeal O, algebraMap O S a ∈ P := by
    intro a ha
    change ι (algebraMap O S a) ∈ maximalIdeal v
    rw [ValuationSubring.valuation_lt_one_iff]
    change v.valuation (algebraMap S F (algebraMap O S a)) < 1
    rw [← IsScalarTower.algebraMap_apply]
    exact (hdom a).2 ha
  have hPmax : P.IsMaximal := by
    have hunder : maximalIdeal O = P.under O :=
      (IsLocalRing.maximalIdeal.isMaximal O).eq_of_le (Ideal.IsPrime.ne_top
        (Ideal.IsPrime.under O P)) (fun a ha => hmO a ha)
    exact Ideal.IsIntegral.isMaximal_of_isMaximal_under (R := O) P
      (hunder ▸ IsLocalRing.maximalIdeal.isMaximal O)
  obtain ⟨a, haO, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hO
  have hP0 : P ≠ ⊥ := by
    intro h
    have := hmO a haO
    rw [h, Ideal.mem_bot, map_eq_zero_iff _ hinj] at this
    exact ha0 this
  have hP := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP0
    (a2r_locSub (F := F) P)
  refine ⟨P, hPmax, hP0, hP, a2r_eq_locVal P hP v hvtop hS fun s hs => ?_⟩
  have hu : IsUnit (ι s) := by
    by_contra hn
    exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hn)
  have h1 : (ι s : F) * ((hu.unit⁻¹ : vˣ) : v) = 1 := by
    rw [← v.coe_mul, IsUnit.mul_val_inv, v.coe_one]
  rw [show (algebraMap S F s)⁻¹ = ((hu.unit⁻¹ : vˣ) : v) from
    (eq_inv_of_mul_eq_one_right h1).symm]
  exact (hu.unit⁻¹ : vˣ).1.2

end correspondence

/-! ## Transport of orders and residue degrees -/

/-- A ring isomorphism compatible with the maps from `O` identifies the residue lengths. -/
theorem a2r_length_residue_eq {O A B : Type*} [CommRing O] [IsLocalRing O] [CommRing A]
    [IsLocalRing A] [CommRing B] [IsLocalRing B] [Algebra O A] [IsLocalHom (algebraMap O A)]
    (f : O →+* B) [IsLocalHom f] (e : A ≃+* B) (he : ∀ a, e (algebraMap O A a) = f a) :
    Module.length (ResidueField O) (ResidueField A) =
      (letI := (ResidueField.map f).toAlgebra
       Module.length (ResidueField O) (ResidueField B)) := by
  let := (ResidueField.map f).toAlgebra
  let E := ResidueField.mapEquiv e
  let L : ResidueField A ≃ₗ[ResidueField O] ResidueField B :=
    { E with
      map_smul' := by
        intro c y
        obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
        rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply]
        change E (algebraMap (ResidueField O) (ResidueField A) (residue O c0) * y) =
          ResidueField.map f (residue O c0) * E y
        rw [map_mul, IsLocalRing.ResidueField.algebraMap_residue]
        congr 1
        simp only [E, ResidueField.mapEquiv_apply, ResidueField.map_residue]
        congr 1
        exact he c0 }
  exact L.length_eq

theorem a2r_toNat_length_eq_finrank (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (Module.length K V).toNat = Module.finrank K V := by
  rw [Module.length_eq_rank, Cardinal.toNat_toENat]
  rfl

section transport

variable {O S F : Type*} [CommRing O] [IsLocalRing O] [Field F] [Algebra O F]
  [CommRing S] [IsDedekindDomain S] [Algebra O S] [Algebra S F] [IsScalarTower O S F]
  [IsFractionRing S F]

open UniqueFactorizationMonoid in
/-- The order at `a2r_locVal P` of an element of `S` is its multiplicity at `P`. -/
theorem a2r_vord_locVal_algebraMap (P : Ideal S) [P.IsMaximal] (hP0 : P ≠ ⊥)
    (hP : IsDiscreteValuationRing (a2r_locSub (F := F) P)) {s : S} (hs : s ≠ 0) :
    a2r_vord (a2r_locVal P hP) (algebraMap S F s) =
      (Multiset.count P (normalizedFactors (Ideal.span {s})) : ℤ) := by
  have := hP
  rw [a2r_vord_eq_of_range (A := a2r_locSub (F := F) P) _ (fun x => by
    rw [a2r_mem_locVal]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨r, hr⟩ => hr ▸ r.2⟩)]
  have hs' : algebraMap S (a2r_locSub (F := F) P) s ≠ 0 := by
    intro h
    apply hs
    apply IsFractionRing.injective S F
    rw [map_zero]
    exact congrArg Subtype.val h
  rw [show algebraMap S F s = algebraMap (a2r_locSub (F := F) P) F
      (algebraMap S (a2r_locSub (F := F) P) s) from rfl, a2r_ordZ_algebraMap hs',
    a2r_ord_localization_eq_count P hP0 (a2r_locSub (F := F) P) hs, ENat.toNat_natCast]

/-- The residue degree of `a2r_locVal P` over `O` is the residue length at `P`. -/
theorem a2r_resDeg_locVal (P : Ideal S) [P.IsMaximal] (hP0 : P ≠ ⊥)
    (hP : IsDiscreteValuationRing (a2r_locSub (F := F) P))
    (hmax : ∀ a ∈ maximalIdeal O, algebraMap O S a ∈ P) :
    a2r_resDeg O (a2r_locVal P hP) = (a2r_locLen O P).toNat := by
  have hdom := (a2r_locVal_mem_Dom P hP0 hP hmax).2
  have := a2r_isLocalHom_localization P hmax
  have := a2r_domHom_isLocalHom _ hdom
  rw [a2r_resDeg_of _ hdom, a2r_locLen_of, ← a2r_toNat_length_eq_finrank]
  let e1 : Localization.AtPrime P ≃+* a2r_locSub (F := F) P :=
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
      (a2r_locSub (F := F) P)).toRingEquiv
  let j : a2r_locSub (F := F) P →+* a2r_locVal P hP :=
    (algebraMap (a2r_locSub (F := F) P) F).codRestrict _ fun r => by
      rw [a2r_mem_locVal]; exact r.2
  have hj : Function.Bijective j := by
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · have h := congrArg Subtype.val hab
      exact Subtype.ext h
    · exact ⟨⟨y, (a2r_mem_locVal P hP).mp y.2⟩, rfl⟩
  have hE : ∀ a, (e1.trans (RingEquiv.ofBijective j hj)) (algebraMap O (Localization.AtPrime P) a)
      = a2r_domHom (a2r_locVal P hP) (fun a => (hdom a).1) a := by
    intro a
    apply Subtype.ext
    have h1 : algebraMap O (Localization.AtPrime P) a =
        algebraMap S (Localization.AtPrime P) (algebraMap O S a) :=
      IsScalarTower.algebraMap_apply O S _ a
    have h2 : e1 (algebraMap S (Localization.AtPrime P) (algebraMap O S a)) =
        algebraMap S (a2r_locSub (F := F) P) (algebraMap O S a) :=
      AlgEquiv.commutes _ _
    change ((e1 (algebraMap O (Localization.AtPrime P) a) : a2r_locSub (F := F) P) : F) =
      algebraMap O F a
    rw [h1, h2, IsScalarTower.algebraMap_apply O S F]
    rfl
  exact congrArg ENat.toNat (a2r_length_residue_eq _ _ hE).symm

/-- A ring isomorphism of algebras over a field compatible with the structure maps preserves
`finrank`. -/
theorem a2r_finrank_eq_of_ringEquiv' {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃+* B) (he : ∀ c, e (algebraMap k A c) = algebraMap k B c) :
    Module.finrank k A = Module.finrank k B :=
  (AlgEquiv.ofRingEquiv (f := e) he).toLinearEquiv.finrank_eq

/-- The residue length at a maximal ideal `P` lying over the maximal ideal of `O` is the inertia
degree. -/
theorem a2r_locLen_toNat_eq_inertiaDeg {O S : Type*} [CommRing O] [IsLocalRing O] [CommRing S]
    [Algebra O S] (P : Ideal S) [P.IsMaximal] [P.LiesOver (maximalIdeal O)]
    [IsLocalHom (algebraMap O (Localization.AtPrime P))] :
    (a2r_locLen O P).toNat = P.inertiaDeg O := by
  rw [a2r_locLen_of, a2r_toNat_length_eq_finrank,
    Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal O) P]
  let e : (S ⧸ P) ≃+* ResidueField (Localization.AtPrime P) :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal P (Localization.AtPrime P)).toRingEquiv
  have he : ∀ c : O ⧸ maximalIdeal O, e (algebraMap (O ⧸ maximalIdeal O) (S ⧸ P) c) =
      algebraMap (ResidueField O) (ResidueField (Localization.AtPrime P)) c := by
    intro c
    obtain ⟨c0, rfl⟩ := Ideal.Quotient.mk_surjective c
    change e (Ideal.Quotient.mk P (algebraMap O S c0)) =
      algebraMap (ResidueField O) (ResidueField (Localization.AtPrime P)) (residue O c0)
    rw [ResidueField.algebraMap_residue,
      IsScalarTower.algebraMap_apply O S (Localization.AtPrime P)]
    exact (IsLocalization.AtPrime.equivQuotMaximalIdeal P
      (Localization.AtPrime P)).commutes (algebraMap O S c0)
  have h1 := @a2r_finrank_eq_of_ringEquiv' (O ⧸ maximalIdeal O) (S ⧸ P)
    (ResidueField (Localization.AtPrime P)) (inferInstance : Field (ResidueField O)) _ _
    (inferInstance : Algebra (O ⧸ maximalIdeal O) (S ⧸ P))
    (inferInstance : Algebra (ResidueField O) (ResidueField (Localization.AtPrime P))) e he
  exact h1.symm

end transport

end HodgeLean.Adapters
