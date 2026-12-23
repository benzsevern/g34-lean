module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Representation.PrimitiveCyclicProjectorDefs
public import HodgeLean.Foundations.RepFoundationsEigen

/-! # Proofs for the rational dimension of a primitive cyclic projector -/

noncomputable section

namespace HodgeLean.Foundations.PrimitiveCyclicProjector

open scoped TensorProduct

variable {G : Type} [Group G] [Fintype G]

/-! ## Statement 1: the complex range -/

/-- Leaf A. On `H`, the integral coefficient is the sum of the primitive powers of `χ`. -/
public theorem coeff_eq_sum_pow_aux (H : Subgroup G) (χ : H →* ℂˣ) (h : H) :
    (coeff H χ h : ℂ) = ∑ t ∈ coprimeExponents (orderOf χ), ((χ h : ℂˣ) : ℂ) ^ t := by
  classical
  have hm : 0 < orderOf χ := by
    apply orderOf_pos_iff.mpr
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card H, Fintype.card_pos, ?_⟩
    ext x
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, pow_card_eq_one, map_one]
  have hzm : ((χ h : ℂˣ) : ℂ) ^ orderOf χ = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, pow_orderOf_eq_one,
      MonoidHom.one_apply, Units.val_one]
  have hL : (coeff H χ h : ℂ) = ∑ d ∈ (orderOf χ).divisors,
      if ((χ h : ℂˣ) : ℂ) ^ (orderOf χ / d) = 1 then
        (d : ℂ) * (ArithmeticFunction.moebius (orderOf χ / d) : ℂ) else 0 := by
    simp only [coeff, dif_pos h.2, Int.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hiff : χ h ^ (orderOf χ / d) = 1 ↔ ((χ h : ℂˣ) : ℂ) ^ (orderOf χ / d) = 1 := by
      rw [← Units.val_pow_eq_pow_val, Units.val_eq_one]
    by_cases hd : ((χ h : ℂˣ) : ℂ) ^ (orderOf χ / d) = 1
    · rw [if_pos (hiff.mpr hd), if_pos hd, Int.cast_mul, Int.cast_natCast]
    · rw [if_neg (mt hiff.mp hd), if_neg hd, Int.cast_zero]
  generalize hz : ((χ h : ℂˣ) : ℂ) = z at hL hzm ⊢
  generalize hmm : orderOf χ = m at hL hzm hm ⊢
  have hmu : ∀ n : ℕ, ∑ i ∈ n.divisors, (ArithmeticFunction.moebius i : ℤ) =
      if n = 1 then 1 else 0 := by
    intro n
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  have hinner : ∀ e ∈ m.divisors,
      ∑ t ∈ Finset.range m, (if e ∣ t then z ^ t else 0) =
        if z ^ e = 1 then ((m / e : ℕ) : ℂ) else 0 := by
    intro e he
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors he
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    rw [hk] at hzm
    rw [hk, Nat.mul_div_cancel_left k he0, ← Finset.sum_filter]
    have hbij : ∑ t ∈ (Finset.range (e * k)).filter (e ∣ ·), z ^ t =
        ∑ s ∈ Finset.range k, (z ^ e) ^ s := by
      symm
      refine Finset.sum_nbij' (fun s => e * s) (fun t => t / e) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_range, Finset.mem_filter] at hs ⊢
        exact ⟨by nlinarith, dvd_mul_right e s⟩
      · intro t ht
        simp only [Finset.mem_range, Finset.mem_filter] at ht ⊢
        obtain ⟨ht1, u, rfl⟩ := ht
        rw [Nat.mul_div_cancel_left u he0]
        nlinarith
      · intro s _
        exact Nat.mul_div_cancel_left s he0
      · intro t ht
        simp only [Finset.mem_range, Finset.mem_filter] at ht
        exact Nat.mul_div_cancel' ht.2
      · intro s _
        rw [pow_mul]
    rw [hbij]
    by_cases hze : z ^ e = 1
    · rw [if_pos hze, hze]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · rw [if_neg hze, geom_sum_eq hze, ← pow_mul, hzm, sub_self, zero_div]
  have hcop : ∀ t, (if m.Coprime t then z ^ t else 0) =
      ∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℂ) * (if e ∣ t then z ^ t else 0) := by
    intro t
    have h1 : m ≠ 0 := hm.ne'
    have h2 : Nat.gcd m t ≠ 0 := (Nat.gcd_pos_of_pos_left t hm).ne'
    have hfilter : m.divisors.filter (· ∣ t) = (Nat.gcd m t).divisors := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq, h1, h2,
        not_false_eq_true, and_true]
    have hsum : ∑ e ∈ m.divisors, (if e ∣ t then (ArithmeticFunction.moebius e : ℂ) else 0) =
        if m.Coprime t then 1 else 0 := by
      rw [← Finset.sum_filter, hfilter]
      have := congrArg (Int.cast : ℤ → ℂ) (hmu (Nat.gcd m t))
      push_cast at this
      exact this
    have hrw : ∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℂ) * (if e ∣ t then z ^ t else 0) =
        (∑ e ∈ m.divisors, if e ∣ t then (ArithmeticFunction.moebius e : ℂ) else 0) * z ^ t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp
    rw [hrw, hsum]
    by_cases hc : m.Coprime t
    · rw [if_pos hc, if_pos hc, one_mul]
    · rw [if_neg hc, if_neg hc, zero_mul]
  have hG : ∀ d ∈ m.divisors,
      (if z ^ (m / d) = 1 then (d : ℂ) * (ArithmeticFunction.moebius (m / d) : ℂ) else 0) =
        (ArithmeticFunction.moebius (m / d) : ℂ) *
          (if z ^ (m / d) = 1 then ((m / (m / d) : ℕ) : ℂ) else 0) := by
    intro d hd
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; omega
    rw [hk, Nat.mul_div_cancel_left k hd0, Nat.mul_div_cancel d hk0]
    split_ifs <;> ring
  have hR : ∑ t ∈ coprimeExponents m, z ^ t =
      ∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℂ) *
        (∑ t ∈ Finset.range m, if e ∣ t then z ^ t else 0) := by
    rw [coprimeExponents, Finset.sum_filter, Finset.sum_congr rfl fun t _ => hcop t,
      Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [hL, Finset.sum_congr rfl hG, Nat.sum_div_divisors m (fun e =>
    (ArithmeticFunction.moebius e : ℂ) * (if z ^ e = 1 then ((m / e : ℕ) : ℂ) else 0)), hR]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [hinner e he]

/-- Leaf B1. Averaging projectors of distinct characters are orthogonal. -/
public theorem eigenProj_mul_eigenProj_aux {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) (H : Subgroup G) {ψ φ : H →* ℂˣ} (hne : ψ ≠ φ) :
    rfd_eigenProj ρ H ψ * rfd_eigenProj ρ H φ = 0 := by
  classical
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, LinearMap.zero_apply]
  have hw := rfd_eigenProj_mem ρ H φ v
  have hterm : ∀ h : H, (((ψ h)⁻¹ : ℂˣ) : ℂ) • ρ h (rfd_eigenProj ρ H φ v) =
      (((ψ⁻¹ * φ) h : ℂˣ) : ℂ) • rfd_eigenProj ρ H φ v := fun h => by
    rw [hw h, smul_smul, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
  have hne' : (Units.coeHom ℂ).comp (ψ⁻¹ * φ) ≠ 1 := by
    intro h1
    apply hne
    refine (inv_mul_eq_one.mp (MonoidHom.ext fun h => Units.ext ?_))
    exact DFunLike.congr_fun h1 h
  have hsum : ∑ h : H, (((ψ⁻¹ * φ) h : ℂˣ) : ℂ) = 0 :=
    sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (ψ⁻¹ * φ)) hne'
  rw [rfd_eigenProj_apply]
  simp only [hterm, ← Finset.sum_smul, hsum, zero_smul, smul_zero]

/-- Leaf B2. The projector is `|H|` times the sum of the averaging projectors of the primitive
powers of `χ`. -/
public theorem sum_coeff_smul_eq_aux {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) (H : Subgroup G) (χ : H →* ℂˣ) :
    ∑ g, (coeff H χ g : ℂ) • ρ g =
      (Nat.card H : ℂ) • ∑ t ∈ coprimeExponents (orderOf χ), rfd_eigenProj ρ H (χ ^ t) := by
  classical
  have hsplit : ∑ g, (coeff H χ g : ℂ) • ρ g = ∑ h : H, (coeff H χ h : ℂ) • ρ h := by
    refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ H))) ?_).symm.trans ?_
    · intro g _ hg
      have hgH : g ∉ H := by simpa using hg
      simp only [coeff, dif_neg hgH, Int.cast_zero, zero_smul]
    · exact Finset.sum_subtype _ (fun g => by simp) _
  have hproj : ∀ ψ : H →* ℂˣ, (Nat.card H : ℂ) • rfd_eigenProj ρ H ψ =
      ∑ h : H, (((ψ h)⁻¹ : ℂˣ) : ℂ) • ρ h := by
    intro ψ
    rw [rfd_eigenProj, smul_smul, Nat.card_eq_fintype_card,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  have hinv : ∀ h : H, coeff H χ (h : G) = coeff H χ ((h⁻¹ : H) : G) := by
    intro h
    simp only [coeff, dif_pos h.2, dif_pos (h⁻¹).2]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hχ : χ ⟨((h⁻¹ : H) : G), (h⁻¹).2⟩ = (χ h)⁻¹ := map_inv χ h
    exact if_congr (by rw [hχ, inv_pow, inv_eq_one]) rfl rfl
  rw [hsplit, Finset.smul_sum]
  simp only [hproj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [hinv, coeff_eq_sum_pow_aux]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_inv, MonoidHom.pow_apply, ← inv_pow, Units.val_pow_eq_pow_val]

/-- Leaf B3. The range of a sum of pairwise orthogonal idempotents is the supremum of their
ranges. -/
public theorem range_sum_of_orthogonal_aux {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (s : Finset ι) (P : ι → Module.End R M) (hidem : ∀ i ∈ s, P i * P i = P i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0) :
    LinearMap.range (∑ i ∈ s, P i) = ⨆ i ∈ s, LinearMap.range (P i) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (LinearMap.mem_range_self _ _))
  · rintro _ ⟨x, rfl⟩
    refine ⟨P i x, ?_⟩
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · rw [← Module.End.mul_apply, hidem i hi]
    · intro j hj hji
      rw [← Module.End.mul_apply, horth j hj i hi hji, LinearMap.zero_apply]
    · exact fun h => absurd hi h

/-- Statement 1. The range of the primitive cyclic projector on a complex representation is the
sum of the eigenspaces of the primitive powers of `χ`. -/
public theorem range_sum_coeff_smul_aux {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) (H : Subgroup G) (χ : H →* ℂˣ) :
    LinearMap.range (∑ g, (coeff H χ g : ℂ) • ρ g) =
      ⨆ t ∈ coprimeExponents (orderOf χ), rfd_eigen ρ H (χ ^ t) := by
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hrange : ∀ ψ : H →* ℂˣ, LinearMap.range (rfd_eigenProj ρ H ψ) = rfd_eigen ρ H ψ :=
    fun ψ => le_antisymm (by rintro _ ⟨v, rfl⟩; exact rfd_eigenProj_mem ρ H ψ v)
      fun v hv => LinearMap.mem_range.mpr ⟨v, rfd_eigenProj_of_mem ρ H ψ hv⟩
  have hidem : ∀ ψ : H →* ℂˣ, rfd_eigenProj ρ H ψ * rfd_eigenProj ρ H ψ = rfd_eigenProj ρ H ψ :=
    fun ψ => LinearMap.ext fun v => rfd_eigenProj_of_mem ρ H ψ (rfd_eigenProj_mem ρ H ψ v)
  rw [sum_coeff_smul_eq_aux ρ H χ, LinearMap.range_smul _ _ hH]
  refine (range_sum_of_orthogonal_aux (coprimeExponents (orderOf χ))
    (fun t => rfd_eigenProj ρ H (χ ^ t)) (fun t _ => hidem _) ?_).trans ?_
  · intro i hi j hj hij
    refine eigenProj_mul_eigenProj_aux ρ H fun he => hij ?_
    simp only [coprimeExponents, Finset.mem_filter, Finset.mem_range] at hi hj
    exact pow_injOn_Iio_orderOf hi.1 hj.1 he
  · simp only [hrange]

/-! ## Statement 2: Galois invariance of the multiplicities -/

/-- Leaf C1. The trace of the averaging projector is the dimension of the eigenspace. -/
public theorem trace_eigenProj_aux {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) (H : Subgroup G) (ψ : H →* ℂˣ) :
    LinearMap.trace ℂ W (rfd_eigenProj ρ H ψ) = (Module.finrank ℂ (rfd_eigen ρ H ψ) : ℂ) :=
  LinearMap.IsProj.trace ⟨rfd_eigenProj_mem ρ H ψ, fun _ hx => rfd_eigenProj_of_mem ρ H ψ hx⟩

/-- Leaf C2. A rational polynomial taking a rational value at a primitive `m`-th root of unity
takes the same value at each of its Galois conjugates. -/
public theorem aeval_pow_eq_of_aeval_eq_aux {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (P : Polynomial ℚ) (q : ℚ) (hP : Polynomial.aeval ζ P = (q : ℂ)) {t : ℕ}
    (ht : t.Coprime m) : Polynomial.aeval (ζ ^ t) P = (q : ℂ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_right] at ht
    rw [ht, pow_one, hP]
  · have h1 := Polynomial.cyclotomic_eq_minpoly_rat hζ hm
    have h2 := Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime t ht) hm
    have hroot : Polynomial.aeval ζ (P - Polynomial.C q) = 0 := by
      rw [map_sub, hP, Polynomial.aeval_C, eq_ratCast, sub_self]
    obtain ⟨R, hR⟩ := minpoly.dvd ℚ ζ hroot
    have hval : Polynomial.aeval (ζ ^ t) (P - Polynomial.C q) = 0 := by
      rw [hR, map_mul, ← h1, h2, minpoly.aeval, zero_mul]
    rw [map_sub, Polynomial.aeval_C, eq_ratCast, sub_eq_zero] at hval
    exact hval

/-- Leaf C3. With rational character values, the traces of the averaging projectors of the
powers of `χ` are the values of one rational polynomial at the powers of a primitive root. -/
public theorem exists_trace_eigenProj_eq_aeval_aux {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) (H : Subgroup G) (χ : H →* ℂˣ)
    (hrat : ∀ g, ∃ q : ℚ, LinearMap.trace ℂ W (ρ g) = (q : ℂ)) :
    ∃ (ζ : ℂ) (P : Polynomial ℚ), IsPrimitiveRoot ζ (orderOf χ) ∧
      ∀ t : ℕ, LinearMap.trace ℂ W (rfd_eigenProj ρ H (χ ^ t)) = Polynomial.aeval (ζ ^ t) P := by
  classical
  have hm : 0 < orderOf χ := by
    apply orderOf_pos_iff.mpr
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card H, Fintype.card_pos, ?_⟩
    ext x
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, pow_card_eq_one, map_one]
  haveI : NeZero (orderOf χ) := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (orderOf χ) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ hm.ne'⟩
  have hroot : ∀ h : H, (((χ h)⁻¹ : ℂˣ) : ℂ) ^ orderOf χ = 1 := fun h => by
    have h1 : (χ h) ^ orderOf χ = 1 := by
      rw [← MonoidHom.pow_apply, pow_orderOf_eq_one, MonoidHom.one_apply]
    rw [← Units.val_pow_eq_pow_val, inv_pow, h1, inv_one, Units.val_one]
  choose e he using fun h : H => hζ.eq_pow_of_pow_eq_one (hroot h)
  choose q hq using hrat
  refine ⟨ζ, ∑ h : H, Polynomial.C ((Fintype.card H : ℚ)⁻¹ * q h) * Polynomial.X ^ e h, hζ,
    fun t => ?_⟩
  rw [rfd_eigenProj, map_smul, map_sum, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hz : ((((χ ^ t) h)⁻¹ : ℂˣ) : ℂ) = (ζ ^ t) ^ e h := by
    rw [← pow_mul, mul_comm, pow_mul, (he h).2, MonoidHom.pow_apply, ← inv_pow,
      Units.val_pow_eq_pow_val]
  rw [map_smul, smul_eq_mul, hz, hq, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    eq_ratCast]
  push_cast
  ring

/-- Statement 2. For a representation with rational character values, the primitive powers of
`χ` have the same multiplicity as `χ`. -/
public theorem finrank_eigen_pow_eq_of_rational_aux {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) (H : Subgroup G) (χ : H →* ℂˣ)
    (hrat : ∀ g, ∃ q : ℚ, LinearMap.trace ℂ W (ρ g) = (q : ℂ)) {t : ℕ}
    (ht : t.Coprime (orderOf χ)) :
    Module.finrank ℂ (rfd_eigen ρ H (χ ^ t)) = Module.finrank ℂ (rfd_eigen ρ H χ) := by
  obtain ⟨ζ, P, hζ, hP⟩ := exists_trace_eigenProj_eq_aeval_aux ρ H χ hrat
  have h1 := hP 1
  rw [pow_one, pow_one, trace_eigenProj_aux] at h1
  have hq : Polynomial.aeval ζ P = (((Module.finrank ℂ (rfd_eigen ρ H χ) : ℚ)) : ℂ) := by
    rw [← h1, Rat.cast_natCast]
  have hcon := hP t
  rw [trace_eigenProj_aux, aeval_pow_eq_of_aeval_eq_aux hζ P _ hq ht, Rat.cast_natCast] at hcon
  exact_mod_cast hcon

/-! ## Statement 3: the rational dimension -/

/-- Leaf C4. The complexified lattice action has rational (indeed integral) traces. -/
public theorem complexAction_trace_rat_aux {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (σ : G →* AddMonoid.End Λ) (g : G) :
    ∃ q : ℚ, LinearMap.trace ℂ (ℂ ⊗[ℤ] Λ) (complexAction σ g) = (q : ℂ) := by
  refine ⟨(LinearMap.trace ℤ Λ (AddMonoidHom.toIntLinearMap (σ g)) : ℚ), ?_⟩
  change LinearMap.trace ℂ _ ((AddMonoidHom.toIntLinearMap (σ g)).baseChange ℂ) = _
  rw [LinearMap.trace_baseChange, eq_intCast, Rat.cast_intCast]

/-- Leaf D1. The rank of the extension of an integral endomorphism to a field of characteristic
zero is the rank of its integral image. -/
public theorem finrank_range_baseChange_aux (K : Type) [Field K] [CharZero K] {Λ : Type}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (f : Λ →+ Λ) :
    Module.finrank K (LinearMap.range ((AddMonoidHom.toIntLinearMap f).baseChange K)) =
      Module.finrank ℤ (LinearMap.range (AddMonoidHom.toIntLinearMap f)) := by
  let φ := AddMonoidHom.toIntLinearMap f
  let ι := (LinearMap.range φ).subtype
  have hφ : ι ∘ₗ φ.rangeRestrict = φ := LinearMap.ext fun _ => rfl
  have hcomp : φ.baseChange K = ι.baseChange K ∘ₗ φ.rangeRestrict.baseChange K := by
    rw [← LinearMap.baseChange_comp, hφ]
  have hsurj : LinearMap.range (φ.rangeRestrict.baseChange K) = ⊤ := by
    rw [LinearMap.range_eq_top, LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_surjective K (LinearMap.surjective_rangeRestrict φ)
  have hinj : Function.Injective (ι.baseChange K) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap ι Subtype.val_injective
  change Module.finrank K (LinearMap.range (φ.baseChange K)) =
    Module.finrank ℤ (LinearMap.range φ)
  rw [hcomp, LinearMap.range_comp_of_range_eq_top _ hsurj, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_baseChange]

/-- Leaf D2. The complex extension of an integral group-ring element is the corresponding
combination of the complexified action. -/
public theorem baseChange_integralAction_aux {Λ : Type} [AddCommGroup Λ]
    (σ : G →* AddMonoid.End Λ) (a : G → ℤ) :
    (AddMonoidHom.toIntLinearMap (Program.G34Native.integralAction σ a)).baseChange ℂ =
      ∑ g, (a g : ℂ) • complexAction σ g := by
  classical
  have hsum : ∀ (s : Finset G) (x : Λ), (∑ g ∈ s, a g • σ g) x = ∑ g ∈ s, a g • σ g x := by
    intro s x
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
  have h : AddMonoidHom.toIntLinearMap (Program.G34Native.integralAction σ a) =
      ∑ g, a g • AddMonoidHom.toIntLinearMap (σ g) := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    exact hsum Finset.univ x
  rw [h]
  refine (map_sum (LinearMap.baseChangeHom ℤ ℂ Λ Λ) _ Finset.univ).trans ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_zsmul, Int.cast_smul_eq_zsmul]
  rfl

/-- Leaf D3. The eigenspaces of the primitive powers of `χ` are independent. -/
public theorem finrank_iSup_eigen_pow_aux {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) (H : Subgroup G) (χ : H →* ℂˣ) :
    Module.finrank ℂ ↥(⨆ t ∈ coprimeExponents (orderOf χ), rfd_eigen ρ H (χ ^ t) : Submodule ℂ W) =
      ∑ t ∈ coprimeExponents (orderOf χ), Module.finrank ℂ (rfd_eigen ρ H (χ ^ t)) := by
  have hrange : ∀ ψ : H →* ℂˣ, LinearMap.range (rfd_eigenProj ρ H ψ) = rfd_eigen ρ H ψ :=
    fun ψ => le_antisymm (by rintro _ ⟨v, rfl⟩; exact rfd_eigenProj_mem ρ H ψ v)
      fun v hv => LinearMap.mem_range.mpr ⟨v, rfd_eigenProj_of_mem ρ H ψ hv⟩
  have hidem : ∀ ψ : H →* ℂˣ, rfd_eigenProj ρ H ψ * rfd_eigenProj ρ H ψ = rfd_eigenProj ρ H ψ :=
    fun ψ => LinearMap.ext fun v => rfd_eigenProj_of_mem ρ H ψ (rfd_eigenProj_mem ρ H ψ v)
  have horth : ∀ i ∈ coprimeExponents (orderOf χ), ∀ j ∈ coprimeExponents (orderOf χ), i ≠ j →
      rfd_eigenProj ρ H (χ ^ i) * rfd_eigenProj ρ H (χ ^ j) = 0 := by
    intro i hi j hj hij
    refine eigenProj_mul_eigenProj_aux ρ H fun he => hij ?_
    simp only [coprimeExponents, Finset.mem_filter, Finset.mem_range] at hi hj
    exact pow_injOn_Iio_orderOf hi.1 hj.1 he
  have hsup := range_sum_of_orthogonal_aux (coprimeExponents (orderOf χ))
    (fun t => rfd_eigenProj ρ H (χ ^ t)) (fun t _ => hidem _) horth
  simp only [hrange] at hsup
  rw [← hsup]
  have hQ : IsIdempotentElem (∑ t ∈ coprimeExponents (orderOf χ), rfd_eigenProj ρ H (χ ^ t)) := by
    change (∑ t ∈ coprimeExponents (orderOf χ), rfd_eigenProj ρ H (χ ^ t)) *
      (∑ t ∈ coprimeExponents (orderOf χ), rfd_eigenProj ρ H (χ ^ t)) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j hj hji => horth i hi j hj (Ne.symm hji))
      (fun h => absurd hi h), hidem]
  have htr := LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hQ)
  rw [map_sum] at htr
  simp only [trace_eigenProj_aux] at htr
  exact_mod_cast htr.symm

/-- Statement 3. The rational dimension of the range of the primitive cyclic projector is
`φ(m)` times the multiplicity of `χ` in `ℂ ⊗ Λ`. -/
public theorem finrank_range_rationalMap_aux {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (σ : G →* AddMonoid.End Λ) (H : Subgroup G) (χ : H →* ℂˣ) :
    Module.finrank ℚ (LinearMap.range (rationalMap σ (coeff H χ))) =
      (orderOf χ).totient * Module.finrank ℂ (rfd_eigen (complexAction σ) H χ) := by
  have hsum : ∑ t ∈ coprimeExponents (orderOf χ),
      Module.finrank ℂ (rfd_eigen (complexAction σ) H (χ ^ t)) =
      ∑ t ∈ coprimeExponents (orderOf χ), Module.finrank ℂ (rfd_eigen (complexAction σ) H χ) :=
    Finset.sum_congr rfl fun t ht => finrank_eigen_pow_eq_of_rational_aux (complexAction σ) H χ
      (complexAction_trace_rat_aux σ) (Finset.mem_filter.mp ht).2.symm
  have hQ : Module.finrank ℚ (LinearMap.range (rationalMap σ (coeff H χ))) = _ :=
    finrank_range_baseChange_aux ℚ (Program.G34Native.integralAction σ (coeff H χ))
  refine hQ.trans ((finrank_range_baseChange_aux ℂ
    (Program.G34Native.integralAction σ (coeff H χ))).symm.trans ?_)
  rw [baseChange_integralAction_aux, range_sum_coeff_smul_aux, finrank_iSup_eigen_pow_aux, hsum,
    Finset.sum_const, smul_eq_mul]
  rfl

end HodgeLean.Foundations.PrimitiveCyclicProjector
