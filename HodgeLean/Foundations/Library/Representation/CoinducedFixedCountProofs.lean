module
-- shake: keep-all

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

namespace CoinducedFixedCountProofs

/-- The return of the `⟨g⟩`-orbit `q` on `G ⧸ H` to its representative: `x⁻¹ g^ℓ x ∈ H`.
Source: Mathlib’s quotient-group transfer formula. -/
def ret {G : Type} [Group G] (H : Subgroup G) (g : G)
    (q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) : H :=
  ⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
    QuotientGroup.out_conj_pow_minimalPeriod_mem H g q.out⟩

/-- Every return of `g`-powers to the representative of `q` is a power of `ret H g q`, so it lies
in `ker χ` when `ret H g q` does. -/
theorem chi_conj_eq_one {G : Type} [Group G] (H : Subgroup G) (χ : H →* ℂˣ) (g : G)
    (q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)))
    (hq : χ (ret H g q) = 1) (k : ℤ) (hk : q.out.out⁻¹ * g ^ k * q.out.out ∈ H) :
    χ ⟨q.out.out⁻¹ * g ^ k * q.out.out, hk⟩ = 1 := by
  have hx : (QuotientGroup.mk q.out.out : G ⧸ H) = q.out := QuotientGroup.out_eq' q.out
  have hfix : g ^ k • q.out = q.out := by
    rw [← hx, MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul]
    have he : (g ^ k * q.out.out)⁻¹ * q.out.out = (q.out.out⁻¹ * g ^ k * q.out.out)⁻¹ := by
      group
    rw [he]
    exact H.inv_mem hk
  obtain ⟨m, hm⟩ := (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd).mp hfix
  have he : (⟨q.out.out⁻¹ * g ^ k * q.out.out, hk⟩ : H) = (ret H g q) ^ m := by
    apply Subtype.ext
    rw [Subgroup.coe_zpow]
    change q.out.out⁻¹ * g ^ k * q.out.out =
      (q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out) ^ m
    have hc := conj_zpow (i := m) (a := q.out.out⁻¹)
      (b := g ^ Function.minimalPeriod (g • ·) q.out)
    rw [inv_inv] at hc
    rw [hc, hm, zpow_mul, zpow_natCast]
  rw [he, map_zpow, hq, one_zpow]

/-- A function in the coinduced line that is `g`-invariant vanishes at every representative whose
return is outside `ker χ`, and vanishes everywhere if it vanishes at the other representatives. -/
theorem eq_zero_of_returns {G : Type} [Group G] [Fintype G] (H : Subgroup G) (χ : H →* ℂˣ)
    (g : G) (f : G → ℂ) (hmem : ∀ (h : H) (y : G), f ((h : G) * y) = (χ h : ℂ) * f y)
    (hg : ∀ y, f (y * g) = f y)
    (h0 : ∀ q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)),
      χ (ret H g q) = 1 → f q.out.out⁻¹ = 0) (y : G) : f y = 0 := by
  have hpow : ∀ (n : ℕ) (z : G), f (z * g ^ n) = f z := by
    intro n
    induction n with
    | zero => intro z; rw [pow_zero, mul_one]
    | succ n ih => intro z; rw [pow_succ, ← mul_assoc, hg, ih]
  have hzp : ∀ u ∈ Subgroup.zpowers g, ∀ z, f (z * u) = f z := by
    intro u hu z
    obtain ⟨n, rfl⟩ := (mem_powers_iff_mem_zpowers).mpr hu
    exact hpow n z
  -- The representative of the orbit of `y⁻¹ H`.
  set q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)) :=
    Quotient.mk _ (QuotientGroup.mk y⁻¹) with hqdef
  have hrel : q.out ∈ MulAction.orbit (Subgroup.zpowers g) (QuotientGroup.mk y⁻¹ : G ⧸ H) :=
    (MulAction.orbitRel_apply).mp (Quotient.exact (Quotient.out_eq q))
  obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp hrel
  have hx : (QuotientGroup.mk q.out.out : G ⧸ H) = q.out := QuotientGroup.out_eq' q.out
  rw [← hx, Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq] at hu
  -- `y = h₁ x⁻¹ u` with `h₁ ∈ H`.
  set h₁ : H := ⟨((u : G) * y⁻¹)⁻¹ * q.out.out, hu⟩
  have hy : y = (h₁ : G) * (q.out.out⁻¹ * u) := by
    change y = ((u : G) * y⁻¹)⁻¹ * q.out.out * (q.out.out⁻¹ * u)
    group
  -- The value at the representative.
  have hval : f q.out.out⁻¹ = 0 := by
    by_cases hq : χ (ret H g q) = 1
    · exact h0 q hq
    · have hm := hmem (ret H g q) q.out.out⁻¹
      have he : ((ret H g q : H) : G) * q.out.out⁻¹ =
          q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out := by
        change q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out *
          q.out.out⁻¹ = _
        group
      rw [he, hpow] at hm
      have hne : ((χ (ret H g q) : ℂˣ) : ℂ) - 1 ≠ 0 := by
        rw [sub_ne_zero]
        intro h1
        exact hq (Units.ext h1)
      have h2 : (((χ (ret H g q) : ℂˣ) : ℂ) - 1) * f q.out.out⁻¹ = 0 := by
        rw [sub_mul, ← hm, one_mul, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left hne
  rw [hy, hmem, hzp _ u.2, hval, mul_zero]

/-- The function attached to an orbit `q`: `y ↦ ∑_{h ∈ H} ∑_{u ∈ ⟨g⟩} [h x⁻¹ u = y] χ h`.
Source: The orbit sum for the fixed space of a coinduced line, as in the proof of
`finrank_ker_coind_line_sub_one_aux`. -/
noncomputable def orbitFun {G : Type} [Group G] [DecidableEq G] (H : Subgroup G) [Fintype H]
    (χ : H →* ℂˣ) (g : G) [Fintype (Subgroup.zpowers g)]
    (q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) (y : G) : ℂ :=
  ∑ h : H, ∑ u : Subgroup.zpowers g,
    if (h : G) * q.out.out⁻¹ * (u : G) = y then ((χ h : ℂˣ) : ℂ) else 0

theorem orbitFun_mem {G : Type} [Group G] [DecidableEq G] (H : Subgroup G) [Fintype H]
    (χ : H →* ℂˣ) (g : G) [Fintype (Subgroup.zpowers g)] (q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) (h' : H) (y : G) :
    orbitFun H χ g q ((h' : G) * y) = ((χ h' : ℂˣ) : ℂ) * orbitFun H χ g q y := by
  unfold orbitFun
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h'⁻¹) _ _ fun h => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_ite, mul_zero]
  change _ = if ((h'⁻¹ * h : H) : G) * q.out.out⁻¹ * (u : G) = y then
    ((χ h' : ℂˣ) : ℂ) * ((χ (h'⁻¹ * h) : ℂˣ) : ℂ) else 0
  refine if_congr ?_ ?_ rfl
  · rw [Subgroup.coe_mul, Subgroup.coe_inv]
    constructor
    · intro hc
      calc (h' : G)⁻¹ * h * q.out.out⁻¹ * u = (h' : G)⁻¹ * ((h : G) * q.out.out⁻¹ * u) := by
            group
        _ = (h' : G)⁻¹ * (h' * y) := by rw [hc]
        _ = y := by group
    · intro hc
      calc (h : G) * q.out.out⁻¹ * u = h' * ((h' : G)⁻¹ * h * q.out.out⁻¹ * u) := by group
        _ = h' * y := by rw [hc]
  · rw [map_mul, map_inv, Units.val_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]

theorem orbitFun_inv {G : Type} [Group G] [DecidableEq G] (H : Subgroup G) [Fintype H]
    (χ : H →* ℂˣ) (g : G) [Fintype (Subgroup.zpowers g)] (q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) (y : G) :
    orbitFun H χ g q (y * g) = orbitFun H χ g q y := by
  unfold orbitFun
  refine Finset.sum_congr rfl fun h _ => ?_
  refine Fintype.sum_equiv
    (Equiv.mulRight (⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g)⁻¹) _ _ fun u => ?_
  change _ = if (h : G) * q.out.out⁻¹ *
    ((u * (⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g)⁻¹ : Subgroup.zpowers g) : G) = y
    then ((χ h : ℂˣ) : ℂ) else 0
  refine if_congr ?_ rfl rfl
  rw [Subgroup.coe_mul, Subgroup.coe_inv]
  change _ ↔ (h : G) * q.out.out⁻¹ * ((u : G) * g⁻¹) = y
  constructor
  · intro hc
    calc (h : G) * q.out.out⁻¹ * ((u : G) * g⁻¹) = (h : G) * q.out.out⁻¹ * u * g⁻¹ := by group
      _ = y * g * g⁻¹ := by rw [hc]
      _ = y := by group
  · intro hc
    calc (h : G) * q.out.out⁻¹ * u = (h : G) * q.out.out⁻¹ * ((u : G) * g⁻¹) * g := by group
      _ = y * g := by rw [hc]

theorem orbitFun_ne {G : Type} [Group G] [DecidableEq G] (H : Subgroup G) [Fintype H]
    (χ : H →* ℂˣ) (g : G) [Fintype (Subgroup.zpowers g)] (q q' : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) (hne : q' ≠ q) :
    orbitFun H χ g q q'.out.out⁻¹ = 0 := by
  unfold orbitFun
  refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun u _ => if_neg fun hc => hne ?_
  -- `x' = u⁻¹ x h⁻¹`, so `x' H` is in the orbit of `x H`.
  have hx' : q'.out.out = (u : G)⁻¹ * q.out.out * (h : G)⁻¹ := by
    rw [← inv_inv q'.out.out, ← hc]
    group
  have hrel : q'.out ∈ MulAction.orbit (Subgroup.zpowers g) q.out := by
    refine MulAction.mem_orbit_iff.mpr ⟨u⁻¹, ?_⟩
    rw [← QuotientGroup.out_eq' q.out, ← QuotientGroup.out_eq' q'.out, Subgroup.smul_def,
      MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, hx']
    have he : ((((u⁻¹ : Subgroup.zpowers g) : G) * q.out.out)⁻¹ *
        ((u : G)⁻¹ * q.out.out * (h : G)⁻¹)) = (h : G)⁻¹ := by
      rw [Subgroup.coe_inv]
      group
    rw [he]
    exact H.inv_mem h.2
  rw [← Quotient.out_eq q', ← Quotient.out_eq q]
  exact Quotient.sound ((MulAction.orbitRel_apply).mpr hrel)

theorem orbitFun_self_ne_zero {G : Type} [Group G] [DecidableEq G] (H : Subgroup G) [Fintype H]
    (χ : H →* ℂˣ) (g : G) [Fintype (Subgroup.zpowers g)] (q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)))
    (hq : χ (ret H g q) = 1) :
    orbitFun H χ g q q.out.out⁻¹ ≠ 0 := by
  have hterm : ∀ (h : H) (u : Subgroup.zpowers g),
      (if (h : G) * q.out.out⁻¹ * (u : G) = q.out.out⁻¹ then ((χ h : ℂˣ) : ℂ) else 0) =
        ((if (h : G) * q.out.out⁻¹ * (u : G) = q.out.out⁻¹ then 1 else 0 : ℕ) : ℂ) := by
    intro h u
    by_cases hc : (h : G) * q.out.out⁻¹ * (u : G) = q.out.out⁻¹
    · rw [if_pos hc, if_pos hc, Nat.cast_one]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp u.2
      have hh : (h : G) = q.out.out⁻¹ * g ^ (-k) * q.out.out := by
        rw [zpow_neg, hk]
        calc (h : G) = (h : G) * q.out.out⁻¹ * (u : G) * (u : G)⁻¹ * q.out.out := by group
          _ = q.out.out⁻¹ * (u : G)⁻¹ * q.out.out := by rw [hc]
      have hmemk : q.out.out⁻¹ * g ^ (-k) * q.out.out ∈ H := hh ▸ h.2
      have he : h = ⟨q.out.out⁻¹ * g ^ (-k) * q.out.out, hmemk⟩ := Subtype.ext hh
      rw [he, chi_conj_eq_one H χ g q hq (-k) hmemk, Units.val_one]
    · rw [if_neg hc, if_neg hc, Nat.cast_zero]
  have hpos : 0 < ∑ h : H, ∑ u : Subgroup.zpowers g,
      (if (h : G) * q.out.out⁻¹ * (u : G) = q.out.out⁻¹ then 1 else 0 : ℕ) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ 1))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ 1))
    rw [if_pos (by simp only [OneMemClass.coe_one, one_mul, mul_one])]
    exact Nat.one_pos
  unfold orbitFun
  simp only [hterm]
  exact_mod_cast hpos.ne'

end CoinducedFixedCountProofs

set_option maxHeartbeats 400000 in
theorem finrank_ker_coind_line_sub_one_aux {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) (g : G) :
    Module.finrank ℂ (LinearMap.ker (Representation.coind H.subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ)) g -
        LinearMap.id)) =
    Nat.card {q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)) //
      χ ⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
        QuotientGroup.out_conj_pow_minimalPeriod_mem H g q.out⟩ = 1} := by
  classical
  letI : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) :=
    Fintype.ofFinite _
  set ρ := Representation.coind H.subtype
    ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ)) with hρ
  -- Elements of the kernel are `g`-invariant functions in the coinduced line.
  have hker : ∀ f : LinearMap.ker (ρ g - LinearMap.id), ∀ y, f.1.1 (y * g) = f.1.1 y := by
    intro f y
    have h1 : ρ g f.1 = f.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp f.2)
    exact congrFun (congrArg Subtype.val h1) y
  let E : LinearMap.ker (ρ g - LinearMap.id) →ₗ[ℂ]
      ({q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)) //
        χ (CoinducedFixedCountProofs.ret H g q) = 1} → ℂ) :=
    { toFun := fun f q => f.1.1 q.1.out.out⁻¹
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- The orbit functions, as elements of the kernel.
  let F : ∀ q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)),
      LinearMap.ker (ρ g - LinearMap.id) := fun q =>
    ⟨⟨CoinducedFixedCountProofs.orbitFun H χ g q,
      fun h y => CoinducedFixedCountProofs.orbitFun_mem H χ g q h y⟩, by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      apply Subtype.ext
      funext y
      exact CoinducedFixedCountProofs.orbitFun_inv H χ g q y⟩
  have hEF : ∀ q q', E (F q) q' =
      if q'.1 = q then CoinducedFixedCountProofs.orbitFun H χ g q q.out.out⁻¹ else 0 := by
    intro q q'
    by_cases hc : q'.1 = q
    · rw [if_pos hc]
      change CoinducedFixedCountProofs.orbitFun H χ g q q'.1.out.out⁻¹ = _
      rw [hc]
    · rw [if_neg hc]
      exact CoinducedFixedCountProofs.orbitFun_ne H χ g q q'.1 hc
  have hE : Function.Bijective E := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro f hf
      apply Subtype.ext
      apply Subtype.ext
      funext y
      exact CoinducedFixedCountProofs.eq_zero_of_returns H χ g f.1.1 (fun h y => f.1.2 h y)
        (hker f) (fun q hq => congrFun hf ⟨q, hq⟩) y
    · intro c
      refine ⟨∑ q, (c q / CoinducedFixedCountProofs.orbitFun H χ g q.1 q.1.out.out⁻¹) •
        F q.1, ?_⟩
      funext q'
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, hEF]
      rw [Finset.sum_eq_single q']
      · rw [if_pos rfl, div_mul_cancel₀ _
          (CoinducedFixedCountProofs.orbitFun_self_ne_zero H χ g q'.1 q'.2)]
      · intro b _ hb
        rw [if_neg (fun h => hb (Subtype.ext h).symm), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ q') h
  rw [(LinearEquiv.ofBijective E hE).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.refl _)

set_option maxHeartbeats 400000 in
theorem finrank_coindV_line_aux {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) :
    Module.finrank ℂ (Representation.coindV H.subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ))) =
    Nat.card (G ⧸ H) := by
  have h := finrank_ker_coind_line_sub_one_aux H χ 1
  rw [map_one, Module.End.one_eq_id, sub_self, LinearMap.ker_zero, finrank_top] at h
  rw [h]
  have hall : ∀ q : Quotient (MulAction.orbitRel (Subgroup.zpowers (1 : G)) (G ⧸ H)),
      χ ⟨q.out.out⁻¹ * (1 : G) ^ Function.minimalPeriod ((1 : G) • ·) q.out * q.out.out,
        QuotientGroup.out_conj_pow_minimalPeriod_mem H 1 q.out⟩ = 1 := by
    intro q
    have he : (⟨q.out.out⁻¹ * (1 : G) ^ Function.minimalPeriod ((1 : G) • ·) q.out * q.out.out,
        QuotientGroup.out_conj_pow_minimalPeriod_mem H 1 q.out⟩ : H) = 1 := by
      apply Subtype.ext
      simp only [one_pow, mul_one, inv_mul_cancel, OneMemClass.coe_one]
    rw [he, map_one]
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
  symm
  apply Nat.card_congr
  refine (Equiv.ofBijective (fun x : G ⧸ H => (Quotient.mk _ x :
    Quotient (MulAction.orbitRel (Subgroup.zpowers (1 : G)) (G ⧸ H)))) ⟨?_, ?_⟩)
  · intro a b hab
    obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp
      ((MulAction.orbitRel_apply).mp (Quotient.exact hab))
    have hk1 : (k : G) = 1 := by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp k.2
      rw [one_zpow] at hn
      exact hn.symm
    rw [← hk, Subgroup.smul_def, hk1, one_smul]
  · exact Quotient.mk_surjective

set_option maxHeartbeats 400000 in
theorem coind_line_invariants_eq_bot_aux {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) (hχ : χ ≠ 1) :
    (Representation.coind H.subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
        ((Units.coeHom ℂ).comp χ))).invariants = ⊥ := by
  obtain ⟨h, hh⟩ := DFunLike.ne_iff.mp hχ
  rw [MonoidHom.one_apply] at hh
  have hh' : ((χ h : ℂˣ) : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro h1
    exact hh (Units.ext h1)
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have hf' := (Representation.mem_invariants _ f).mp hf
  have hinv : ∀ x y : G, f.1 (x * y) = f.1 x := by
    intro x y
    exact congrFun (congrArg Subtype.val (hf' y)) x
  have hconst : ∀ y : G, f.1 y = f.1 1 := fun y => by
    simpa only [one_mul] using hinv 1 y
  have hmem : f.1 ((h : G) * 1) = ((χ h : ℂˣ) : ℂ) * f.1 1 := f.2 h 1
  rw [hconst] at hmem
  have h0 : (((χ h : ℂˣ) : ℂ) - 1) * f.1 1 = 0 := by
    rw [sub_mul, ← hmem, one_mul, sub_self]
  have hf1 : f.1 1 = 0 := (mul_eq_zero.mp h0).resolve_left hh'
  apply Subtype.ext
  funext y
  rw [hconst y, hf1]
  rfl

set_option maxHeartbeats 400000 in
theorem finrank_range_coind_line_sub_one_aux {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) (g : G) :
    (Module.finrank ℂ (LinearMap.range (Representation.coind H.subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ)) g -
        LinearMap.id)) : ℤ) =
    (Nat.card (G ⧸ H) : ℤ) -
      Nat.card {q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)) //
        χ ⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
          QuotientGroup.out_conj_pow_minimalPeriod_mem H g q.out⟩ = 1} := by
  have h := LinearMap.finrank_range_add_finrank_ker (Representation.coind H.subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ)) g -
        LinearMap.id)
  rw [finrank_ker_coind_line_sub_one_aux, finrank_coindV_line_aux] at h
  omega

end HodgeLean.Foundations.Program.G34Native
