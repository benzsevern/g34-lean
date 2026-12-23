module

public import Mathlib

/-! # A2-W, U3a-L: a `ℤ/n`-basis of the `n`-torsion from torsion counts

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 (the level structure of the moduli `ℳ`).

For an additive group `M` whose `d`-torsion has `d ^ r` elements for every `d > 0` (the torsion of an abelian variety
of dimension `g` in characteristic `0`, `r = 2g`), the `n`-torsion has a `ℤ/n`-basis: `r` elements `e i` with
`n • e i = 0` such that `c ↦ ∑ (c i) • e i` is a bijection from `(Fin r → Fin n)` onto the `n`-torsion
(`exists_levelBasis_of_card_torsionBy`, body). The proof is elementary: a level frame (`IsLevelFrame`) asks for
`(n / q) • e i` independent modulo every prime `q ∣ n`; frames lift along `p •` (counting: `p •` maps the `pm`-torsion
onto the `m`-torsion), combine across coprime levels, exist at primes (an `𝔽_p`-basis), and give the injectivity
of the coefficient map by induction on `n`.
-/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Library.Families.TorsionLevelBasis

open Submodule

variable {M : Type*} [AddCommGroup M]

/-- **Level frame.** `e : Fin r → M` is a level-`n` frame: `n • e i = 0`, and for every prime `q ∣ n` the elements
`(n / q) • e i` are independent modulo `q`.
Source: Lang, *Algebra*, 3rd ed. (2002), I, §8, Thm. 8.2 and its proof (structure of finite abelian `p`-groups;
citation not checked against the text). -/
structure IsLevelFrame (n r : ℕ) (e : Fin r → M) : Prop where
  /-- Each element is `n`-torsion. -/
  torsion : ∀ i, (n : ℤ) • e i = 0
  /-- The bottom layer at each prime `q ∣ n` is independent modulo `q`. -/
  indep : ∀ q : ℕ, q.Prime → q ∣ n → ∀ b : Fin r → ℤ,
    ∑ i, b i • (((n / q : ℕ) : ℤ) • e i) = 0 → ∀ i, (q : ℤ) ∣ b i

/-- **A level frame has independent coefficients modulo `n` (body).** Source: Lang, *Algebra*, 3rd ed. (2002), I,
§8, Thm. 8.2 (citation not checked against the text); induction on `n` through a prime factor. -/
theorem IsLevelFrame.dvd_of_sum_eq_zero {r : ℕ} : ∀ (n : ℕ), 0 < n → ∀ (e : Fin r → M),
    IsLevelFrame n r e → ∀ (c : Fin r → ℤ), ∑ i, c i • e i = 0 → ∀ i, (n : ℤ) ∣ c i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn e he c hc i
  by_cases h1 : n = 1
  · subst h1
    simp
  obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd h1
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hmlt : m < q * m := (lt_mul_iff_one_lt_left hm).2 hq.one_lt
  have he' : IsLevelFrame m r (fun j ↦ (q : ℤ) • e j) := by
    refine ⟨fun j ↦ ?_, fun q' hq' hq'm b hb ↦ ?_⟩
    · rw [smul_smul, mul_comm, ← Nat.cast_mul]
      exact he.torsion j
    · refine he.indep q' hq' (dvd_mul_of_dvd_right hq'm q) b ?_
      rw [Nat.mul_div_assoc q hq'm]
      have hstep : ∀ j, b j • (((q * (m / q') : ℕ) : ℤ) • e j) =
          b j • (((m / q' : ℕ) : ℤ) • ((q : ℤ) • e j)) := fun j ↦ by
        rw [smul_smul ((m / q' : ℕ) : ℤ), Nat.cast_mul, mul_comm]
      simpa only [hstep] using hb
  have hsum : ∑ j, c j • ((q : ℤ) • e j) = 0 := by
    have hcomm : ∑ j, c j • ((q : ℤ) • e j) = (q : ℤ) • ∑ j, c j • e j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
    rw [hcomm, hc, smul_zero]
  have hdvd : ∀ j, ∃ d : ℤ, c j = (m : ℤ) * d := fun j ↦ ih m hmlt hm _ he' c hsum j
  choose d hd using hdvd
  have hd' : ∑ j, d j • ((((q * m) / q : ℕ) : ℤ) • e j) = 0 := by
    rw [Nat.mul_div_cancel_left m hq.pos]
    have hstep : ∀ j, d j • ((m : ℤ) • e j) = c j • e j := fun j ↦ by
      rw [smul_smul, mul_comm, ← hd j]
    simpa only [hstep] using hc
  obtain ⟨k, hk⟩ := he.indep q hq (dvd_mul_right q m) d hd' i
  rw [hd i, hk]
  exact ⟨k, by push_cast; ring⟩

/-- **Frames lift along `p •` (body).** A level-`m` frame `e'` with `p ∣ m` and elements `e i` with `p • e i = e' i`
give a level-`pm` frame.
Source: Lang, *Algebra*, 3rd ed. (2002), I, §8, proof of Thm. 8.2 (citation not checked against the text). -/
theorem IsLevelFrame.lift {m r p : ℕ} {e' : Fin r → M} (he' : IsLevelFrame m r e') (hp : p.Prime)
    (hpm : p ∣ m) (e : Fin r → M) (he : ∀ i, (p : ℤ) • e i = e' i) : IsLevelFrame (p * m) r e where
  torsion i := by rw [Nat.cast_mul, mul_comm, mul_smul, he i, he'.torsion i]
  indep q hq hqpm b hb i := by
    have hqm : q ∣ m := by
      rcases (Nat.Prime.dvd_mul hq).1 hqpm with h | h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).1 h
        exact hpm
      · exact h
    refine he'.indep q hq hqm b ?_ i
    rw [Nat.mul_div_assoc p hqm] at hb
    have hstep : ∀ j, b j • (((p * (m / q) : ℕ) : ℤ) • e j) = b j • (((m / q : ℕ) : ℤ) • e' j) := fun j ↦ by
      rw [← he j, smul_smul ((m / q : ℕ) : ℤ), Nat.cast_mul, mul_comm]
    simpa only [hstep] using hb

/-- **Frames combine across coprime levels (body).** A level-`m` frame `e'` and a level-`p` frame `f`, `p` prime
with `p ∤ m`, give the level-`pm` frame `e' + f`. Source: Lang, *Algebra*, 3rd ed. (2002), I, §8, Thm. 8.1
(primary decomposition; citation not checked against the text). -/
theorem IsLevelFrame.add_prime {m r p : ℕ} {e' f : Fin r → M} (he' : IsLevelFrame m r e') (hp : p.Prime)
    (hpm : ¬ p ∣ m) (hf : IsLevelFrame p r f) : IsLevelFrame (p * m) r (e' + f) where
  torsion i := by
    have h1 : ((p * m : ℕ) : ℤ) • e' i = 0 := by rw [Nat.cast_mul, mul_smul, he'.torsion i, smul_zero]
    have h2 : ((p * m : ℕ) : ℤ) • f i = 0 := by
      rw [Nat.cast_mul, mul_comm, mul_smul, hf.torsion i, smul_zero]
    rw [Pi.add_apply, smul_add, h1, h2, add_zero]
  indep q hq hqpm b hb i := by
    rcases (Nat.Prime.dvd_mul hq).1 hqpm with hqp | hqm
    · have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp
      subst hqp'
      rw [Nat.mul_div_cancel_left m hq.pos] at hb
      have hstep : ∀ j, b j • ((m : ℤ) • (e' + f) j) = (b j * m) • (((q / q : ℕ) : ℤ) • f j) := fun j ↦ by
        rw [Nat.div_self hq.pos, Nat.cast_one, one_smul, Pi.add_apply, smul_add, he'.torsion j, zero_add,
          smul_smul]
      have hdvd := hf.indep q hq dvd_rfl (fun j ↦ b j * m) (by simpa only [hstep] using hb) i
      exact (Int.Prime.dvd_mul' hq hdvd).resolve_right (by exact_mod_cast hpm)
    · have hqp : q ≠ p := fun h ↦ hpm (h ▸ hqm)
      rw [Nat.mul_div_assoc p hqm] at hb
      have hfz : ∀ j, ((p * (m / q) : ℕ) : ℤ) • f j = 0 := fun j ↦ by
        rw [Nat.cast_mul, mul_comm, mul_smul, hf.torsion j, smul_zero]
      have hstep : ∀ j, b j • (((p * (m / q) : ℕ) : ℤ) • (e' + f) j) =
          (b j * p) • (((m / q : ℕ) : ℤ) • e' j) := fun j ↦ by
        rw [Pi.add_apply, smul_add, hfz j, add_zero, smul_smul, smul_smul, Nat.cast_mul, mul_assoc]
      have hdvd := he'.indep q hq hqm (fun j ↦ b j * p) (by simpa only [hstep] using hb) i
      exact (Int.Prime.dvd_mul' hq hdvd).resolve_right
        (fun h ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 (by exact_mod_cast h)))

/-- **Independent elements in an `𝔽_p`-vector space of order `p ^ r` (body).** A finite `ZMod p`-module `V` with
`p ^ r` elements has `r` elements whose images under an injective additive map `φ : V → M` are independent modulo
`p`: an integer relation `∑ b i • φ (v i) = 0` has every `b i` divisible by `p`.
Source: Mathlib `Module.Basis.ofVectorSpace` and `Finsupp.equivFunOnFinite` (checked against source). -/
theorem exists_indep_zmod {p r : ℕ} (hp : p.Prime) {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (hcard : Nat.card V = p ^ r) (φ : V → M) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hinj : Function.Injective φ) :
    ∃ v : Fin r → V, ∀ b : Fin r → ℤ, ∑ i, b i • φ (v i) = 0 → ∀ i, (p : ℤ) ∣ b i := by
  have : Fact p.Prime := ⟨hp⟩
  let b := Module.Basis.ofVectorSpace (ZMod p) V
  have : Finite (Module.Basis.ofVectorSpaceIndex (ZMod p) V) := Finite.of_injective _ b.injective
  have hι : Nat.card (Module.Basis.ofVectorSpaceIndex (ZMod p) V) = r := by
    have h := Nat.card_congr (b.repr.toEquiv.trans Finsupp.equivFunOnFinite)
    rw [hcard, Nat.card_fun, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hp.two_le h).symm
  let eι := (Finite.equivFin (Module.Basis.ofVectorSpaceIndex (ZMod p) V)).trans (finCongr hι)
  let φ' : V →+ M := AddMonoidHom.mk' φ hadd
  refine ⟨fun i ↦ b (eι.symm i), fun c hc i ↦ ?_⟩
  have hlin := b.linearIndependent.comp eι.symm eι.symm.injective
  rw [Fintype.linearIndependent_iff] at hlin
  have h0 : ∑ j, ((c j : ℤ) : ZMod p) • (b ∘ eι.symm) j = 0 := by
    apply hinj
    have hmap : φ (∑ j, ((c j : ℤ) : ZMod p) • (b ∘ eι.symm) j) = ∑ j, c j • φ (b (eι.symm j)) := by
      simp only [Int.cast_smul_eq_zsmul]
      exact (map_sum φ' _ _).trans (Finset.sum_congr rfl fun j _ ↦ map_zsmul φ' _ _)
    rw [hmap, hc]
    exact (map_zero φ').symm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) p).1 (hlin _ h0 i)

/-- **Frames at a prime (body).** If the `p`-torsion has `p ^ r` elements, `r` independent elements of it (an
`𝔽_p`-basis, `exists_indep_zmod`) form a level-`p` frame.
Source: Mathlib `AddCommGroup.zmodModule` (checked against source). -/
theorem exists_isLevelFrame_prime {r p : ℕ} (hp : p.Prime)
    (hcard : Nat.card (torsionBy ℤ M (p : ℤ)) = p ^ r) : ∃ e : Fin r → M, IsLevelFrame p r e := by
  have hV : ∀ x : torsionBy ℤ M (p : ℤ), p • x = 0 := fun x ↦ by
    have hx := x.2
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul] at hx
    exact Subtype.ext (by simpa using hx)
  let : Module (ZMod p) (torsionBy ℤ M (p : ℤ)) := AddCommGroup.zmodModule hV
  have : Finite (torsionBy ℤ M (p : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  obtain ⟨v, hv⟩ := exists_indep_zmod (M := M) hp hcard (fun x ↦ (x : M)) (fun _ _ ↦ rfl)
    Subtype.val_injective
  refine ⟨fun i ↦ (v i : M), fun i ↦ ?_, fun q hq hqp c hc i ↦ ?_⟩
  · have hi := (v i).2
    rwa [Submodule.mem_torsionBy_iff] at hi
  · have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp
    rw [hqp', Nat.div_self hp.pos, Nat.cast_one] at hc
    rw [hqp']
    simp only [one_smul] at hc
    exact hv c hc i

/-- **`p •` maps the `pm`-torsion onto the `m`-torsion (body),** when the `d`-torsion has `d ^ r` elements for
every `d > 0`: the kernel is the `p`-torsion, so the image has `(pm) ^ r / p ^ r = m ^ r` elements.
Source: Mathlib `AddSubgroup.card_mul_index`, `AddSubgroup.index_ker` (checked against source). -/
theorem exists_smul_eq_of_card {r p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hcard : ∀ d : ℕ, 0 < d → Nat.card (torsionBy ℤ M (d : ℤ)) = d ^ r) (y : M) (hy : (m : ℤ) • y = 0) :
    ∃ x : M, ((p * m : ℕ) : ℤ) • x = 0 ∧ (p : ℤ) • x = y := by
  have hpm : 0 < p * m := Nat.mul_pos hp.pos hm
  let φ : torsionBy ℤ M ((p * m : ℕ) : ℤ) →+ torsionBy ℤ M (m : ℤ) :=
    { toFun := fun x ↦ ⟨(p : ℤ) • (x : M), by
        have hx := x.2
        rw [Submodule.mem_torsionBy_iff] at hx ⊢
        rw [smul_smul, mul_comm, ← Nat.cast_mul]
        exact hx⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp [smul_add]) }
  have hk : ∀ x : torsionBy ℤ M ((p * m : ℕ) : ℤ), x ∈ φ.ker ↔ (x : M) ∈ torsionBy ℤ M (p : ℤ) := by
    intro x
    rw [AddMonoidHom.mem_ker, Submodule.mem_torsionBy_iff, Subtype.ext_iff]
    rfl
  have hmem : ∀ z : torsionBy ℤ M (p : ℤ), (z : M) ∈ torsionBy ℤ M ((p * m : ℕ) : ℤ) := fun z ↦ by
    have hz := z.2
    rw [Submodule.mem_torsionBy_iff] at hz ⊢
    rw [Nat.cast_mul, mul_comm, mul_smul, hz, smul_zero]
  have hker : Nat.card φ.ker = p ^ r := by
    rw [← hcard p hp.pos]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, (hk x.1).1 x.2⟩
        invFun := fun z ↦ ⟨⟨z.1, hmem z⟩, (hk _).2 z.2⟩
        left_inv := fun x ↦ rfl
        right_inv := fun z ↦ rfl }
  have hcm := AddSubgroup.card_mul_index φ.ker
  rw [AddSubgroup.index_ker, hker, hcard _ hpm, Nat.mul_pow] at hcm
  have hrange : Nat.card φ.range = Nat.card (torsionBy ℤ M (m : ℤ)) := by
    rw [hcard m hm]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos r) hcm
  have : Finite (torsionBy ℤ M (m : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard m hm]; exact pow_ne_zero _ hm.ne')
  have htop : φ.range = ⊤ := AddSubgroup.eq_top_of_card_eq _ hrange
  obtain ⟨x, hx⟩ := (AddMonoidHom.range_eq_top.1 htop)
    ⟨y, by rw [Submodule.mem_torsionBy_iff]; exact hy⟩
  refine ⟨x, ?_, congrArg Subtype.val hx⟩
  have hx2 := x.2
  rwa [Submodule.mem_torsionBy_iff] at hx2

/-- **Level frames exist at every level (body),** when the `d`-torsion has `d ^ r` elements for every `d > 0`. Source:
Lang, *Algebra*, 3rd ed. (2002), I, §8, Thm. 8.2 (citation not checked against the text); induction on `n` through a
prime factor `p`: lift along `p •` when `p ∣ n / p` (`IsLevelFrame.lift`), add a level-`p` frame otherwise
(`IsLevelFrame.add_prime`). -/
theorem exists_isLevelFrame {r : ℕ}
    (hcard : ∀ d : ℕ, 0 < d → Nat.card (torsionBy ℤ M (d : ℤ)) = d ^ r) :
    ∀ n : ℕ, 0 < n → ∃ e : Fin r → M, IsLevelFrame n r e := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  by_cases h1 : n = 1
  · subst h1
    refine ⟨0, ⟨fun i ↦ by simp, fun q hq hq1 ↦ ?_⟩⟩
    exact absurd (Nat.le_of_dvd one_pos hq1) (by have := hq.two_le; omega)
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd h1
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hmlt : m < p * m := (lt_mul_iff_one_lt_left hm).2 hp.one_lt
  obtain ⟨e', he'⟩ := ih m hmlt hm
  by_cases hpm : p ∣ m
  · have hlift : ∀ i, ∃ x : M, ((p * m : ℕ) : ℤ) • x = 0 ∧ (p : ℤ) • x = e' i :=
      fun i ↦ exists_smul_eq_of_card hp hm hcard (e' i) (he'.torsion i)
    choose e _ he2 using hlift
    exact ⟨e, he'.lift hp hpm e he2⟩
  · obtain ⟨f, hf⟩ := exists_isLevelFrame_prime hp (hcard p hp.pos)
    exact ⟨e' + f, he'.add_prime hp hpm hf⟩

/-- **A `ℤ/n`-basis of the `n`-torsion (body).** If the `d`-torsion of `M` has `d ^ r` elements for every `d > 0`,
then for `n > 0` there are `e : Fin r → M` with `n • e i = 0` such that `c ↦ ∑ (c i) • e i` is injective on
`Fin r → Fin n` and onto the `n`-torsion. Source: Lang, *Algebra*, 3rd ed. (2002), I, §8, Thm. 8.2 (citation not
checked against the text); Mumford, *Abelian Varieties*, 2nd ed. (1974), §4, Prop. (the case `M = X(k)`, citation not
checked against the text). -/
theorem exists_levelBasis_of_card_torsionBy {r : ℕ}
    (hcard : ∀ d : ℕ, 0 < d → Nat.card (torsionBy ℤ M (d : ℤ)) = d ^ r) {n : ℕ} (hn : 0 < n) :
    ∃ e : Fin r → M, (∀ i, n • e i = 0) ∧
      (∀ c c' : Fin r → Fin n, ∑ i, (c i : ℕ) • e i = ∑ i, (c' i : ℕ) • e i → c = c') ∧
      ∀ x : M, n • x = 0 → ∃ c : Fin r → Fin n, ∑ i, (c i : ℕ) • e i = x := by
  obtain ⟨e, he⟩ := exists_isLevelFrame hcard n hn
  have hinj : ∀ c c' : Fin r → Fin n, ∑ i, (c i : ℕ) • e i = ∑ i, (c' i : ℕ) • e i → c = c' := by
    intro c c' h
    have h0 : ∑ i, (((c i : ℕ) : ℤ) - ((c' i : ℕ) : ℤ)) • e i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul, h, sub_self]
    funext i
    have hd := IsLevelFrame.dvd_of_sum_eq_zero n hn e he _ h0 i
    have h1 := (c i).isLt
    have h2 := (c' i).isLt
    have hz : ((c i : ℕ) : ℤ) - ((c' i : ℕ) : ℤ) = 0 :=
      Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  refine ⟨e, fun i ↦ by rw [← natCast_zsmul]; exact he.torsion i, hinj, fun x hx ↦ ?_⟩
  have hmemΦ : ∀ c : Fin r → Fin n, ∑ i, (c i : ℕ) • e i ∈ torsionBy ℤ M (n : ℤ) := fun c ↦ by
    rw [Submodule.mem_torsionBy_iff, Finset.smul_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← natCast_zsmul, smul_smul, mul_comm, ← smul_smul, he.torsion i, smul_zero]
  let Φ : (Fin r → Fin n) → torsionBy ℤ M (n : ℤ) := fun c ↦ ⟨∑ i, (c i : ℕ) • e i, hmemΦ c⟩
  have hΦ : Function.Injective Φ := fun c c' h ↦ hinj c c' (congrArg Subtype.val h)
  have hcardT : Nat.card (torsionBy ℤ M (n : ℤ)) = n ^ r := hcard n hn
  have : Finite (torsionBy ℤ M (n : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardT]; exact pow_ne_zero _ hn.ne')
  have hbij : Function.Bijective Φ :=
    hΦ.bijective_of_nat_card_le (le_of_eq (by rw [hcardT, Nat.card_fun, Nat.card_fin, Nat.card_fin]))
  obtain ⟨c, hc⟩ := hbij.2 ⟨x, by rw [Submodule.mem_torsionBy_iff, natCast_zsmul]; exact hx⟩
  exact ⟨c, congrArg Subtype.val hc⟩

end HodgeLean.Foundations.Library.Families.TorsionLevelBasis

#print axioms HodgeLean.Foundations.Library.Families.TorsionLevelBasis.exists_levelBasis_of_card_torsionBy
