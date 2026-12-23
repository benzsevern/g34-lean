module

public import HodgeLean.Adapters.NormalConeB3EulerChi
public import HodgeLean.Adapters.NormalConeB2Local

@[expose] public section

/-! # Diagonal cone coefficient: localizing the extended Rees algebra and the normal cone

For a localization `S = M⁻¹ R` and an ideal `I` of `R`, the extended Rees algebra of `I S` is the
localization of that of `I` at `M`, coefficient by coefficient (the version for one element is
`a3b2_isLocalization_away`). A quotient of a localization is the localization of the quotient, so
the normal cone ring `gr_{I S} S = D(I S) ⧸ (t)` is the localization of `gr_I R` at `M`.
-/

noncomputable section
namespace HodgeLean.Adapters
open LaurentPolynomial

universe u

section quot
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
  [IsLocalization M S] (K : Ideal R)

/-- A quotient of a localization is the localization of the quotient.
Source: Atiyah–Macdonald, *Introduction to Commutative Algebra*, Corollary 3.4 (localization is
exact); Mathlib, `IsLocalization.mem_map_algebraMap_iff`. -/
theorem a3b3_isLocalization_quotient :
    letI : Algebra (R ⧸ K) (S ⧸ K.map (algebraMap R S)) :=
      (Ideal.quotientMap _ (algebraMap R S) Ideal.le_comap_map).toAlgebra
    IsLocalization (M.map (Ideal.Quotient.mk K)) (S ⧸ K.map (algebraMap R S)) := by
  let : Algebra (R ⧸ K) (S ⧸ K.map (algebraMap R S)) :=
    (Ideal.quotientMap _ (algebraMap R S) Ideal.le_comap_map).toAlgebra
  have hmk : ∀ r : R, algebraMap (R ⧸ K) (S ⧸ K.map (algebraMap R S)) (Ideal.Quotient.mk K r) =
      Ideal.Quotient.mk _ (algebraMap R S r) := fun r => Ideal.quotientMap_mk
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, hm, rfl⟩
    change IsUnit (algebraMap (R ⧸ K) _ (Ideal.Quotient.mk K m))
    rw [hmk]
    exact (IsLocalization.map_units S ⟨m, hm⟩).map _
  · intro z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M s
    refine ⟨⟨Ideal.Quotient.mk K a, ⟨_, m, m.2, rfl⟩⟩, ?_⟩
    change Ideal.Quotient.mk _ s * algebraMap (R ⧸ K) _ (Ideal.Quotient.mk K m) =
      algebraMap (R ⧸ K) _ (Ideal.Quotient.mk K a)
    rw [hmk, hmk, ← map_mul, h]
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hmk, hmk, Ideal.Quotient.eq, ← map_sub,
      IsLocalization.mem_map_algebraMap_iff M S] at hxy
    obtain ⟨⟨⟨k, hk⟩, m⟩, h⟩ := hxy
    rw [← map_mul] at h
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M S).1 h
    refine ⟨⟨_, c * m, (c * m).2, rfl⟩, ?_⟩
    change Ideal.Quotient.mk K (↑(c * m)) * Ideal.Quotient.mk K a =
      Ideal.Quotient.mk K (↑(c * m)) * Ideal.Quotient.mk K b
    have hc' : (c : R) * ((a - b) * m) = c * k := hc
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub, Submonoid.coe_mul,
      show (c : R) * m * (a - b) = c * k by rw [← hc']; ring]
    exact K.mul_mem_left _ hk

end quot

section rees
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
  [IsLocalization M S] (I : Ideal R) (J : Ideal S) (hJ : I.map (algebraMap R S) = J)

include hJ in
/-- The extended Rees algebra of `I S` is the localization at `M` of that of `I`.
Source: Fulton, *Intersection Theory*, second edition, §5.1, p. 88; Atiyah–Macdonald,
*Introduction to Commutative Algebra*, Proposition 3.11; the proof of
`a3b2_isLocalization_away`. -/
theorem a3b3_isLocalization_deformation :
    letI : Algebra (a3cc3_deformationAlgebra I) (a3cc3_deformationAlgebra J) :=
      (a3b2_deformationMap (algebraMap R S) I J hJ.le).toAlgebra
    IsLocalization (M.map (algebraMap R (a3cc3_deformationAlgebra I)))
      (a3cc3_deformationAlgebra J) := by
  classical
  set φ := algebraMap R S
  set Φ := a3b2_deformationMap φ I J hJ.le
  let : Algebra (a3cc3_deformationAlgebra I) (a3cc3_deformationAlgebra J) := Φ.toAlgebra
  have hΦ : ∀ x, algebraMap (a3cc3_deformationAlgebra I) (a3cc3_deformationAlgebra J) x = Φ x :=
    fun _ => rfl
  have hcoeff : ∀ x n, ((Φ x : LaurentPolynomial S)).coeff n =
      φ ((x : LaurentPolynomial R).coeff n) := fun x n => a3b2_deformationMap_coeff _ _ _ _ x n
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, hm, rfl⟩
    rw [hΦ, a3b2_deformationMap_algebraMap]
    exact (IsLocalization.map_units S ⟨m, hm⟩).map _
  · intro b
    have hb : ∀ n : ℤ, ∃ (c : R) (d : M), c ∈ I ^ (-n).toNat ∧
        (b : LaurentPolynomial S).coeff n * φ d = φ c := by
      intro n
      have h := (a3cc3_mem_deformationAlgebra_iff J _).1 b.2 n
      have hJn : J ^ (-n).toNat = (I ^ (-n).toNat).map φ := by rw [Ideal.map_pow, hJ]
      rw [hJn, IsLocalization.mem_map_algebraMap_iff M S] at h
      obtain ⟨⟨⟨c, hc⟩, d⟩, h⟩ := h
      exact ⟨c, d, hc, h⟩
    choose c d hc hcd using hb
    set s := (b : LaurentPolynomial S).coeff.support
    set D : M := ∏ n ∈ s, d n
    let a : LaurentPolynomial R := AddMonoidAlgebra.ofCoeff
      (Finsupp.onFinset s (fun n => if n ∈ s then c n * ∏ k ∈ s.erase n, (d k : R) else 0) (by
        intro n hn
        by_contra h
        exact hn (by simp [h])))
    have ha : a ∈ a3cc3_deformationAlgebra I := by
      rw [a3cc3_mem_deformationAlgebra_iff]
      intro n
      change (if n ∈ s then c n * ∏ k ∈ s.erase n, (d k : R) else 0) ∈ _
      split_ifs
      · exact Ideal.mul_mem_right _ _ (hc n)
      · exact Ideal.zero_mem _
    refine ⟨⟨⟨a, ha⟩, ⟨_, D, D.2, rfl⟩⟩, ?_⟩
    change b * algebraMap (a3cc3_deformationAlgebra I) _ (algebraMap R _ (D : R)) =
      algebraMap (a3cc3_deformationAlgebra I) _ ⟨a, ha⟩
    rw [hΦ, hΦ, a3b2_deformationMap_algebraMap, mul_comm]
    apply Subtype.ext
    apply AddMonoidAlgebra.coeff_injective
    ext n
    change ((algebraMap S (a3cc3_deformationAlgebra J) (φ D) * b :
      a3cc3_deformationAlgebra J) : LaurentPolynomial S).coeff n =
      (Φ ⟨a, ha⟩ : LaurentPolynomial S).coeff n
    rw [a3b2_algebraMap_mul_coeff, hcoeff]
    change _ = φ (if n ∈ s then c n * ∏ k ∈ s.erase n, (d k : R) else 0)
    split_ifs with hn
    · rw [map_mul, ← hcd, mul_comm, mul_assoc, ← map_mul]
      congr 2
      rw [Submonoid.coe_finsetProd, ← Finset.mul_prod_erase s (fun k => (d k : R)) hn]
    · rw [Finsupp.notMem_support_iff.1 hn, mul_zero, map_zero]
  · intro x y hxy
    have h0 : Φ (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    have hz : ∀ n : ℤ, ∃ m : M, (m : R) * ((x - y : a3cc3_deformationAlgebra I) :
        LaurentPolynomial R).coeff n = 0 := by
      intro n
      have h := congrArg (fun p : a3cc3_deformationAlgebra J => (p : LaurentPolynomial S).coeff n)
        h0
      simp only [hcoeff] at h
      exact (IsLocalization.map_eq_zero_iff M S _).1 h
    choose e he using hz
    set s := ((x - y : a3cc3_deformationAlgebra I) : LaurentPolynomial R).coeff.support
    set D : M := ∏ n ∈ s, e n
    refine ⟨⟨_, D, D.2, rfl⟩, ?_⟩
    change (algebraMap R _ (D : R)) * x = (algebraMap R _ (D : R)) * y
    rw [← sub_eq_zero, ← mul_sub]
    apply Subtype.ext
    apply AddMonoidAlgebra.coeff_injective
    ext n
    rw [show ((algebraMap R (a3cc3_deformationAlgebra I) (D : R) * (x - y) :
        a3cc3_deformationAlgebra I) : LaurentPolynomial R).coeff n =
        (D : R) * ((x - y : a3cc3_deformationAlgebra I) : LaurentPolynomial R).coeff n from
      a3b2_algebraMap_mul_coeff _ _ _ _]
    change _ = (0 : LaurentPolynomial R).coeff n
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hn : n ∈ s
    · rw [Submonoid.coe_finsetProd, ← Finset.mul_prod_erase s (fun k => (e k : R)) hn,
        mul_comm (e n : R), mul_assoc, he, mul_zero]
    · rw [Finsupp.notMem_support_iff.1 hn, mul_zero]

end rees

section gr
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- The map of normal cone rings induced by a ring map carrying `I` into `J`, through the special
fibres of the extended Rees algebras. -/
def a3b3_grMap (φ : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map φ ≤ J) :
    a3cc3_normalConeRing I →+* a3cc3_normalConeRing J :=
  (a3b1_specialFiberAlgEquiv S J).toRingEquiv.toRingHom.comp
    ((Ideal.quotientMap _ (a3b2_deformationMap φ I J h) (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
        a3b2_deformationMap_parameter]
      exact Ideal.subset_span (Set.mem_singleton _))).comp
      (a3b1_specialFiberAlgEquiv R I).symm.toRingEquiv.toRingHom)

theorem a3b3_grMap_coneQuotient (φ : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map φ ≤ J) :
    (a3b3_grMap φ I J h).comp (a3b2_coneQuotient I) =
      (a3b2_coneQuotient J).comp (a3b2_deformationMap φ I J h) := by
  ext g
  simp [a3b3_grMap, a3b2_coneQuotient]

theorem a3b3_grMap_coneQuotient_apply (φ : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map φ ≤ J)
    (x : a3cc3_deformationAlgebra I) :
    a3b3_grMap φ I J h (a3b2_coneQuotient I x) =
      a3b2_coneQuotient J (a3b2_deformationMap φ I J h x) :=
  RingHom.congr_fun (a3b3_grMap_coneQuotient φ I J h) x

/-- Ring maps out of a normal cone ring agree when they agree after the cone quotient. -/
theorem a3b3_gr_ringHom_ext {I : Ideal R} (f g : a3cc3_normalConeRing I →+* T)
    (hfg : f.comp (a3b2_coneQuotient I) = g.comp (a3b2_coneQuotient I)) : f = g := by
  refine RingHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := a3b3_coneQuotient_surjective I x
  exact RingHom.congr_fun hfg y

theorem a3b3_coneMap_eq_grMap (I 𝔞 : Ideal R) :
    a3b3_coneMap I 𝔞 = a3b3_grMap (Ideal.Quotient.mk 𝔞) I (I.map (Ideal.Quotient.mk 𝔞)) le_rfl :=
  rfl

theorem a3b3_grMap_algebraMap (φ : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map φ ≤ J)
    (r : R) : a3b3_grMap φ I J h (algebraMap R _ r) = algebraMap S _ (φ r) := by
  rw [← a3b3_coneQuotient_algebraMap, a3b3_grMap_coneQuotient_apply,
    a3b2_deformationMap_algebraMap, a3b3_coneQuotient_algebraMap]

theorem a3b3_grMap_comp (φ : R →+* S) (ψ : S →+* T) (I : Ideal R) (J : Ideal S) (K : Ideal T)
    (h₁ : I.map φ ≤ J) (h₂ : J.map ψ ≤ K) :
    (a3b3_grMap ψ J K h₂).comp (a3b3_grMap φ I J h₁) =
      a3b3_grMap (ψ.comp φ) I K
        (by rw [← Ideal.map_map]; exact (Ideal.map_mono h₁).trans h₂) := by
  apply a3b3_gr_ringHom_ext
  rw [RingHom.comp_assoc, a3b3_grMap_coneQuotient, ← RingHom.comp_assoc, a3b3_grMap_coneQuotient,
    RingHom.comp_assoc, a3b2_deformationMap_comp, a3b3_grMap_coneQuotient]

theorem a3b3_grMap_congr (φ ψ : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map φ ≤ J)
    (h' : I.map ψ ≤ J) (e : φ = ψ) : a3b3_grMap φ I J h = a3b3_grMap ψ I J h' := by
  subst e; rfl

end gr

section grLoc
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
  [IsLocalization M S] (I : Ideal R) (J : Ideal S) (hJ : I.map (algebraMap R S) = J)

include hJ in
/-- The normal cone ring of `I S` is the localization at `M` of that of `I`.
Source: Fulton, *Intersection Theory*, second edition, §5.1, p. 88 and Appendix B.6.2 (normal cones
are local); theorem `a3b3_isLocalization_deformation`. -/
theorem a3b3_isLocalization_gr :
    letI : Algebra (a3cc3_normalConeRing I) (a3cc3_normalConeRing J) :=
      (a3b3_grMap (algebraMap R S) I J hJ.le).toAlgebra
    IsLocalization (M.map (algebraMap R (a3cc3_normalConeRing I))) (a3cc3_normalConeRing J) := by
  set Φ := a3b2_deformationMap (algebraMap R S) I J hJ.le
  set γ := a3b3_grMap (algebraMap R S) I J hJ.le
  let : Algebra (a3cc3_deformationAlgebra I) (a3cc3_deformationAlgebra J) := Φ.toAlgebra
  have hL := a3b3_isLocalization_deformation M I J hJ
  have := hL
  let : Algebra (a3cc3_normalConeRing I) (a3cc3_normalConeRing J) := γ.toAlgebra
  have hγ : ∀ x, algebraMap (a3cc3_normalConeRing I) (a3cc3_normalConeRing J) x = γ x :=
    fun _ => rfl
  have hcq : ∀ m : R, a3b2_coneQuotient I (algebraMap R _ m) = algebraMap R _ m :=
    a3b3_coneQuotient_algebraMap I
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, hm, rfl⟩
    rw [hγ, a3b3_grMap_algebraMap]
    exact (IsLocalization.map_units S ⟨m, hm⟩).map _
  · intro z
    obtain ⟨b, rfl⟩ := a3b3_coneQuotient_surjective J z
    obtain ⟨⟨a, ⟨_, m, hm, rfl⟩⟩, h⟩ := IsLocalization.surj (M.map (algebraMap R (a3cc3_deformationAlgebra I))) b
    refine ⟨⟨a3b2_coneQuotient I a, ⟨_, m, hm, rfl⟩⟩, ?_⟩
    change a3b2_coneQuotient J b * γ (algebraMap R _ m) = γ (a3b2_coneQuotient I a)
    change b * Φ (algebraMap R _ m) = Φ a at h
    rw [← hcq, a3b3_grMap_coneQuotient_apply, a3b3_grMap_coneQuotient_apply, ← map_mul, h]
  · intro x y hxy
    obtain ⟨a, rfl⟩ := a3b3_coneQuotient_surjective I x
    obtain ⟨b, rfl⟩ := a3b3_coneQuotient_surjective I y
    change γ (a3b2_coneQuotient I a) = γ (a3b2_coneQuotient I b) at hxy
    rw [a3b3_grMap_coneQuotient_apply, a3b3_grMap_coneQuotient_apply, ← sub_eq_zero,
      ← RingHom.map_sub (a3b2_coneQuotient J) (Φ a) (Φ b), ← RingHom.map_sub Φ a b,
      ← RingHom.mem_ker, a3b3_ker_coneQuotient, Ideal.mem_span_singleton'] at hxy
    obtain ⟨c', hc'⟩ := hxy
    obtain ⟨⟨c, ⟨_, m, hm, rfl⟩⟩, hc⟩ := IsLocalization.surj (M.map (algebraMap R (a3cc3_deformationAlgebra I))) c'
    change c' * Φ (algebraMap R _ m) = Φ c at hc
    have h1 : Φ ((a - b) * algebraMap R _ m) = Φ (c * a3cc3_parameter I) := by
      rw [map_mul, map_mul, ← hc', mul_comm c', mul_assoc, hc, a3b2_deformationMap_parameter,
        mul_comm]
    obtain ⟨⟨_, m', hm', rfl⟩, h2⟩ := IsLocalization.exists_of_eq (M := M.map (algebraMap R (a3cc3_deformationAlgebra I))) h1
    refine ⟨⟨_, m' * m, M.mul_mem hm' hm, rfl⟩, ?_⟩
    change algebraMap R _ (m' * m) * a3b2_coneQuotient I a =
      algebraMap R _ (m' * m) * a3b2_coneQuotient I b
    change algebraMap R _ m' * ((a - b) * algebraMap R _ m) =
      algebraMap R _ m' * (c * a3cc3_parameter I) at h2
    rw [← sub_eq_zero, ← mul_sub, ← RingHom.map_sub (a3b2_coneQuotient I) a b, ← hcq, ← map_mul,
      show algebraMap R (a3cc3_deformationAlgebra I) (m' * m) * (a - b) =
      algebraMap R _ m' * ((a - b) * algebraMap R _ m) by rw [map_mul]; ring, h2, map_mul, map_mul,
      a3b3_coneQuotient_parameter, mul_zero, mul_zero]

end grLoc

end HodgeLean.Adapters
