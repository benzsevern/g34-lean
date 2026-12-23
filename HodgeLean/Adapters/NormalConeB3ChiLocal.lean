module

public import HodgeLean.Adapters.NormalConeB3ChiCone
public import HodgeLean.Adapters.NormalConeB3LocRees
public import HodgeLean.Adapters.NormalConeB2Cycle

@[expose] public section

/-! # Diagonal cone coefficient: the Euler characteristic read on a chart

Let `B = R_𝔭` be the localization of a ring `R` at a prime, `rs` a sequence of `R` whose image
in `B` is regular, `K` an ideal of `R` and `π : R → Γ` a surjection with kernel `K`. With
`G = gr_{(rs) Γ} Γ`, the normal cone of `Γ ≅ R/K` along `(rs)`, and `P₀` the prime of
`gr_{(rs)} R` over the generic point of the fibre of the cone of `B` over the closed point, for
every cutoff `m ≥ |rs|` the Euler characteristic `χ_m^B(B/K B, B/(rs) B)` is the length of
`G_Q` at a prime `Q` of `G` over `P₀`, and zero when there is none. The cone of `B/K B` is the
localization of `G` (`a3b3_isLocalization_gr`), and primes over `P₀` match the primes of the
local cone over `𝔪 · gr`.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits IsLocalRing

universe u



section loc
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] (N : Submonoid A)
  [IsLocalization N S]

include N in
/-- Ideals of a localization with the same contraction are equal.
Source: Mathlib, `IsLocalization.map_under`. -/
theorem a3b3_eq_of_comap_eq {J J' : Ideal S}
    (h : J.comap (algebraMap A S) = J'.comap (algebraMap A S)) : J = J' := by
  rw [← IsLocalization.map_under N S J, ← IsLocalization.map_under N S J']
  exact congrArg _ h

include N in
/-- A localization at a prime of a localization is the localization at the contracted prime,
so the two have equal length.
Source: Mathlib, `IsLocalization.isLocalization_isLocalization_atPrime_isLocalization`. -/
theorem a3b3_length_localization_atPrime_comap (Q : Ideal S) [Q.IsPrime] :
    Module.length (Localization.AtPrime Q) (Localization.AtPrime Q) =
      Module.length (Localization.AtPrime (Q.comap (algebraMap A S)))
        (Localization.AtPrime (Q.comap (algebraMap A S))) := by
  have : IsLocalization.AtPrime (Localization.AtPrime Q) (Q.comap (algebraMap A S)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization N
      (Localization.AtPrime Q) Q
  exact a3b2_length_eq_of_ringEquiv (IsLocalization.algEquiv (Q.comap (algebraMap A S)).primeCompl
    (Localization.AtPrime (Q.comap (algebraMap A S))) (Localization.AtPrime Q)).toRingEquiv |>.symm

/-- Equal primes have localizations of equal length. -/
theorem a3b3_length_atPrime_congr {Q₁ Q₂ : Ideal S} [Q₁.IsPrime] [Q₂.IsPrime] (h : Q₁ = Q₂) :
    Module.length (Localization.AtPrime Q₁) (Localization.AtPrime Q₁) =
      Module.length (Localization.AtPrime Q₂) (Localization.AtPrime Q₂) := by
  subst h
  rfl

end loc

section chart
variable {R B Γ : Type u} [CommRing R] [CommRing B] [CommRing Γ] [Algebra R B]
  (𝔭 : Ideal R) [𝔭.IsPrime] [IsLocalization.AtPrime B 𝔭] (rs : List R) (K : Ideal R)
  (π : R →+* Γ) (hπ : Function.Surjective π) (hker : RingHom.ker π = K)

/-- The map of normal cones from `R` to its localization `B`. -/
abbrev a3b3_grLoc : a3cc3_normalConeRing (Ideal.ofList rs) →+*
    a3cc3_normalConeRing (Ideal.ofList (rs.map (algebraMap R B))) :=
  a3b3_grMap (algebraMap R B) (Ideal.ofList rs) _ (Ideal.map_ofList _ _).le

/-- The prime of `gr_{(rs)} R` over the generic point of the fibre of the cone of `B` over the
closed point: the contraction of `𝔪 · gr_{(rs)} B` with `𝔪 = 𝔭 B`. -/
def a3b3_fibrePrime : Ideal (a3cc3_normalConeRing (Ideal.ofList rs)) :=
  ((𝔭.map (algebraMap R B)).map (algebraMap B (a3cc3_normalConeRing
    (Ideal.ofList (rs.map (algebraMap R B)))))).comap (a3b3_grLoc (B := B) rs)

/-- The map of normal cones from `R` to `Γ`. -/
abbrev a3b3_grSub : a3cc3_normalConeRing (Ideal.ofList rs) →+*
    a3cc3_normalConeRing ((Ideal.ofList rs).map π) :=
  a3b3_grMap π (Ideal.ofList rs) _ le_rfl

variable {rs} in
/-- The closed point of `B` is the contraction of `𝔪 · gr_{(xs)} B`. -/
theorem a3b3_comap_map_maximal (hreg : RingTheory.Sequence.IsRegular B (rs.map (algebraMap R B))) :
    haveI := IsLocalization.AtPrime.isLocalRing B 𝔭
    ((maximalIdeal B).map (algebraMap B (a3cc3_normalConeRing
      (Ideal.ofList (rs.map (algebraMap R B)))))).comap (algebraMap B _) = maximalIdeal B ∧
    ((maximalIdeal B).map (algebraMap B (a3cc3_normalConeRing
      (Ideal.ofList (rs.map (algebraMap R B)))))).IsPrime := by
  have := IsLocalization.AtPrime.isLocalRing B 𝔭
  have hle : Ideal.ofList (rs.map (algebraMap R B)) ≤ maximalIdeal B := by
    refine le_maximalIdeal fun h => hreg.2 ?_
    rw [h, smul_eq_mul, Ideal.mul_top]
  have hP := a3b3_grFibre_isPrime hreg (maximalIdeal B) hle
  refine ⟨((maximalIdeal.isMaximal B).eq_of_le (Ideal.comap_ne_top _ hP.ne_top)
    Ideal.le_comap_map).symm, hP⟩

variable {𝔭 rs} in
/-- The fibre prime is prime, lies over `𝔭`, and lies in every prime of `gr_{(rs)} R` over `𝔭`.
Source: Mathlib, `IsLocalization.isPrime_of_isPrime_disjoint` and
`IsLocalization.under_map_of_isPrime_disjoint`; theorems `a3b3_isLocalization_gr` and
`a3b3_comap_map_maximal`. -/
theorem a3b3_fibrePrime_spec (hreg : RingTheory.Sequence.IsRegular B (rs.map (algebraMap R B))) :
    (a3b3_fibrePrime (B := B) 𝔭 rs).IsPrime ∧
    (a3b3_fibrePrime (B := B) 𝔭 rs).comap (algebraMap R _) = 𝔭 ∧
    ∀ P : Ideal (a3cc3_normalConeRing (Ideal.ofList rs)), P.IsPrime →
      P.comap (algebraMap R _) = 𝔭 → a3b3_fibrePrime (B := B) 𝔭 rs ≤ P := by
  have := IsLocalization.AtPrime.isLocalRing B 𝔭
  have h𝔪 : 𝔭.map (algebraMap R B) = maximalIdeal B :=
    IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 B
  obtain ⟨hc, hP⟩ := a3b3_comap_map_maximal (B := B) 𝔭 hreg
  have hcR : (maximalIdeal B).comap (algebraMap R B) = 𝔭 :=
    IsLocalization.AtPrime.under_maximalIdeal B 𝔭
  have halg : (a3b3_grLoc (B := B) rs).comp (algebraMap R _) =
      (algebraMap B _).comp (algebraMap R B) :=
    RingHom.ext fun r => a3b3_grMap_algebraMap _ _ _ _ r
  let : Algebra (a3cc3_normalConeRing (Ideal.ofList rs))
      (a3cc3_normalConeRing (Ideal.ofList (rs.map (algebraMap R B)))) :=
    (a3b3_grLoc (B := B) rs).toAlgebra
  have hloc := a3b3_isLocalization_gr (S := B) 𝔭.primeCompl (Ideal.ofList rs)
    (Ideal.ofList (rs.map (algebraMap R B))) (Ideal.map_ofList _ _)
  unfold a3b3_fibrePrime
  rw [h𝔪]
  refine ⟨Ideal.comap_isPrime _ _, ?_, fun P hPp hPc => ?_⟩
  · rw [Ideal.comap_comap, halg, ← Ideal.comap_comap, hc, hcR]
  · have hd : Disjoint ((𝔭.primeCompl.map (algebraMap R (a3cc3_normalConeRing
        (Ideal.ofList rs))) : Submonoid _) : Set (a3cc3_normalConeRing (Ideal.ofList rs)))
        (P : Set (a3cc3_normalConeRing (Ideal.ofList rs))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ hsP
      exact hs (hPc ▸ hsP)
    have hP' := IsLocalization.isPrime_of_isPrime_disjoint _
      (a3cc3_normalConeRing (Ideal.ofList (rs.map (algebraMap R B)))) P hPp hd
    set P' := P.map (algebraMap (a3cc3_normalConeRing (Ideal.ofList rs))
      (a3cc3_normalConeRing (Ideal.ofList (rs.map (algebraMap R B)))))
    have hPP : P'.comap (algebraMap (a3cc3_normalConeRing (Ideal.ofList rs)) _) = P :=
      IsLocalization.under_map_of_isPrime_disjoint _
        (a3cc3_normalConeRing (Ideal.ofList (rs.map (algebraMap R B)))) hPp hd
    have hq : P'.comap (algebraMap B _) = maximalIdeal B := by
      refine a3b3_eq_of_comap_eq 𝔭.primeCompl ?_
      rw [hcR, Ideal.comap_comap, ← halg, ← Ideal.comap_comap]
      change Ideal.comap _ (P'.comap (algebraMap (a3cc3_normalConeRing (Ideal.ofList rs)) _)) = 𝔭
      rw [hPP, hPc]
    rw [← hPP]
    refine Ideal.comap_mono ?_
    rw [Ideal.map_le_iff_le_comap, hq]

variable {𝔭 rs K π} in
include hπ hker in
/-- The Euler characteristic of `Tor` over `B = R_𝔭` read on the chart `Γ ≅ R/K`: for every cutoff
`m ≥ |rs|`, `χ_m^B(B/K B, B/(rs) B)` is the length of `G_Q` for a prime `Q` of
`G ≅ gr_{(rs) Γ} Γ` over the fibre prime, and zero when there is none.
Source: Fulton, *Intersection Theory*, second edition, Example 4.3.4 and Appendix B.6.2;
theorems `a3b3_chi_eq_coneLength`, `a3b3_isLocalization_gr` and
`a3b3_length_localization_atPrime_comap`. -/
theorem a3b3_chi_eq_chartLength [IsNoetherianRing B]
    (hreg : RingTheory.Sequence.IsRegular B (rs.map (algebraMap R B)))
    (hV : ∀ 𝔮 : Ideal B, 𝔮.IsPrime → K.map (algebraMap R B) ≤ 𝔮 →
      Ideal.ofList (rs.map (algebraMap R B)) ≤ 𝔮 → 𝔮 = 𝔭.map (algebraMap R B))
    (m : ℕ) (hm : rs.length ≤ m) {G : Type u} [CommRing G]
    (ε : a3cc3_normalConeRing ((Ideal.ofList rs).map π) ≃+* G) :
    (∀ (Q : Ideal G) [Q.IsPrime],
        Q.comap ((ε : _ →+* G).comp (a3b3_grSub rs π)) = a3b3_fibrePrime (B := B) 𝔭 rs →
        a3s_chi m (ModuleCat.of B (B ⧸ K.map (algebraMap R B)))
            (ModuleCat.of B (B ⧸ Ideal.ofList (rs.map (algebraMap R B)))) =
          ((Module.length (Localization.AtPrime Q) (Localization.AtPrime Q)).toNat : ℤ)) ∧
    ((∀ Q : Ideal G, Q.IsPrime →
        Q.comap ((ε : _ →+* G).comp (a3b3_grSub rs π)) ≠ a3b3_fibrePrime (B := B) 𝔭 rs) →
        a3s_chi m (ModuleCat.of B (B ⧸ K.map (algebraMap R B)))
            (ModuleCat.of B (B ⧸ Ideal.ofList (rs.map (algebraMap R B)))) = 0) := by
  have := IsLocalization.AtPrime.isLocalRing B 𝔭
  have h𝔪 : 𝔭.map (algebraMap R B) = maximalIdeal B :=
    IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 B
  set xs := rs.map (algebraMap R B) with hxs
  set 𝔞 := K.map (algebraMap R B) with h𝔞
  have hle : Ideal.ofList xs ≤ 𝔭.map (algebraMap R B) := by
    rw [h𝔪]
    refine le_maximalIdeal fun h => hreg.2 ?_
    rw [h, smul_eq_mul, Ideal.mul_top]
  obtain ⟨hc, -⟩ := a3b3_comap_map_maximal (B := B) 𝔭 hreg
  have hcR : (maximalIdeal B).comap (algebraMap R B) = 𝔭 :=
    IsLocalization.AtPrime.under_maximalIdeal B 𝔭
  -- the chart ring `Γ ≅ R/K` and the localization `B/𝔞`
  let e : R ⧸ K ≃+* Γ :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hπ)
  have he : ∀ r : R, e (Ideal.Quotient.mk K r) = π r := fun r => rfl
  let : Algebra (R ⧸ K) (B ⧸ 𝔞) :=
    (Ideal.quotientMap _ (algebraMap R B) Ideal.le_comap_map).toAlgebra
  have hloc1 := a3b3_isLocalization_quotient (S := B) 𝔭.primeCompl K
  let : Algebra Γ (B ⧸ 𝔞) := ((algebraMap (R ⧸ K) (B ⧸ 𝔞)).comp e.symm.toRingHom).toAlgebra
  have hloc2 : IsLocalization ((𝔭.primeCompl.map (Ideal.Quotient.mk K)).map e.toMonoidHom)
      (B ⧸ 𝔞) := IsLocalization.isLocalization_of_base_ringEquiv _ _ e
  have hψ : ∀ r : R, algebraMap Γ (B ⧸ 𝔞) (π r) = Ideal.Quotient.mk 𝔞 (algebraMap R B r) := by
    intro r
    have : e.symm (π r) = Ideal.Quotient.mk K r := by
      rw [RingEquiv.symm_apply_eq, he]
    change algebraMap (R ⧸ K) (B ⧸ 𝔞) (e.symm (π r)) = _
    rw [this]
    rfl
  have hψπ : (algebraMap Γ (B ⧸ 𝔞)).comp π = (Ideal.Quotient.mk 𝔞).comp (algebraMap R B) :=
    RingHom.ext hψ
  -- the cone of `B/𝔞` is a localization of the cone of `Γ`
  set G₀ := a3cc3_normalConeRing ((Ideal.ofList rs).map π)
  set GB := a3cc3_normalConeRing ((Ideal.ofList xs).map (Ideal.Quotient.mk 𝔞))
  have hJ : ((Ideal.ofList rs).map π).map (algebraMap Γ (B ⧸ 𝔞)) =
      (Ideal.ofList xs).map (Ideal.Quotient.mk 𝔞) := by
    rw [Ideal.map_map, hψπ, ← Ideal.map_map, Ideal.map_ofList]
  let : Algebra G₀ GB := (a3b3_grMap (algebraMap Γ (B ⧸ 𝔞)) _ _ hJ.le).toAlgebra
  have hlocG := a3b3_isLocalization_gr ((𝔭.primeCompl.map (Ideal.Quotient.mk K)).map e.toMonoidHom) _ _ hJ
  set M₀ := ((𝔭.primeCompl.map (Ideal.Quotient.mk K)).map e.toMonoidHom).map (algebraMap Γ G₀)
  -- the same localization read through `ε`
  set N := M₀.map ε.toMonoidHom
  let εB : GB ≃+* Localization N :=
    IsLocalization.ringEquivOfRingEquiv (M := M₀) GB (Localization N) ε rfl
  have hεB : ∀ x : G₀, εB (algebraMap G₀ GB x) = algebraMap G (Localization N) (ε x) :=
    fun x => IsLocalization.ringEquivOfRingEquiv_eq (M := M₀) (S := GB) (Q := Localization N) _ x
  -- the cone of `B` is a localization of the cone of `R`
  let : Algebra (a3cc3_normalConeRing (Ideal.ofList rs)) (a3cc3_normalConeRing (Ideal.ofList xs)) :=
    (a3b3_grLoc (B := B) rs).toAlgebra
  have hlocR := a3b3_isLocalization_gr (S := B) 𝔭.primeCompl (Ideal.ofList rs)
    (Ideal.ofList xs) (Ideal.map_ofList _ _)
  have hcomm : (algebraMap G₀ GB).comp (a3b3_grSub rs π) =
      (a3b3_coneMap (Ideal.ofList xs) 𝔞).comp (a3b3_grLoc (B := B) rs) := by
    change (a3b3_grMap _ _ _ _).comp (a3b3_grMap _ _ _ _) =
      (a3b3_grMap _ _ _ _).comp (a3b3_grMap _ _ _ _)
    rw [a3b3_grMap_comp, a3b3_grMap_comp]
    exact a3b3_grMap_congr _ _ _ _ _ _ hψπ
  have hcomm' : ((εB : GB →+* Localization N).comp (a3b3_coneMap (Ideal.ofList xs) 𝔞)).comp
      (a3b3_grLoc (B := B) rs) =
      (algebraMap G (Localization N)).comp ((ε : G₀ →+* G).comp (a3b3_grSub rs π)) := by
    rw [RingHom.comp_assoc, ← hcomm]
    exact RingHom.ext fun x => hεB _
  obtain ⟨h1, h2⟩ := a3b3_chi_eq_coneLength xs hreg (𝔭.map (algebraMap R B)) hle 𝔞 hV m
    (by rw [hxs, List.length_map]; exact hm) εB
  refine ⟨fun Q _ hQ => ?_, fun hno => h2 fun Q' _ hQ' => ?_⟩
  · have hd : Disjoint (N : Set G) (Q : Set G) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩, rfl⟩ hsQ
      apply hs
      change ε (algebraMap Γ G₀ (e (Ideal.Quotient.mk K s))) ∈ Q at hsQ
      rw [he, ← a3b3_grMap_algebraMap π (Ideal.ofList rs) _ le_rfl] at hsQ
      change algebraMap R _ s ∈ Q.comap ((ε : G₀ →+* G).comp (a3b3_grSub rs π)) at hsQ
      rw [hQ, a3b3_fibrePrime, Ideal.mem_comap, a3b3_grMap_algebraMap, ← Ideal.mem_comap, h𝔪, hc,
        ← Ideal.mem_comap, hcR] at hsQ
      exact hsQ
    set Q' := Q.map (algebraMap G (Localization N))
    have hQ'p : Q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint N _ Q inferInstance hd
    have hQQ : Q'.comap (algebraMap G (Localization N)) = Q :=
      IsLocalization.under_map_of_isPrime_disjoint N _ inferInstance hd
    have hc' : Q'.comap ((εB : GB →+* Localization N).comp (a3b3_coneMap (Ideal.ofList xs) 𝔞)) =
        (𝔭.map (algebraMap R B)).map (algebraMap B (a3cc3_normalConeRing (Ideal.ofList xs))) := by
      refine a3b3_eq_of_comap_eq (𝔭.primeCompl.map (algebraMap R
        (a3cc3_normalConeRing (Ideal.ofList rs)))) ?_
      change Ideal.comap (a3b3_grLoc (B := B) rs) _ = a3b3_fibrePrime (B := B) 𝔭 rs
      rw [Ideal.comap_comap, hcomm', ← Ideal.comap_comap, hQQ, hQ]
    rw [h1 Q' hc', a3b3_length_localization_atPrime_comap N Q', a3b3_length_atPrime_congr hQQ]
  · refine hno _ (Ideal.comap_isPrime (algebraMap G (Localization N)) Q') ?_
    rw [Ideal.comap_comap, ← hcomm', ← Ideal.comap_comap, hQ']
    rfl

/-- The fibre prime for an ideal `𝔦` of `R` whose extension to `B` lies in `(rs) B`. -/
def a3b3_fibrePrime' (𝔦 : Ideal R)
    (h : 𝔦.map (algebraMap R B) ≤ Ideal.ofList (rs.map (algebraMap R B))) :
    Ideal (a3cc3_normalConeRing 𝔦) :=
  ((𝔭.map (algebraMap R B)).map (algebraMap B (a3cc3_normalConeRing
    (Ideal.ofList (rs.map (algebraMap R B)))))).comap (a3b3_grMap (algebraMap R B) 𝔦 _ h)

variable {𝔭 rs} in
/-- The fibre prime of an ideal `𝔦 = (rs)`: theorem `a3b3_fibrePrime_spec`. -/
theorem a3b3_fibrePrime'_spec (hreg : RingTheory.Sequence.IsRegular B (rs.map (algebraMap R B)))
    (𝔦 : Ideal R) (h𝔦 : 𝔦 = Ideal.ofList rs)
    (h : 𝔦.map (algebraMap R B) ≤ Ideal.ofList (rs.map (algebraMap R B))) :
    (a3b3_fibrePrime' (B := B) 𝔭 rs 𝔦 h).IsPrime ∧
    (a3b3_fibrePrime' (B := B) 𝔭 rs 𝔦 h).comap (algebraMap R _) = 𝔭 ∧
    ∀ P : Ideal (a3cc3_normalConeRing 𝔦), P.IsPrime →
      P.comap (algebraMap R _) = 𝔭 → a3b3_fibrePrime' (B := B) 𝔭 rs 𝔦 h ≤ P := by
  subst h𝔦
  exact a3b3_fibrePrime_spec hreg

variable {𝔭 rs K π} in
include hπ hker in
/-- Theorem `a3b3_chi_eq_chartLength` for an ideal `𝔦 = (rs)` of `R` and an ideal `J = 𝔦 Γ`. -/
theorem a3b3_chi_eq_chartLength' [IsNoetherianRing B]
    (hreg : RingTheory.Sequence.IsRegular B (rs.map (algebraMap R B)))
    (𝔦 : Ideal R) (h𝔦 : 𝔦 = Ideal.ofList rs)
    (h : 𝔦.map (algebraMap R B) ≤ Ideal.ofList (rs.map (algebraMap R B)))
    (J : Ideal Γ) (hJ : 𝔦.map π = J)
    (hV : ∀ 𝔮 : Ideal B, 𝔮.IsPrime → K.map (algebraMap R B) ≤ 𝔮 →
      Ideal.ofList (rs.map (algebraMap R B)) ≤ 𝔮 → 𝔮 = 𝔭.map (algebraMap R B))
    (m : ℕ) (hm : rs.length ≤ m) {G : Type u} [CommRing G]
    (ε : a3cc3_normalConeRing J ≃+* G) :
    (∀ (Q : Ideal G) [Q.IsPrime],
        Q.comap ((ε : _ →+* G).comp (a3b3_grMap π 𝔦 J hJ.le)) =
          a3b3_fibrePrime' (B := B) 𝔭 rs 𝔦 h →
        a3s_chi m (ModuleCat.of B (B ⧸ K.map (algebraMap R B)))
            (ModuleCat.of B (B ⧸ Ideal.ofList (rs.map (algebraMap R B)))) =
          ((Module.length (Localization.AtPrime Q) (Localization.AtPrime Q)).toNat : ℤ)) ∧
    ((∀ Q : Ideal G, Q.IsPrime →
        Q.comap ((ε : _ →+* G).comp (a3b3_grMap π 𝔦 J hJ.le)) ≠
          a3b3_fibrePrime' (B := B) 𝔭 rs 𝔦 h) →
        a3s_chi m (ModuleCat.of B (B ⧸ K.map (algebraMap R B)))
            (ModuleCat.of B (B ⧸ Ideal.ofList (rs.map (algebraMap R B)))) = 0) := by
  subst h𝔦 hJ
  exact a3b3_chi_eq_chartLength hπ hker hreg hV m hm ε

end chart

end HodgeLean.Adapters
