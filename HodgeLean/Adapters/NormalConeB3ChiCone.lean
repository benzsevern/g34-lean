module

public import HodgeLean.Adapters.NormalConeB3ConeChi
public import HodgeLean.Adapters.NormalConeB3LocLen

@[expose] public section

/-! # Diagonal cone coefficient: the Euler characteristic as a length on the normal cone

For a regular sequence `x₁, …, xₙ` generating `I` in a Noetherian ring `B`, a maximal ideal
`𝔪 ⊇ I` and an ideal `𝔞` with `V(𝔞 + I) = {𝔪}`, for every cutoff `m ≥ n`,
`χ_m^B(B/𝔞, B/I) = ℓ((gr_J (B/𝔞))_P)` with `J = I (B/𝔞)` and `P = 𝔪 · gr_I B`, the generic point
of the fibre of the normal bundle over `𝔪`: the deformation to the normal cone
(`a3b3_chi_deformation`) followed by the Euler characteristic over the cone
(`a3b3_chi_eq_locLen`).
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits

universe u

attribute [local instance 1100] a3b3_grRing

section cone
variable {B : Type u} [CommRing B] (I 𝔞 : Ideal B)

/-- The map of normal cones to the quotient by `𝔞` is surjective. -/
theorem a3b3_coneMap_surjective : Function.Surjective (a3b3_coneMap I 𝔞) := by
  intro y
  obtain ⟨x, rfl⟩ := a3b3_coneQuotient_surjective _ y
  obtain ⟨x, rfl⟩ := a3b3_reesQuotMap_surjective I 𝔞 x
  refine ⟨a3b2_coneQuotient I x, ?_⟩
  rw [← RingHom.comp_apply, a3b3_coneMap_coneQuotient, RingHom.comp_apply]

/-- The map of normal cones sends the scalar `b` to the scalar `b mod 𝔞`. -/
theorem a3b3_coneMap_algebraMap (b : B) :
    a3b3_coneMap I 𝔞 (algebraMap B _ b) = algebraMap (B ⧸ 𝔞) _ (Ideal.Quotient.mk 𝔞 b) := by
  rw [← a3b3_coneQuotient_algebraMap, ← RingHom.comp_apply, a3b3_coneMap_coneQuotient,
    RingHom.comp_apply, a3b2_deformationMap_algebraMap, a3b3_coneQuotient_algebraMap]

/-- The scalars of `I` vanish in the normal cone ring. -/
theorem a3b3_cone_algebraMap_eq_zero (b : B) (hb : b ∈ I) :
    algebraMap B (a3cc3_normalConeRing I) b = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hb)

end cone

variable {B : Type u} [CommRing B] [IsNoetherianRing B]

section ring
variable {S : Type u} [CommRing S] [IsNoetherianRing S] (L : List S)
  (hL : RingTheory.Sequence.IsWeaklyRegular S L) (P : Ideal S) [P.IsPrime]
  (hLP : RingTheory.Sequence.IsWeaklyRegular (S ⧸ P) L) (hmax : (P ⊔ Ideal.ofList L).IsMaximal)

include hL hLP hmax in
/-- For a quotient ring `G` of `S` supported on `V(P)` and every cutoff `m ≥ n`,
`χ_m(G, S ⧸ (L))` is the length of `G_Q` for a prime `Q` of `G` over `P`, and zero when there is
none; `G` is read through a ring isomorphism `ε`.
Source: theorems `a3b3_chi_eq_locLen`, `a3b3_locLen_restrict_equiv` and
`a3b3_locLen_restrict_equiv_eq_zero`. -/
theorem a3b3_chi_quotRing {G G' : Type u} [CommRing G] [CommRing G'] (φ : S →+* G)
    (hφ : Function.Surjective φ) (hG : ∀ 𝔮 : Ideal S, 𝔮.IsPrime → RingHom.ker φ ≤ 𝔮 → P ≤ 𝔮)
    (ε : G ≃+* G') (m : ℕ) (hm : L.length ≤ m) :
    (∀ (Q : Ideal G') [Q.IsPrime], Q.comap ((ε : G →+* G').comp φ) = P →
        a3s_chi m ((ModuleCat.restrictScalars φ).obj (ModuleCat.of G G))
          (ModuleCat.of S (S ⧸ Ideal.ofList L)) =
          ((Module.length (Localization.AtPrime Q) (Localization.AtPrime Q)).toNat : ℤ)) ∧
    ((∀ Q : Ideal G', Q.IsPrime → Q.comap ((ε : G →+* G').comp φ) ≠ P) →
        a3s_chi m ((ModuleCat.restrictScalars φ).obj (ModuleCat.of G G))
          (ModuleCat.of S (S ⧸ Ideal.ofList L)) = 0) := by
  have := a3b3_finite_restrictScalars φ hφ
  have hsupp : ∀ 𝔮 ∈ Module.support S ((ModuleCat.restrictScalars φ).obj (ModuleCat.of G G)),
      P ≤ 𝔮.asIdeal := by
    intro 𝔮 h𝔮
    rw [Module.mem_support_iff_of_finite] at h𝔮
    refine hG _ inferInstance fun s hs => h𝔮 (Module.mem_annihilator.2 fun x => ?_)
    change φ s * (show G from x) = 0
    rw [RingHom.mem_ker.1 hs, zero_mul]
  have key := a3b3_chi_eq_locLen L hL P hLP hmax _ hsupp m hm
  refine ⟨fun Q _ hQ => ?_, fun h => ?_⟩
  · rw [key]
    obtain rfl := hQ
    rw [a3b3_locLen_restrict_equiv φ hφ ε Q]
  · rw [key]
    rw [a3b3_locLen_restrict_equiv_eq_zero φ hφ ε ⟨P, inferInstance⟩ h]
    rfl

end ring

/-- The Euler characteristic of `Tor` against a quotient by a regular sequence is the length of the
normal cone of `B/𝔞` at the generic point of the fibre over `𝔪`: for every cutoff `m ≥ n`,
`χ_m^B(B/𝔞, B/I) = ℓ((gr_J (B/𝔞))_Q)` for a prime `Q` of `gr_J (B/𝔞)` over `P = 𝔪 · gr_I B`, and
`χ_m^B(B/𝔞, B/I) = 0` when there is none.
Source: Fulton, *Intersection Theory*, second edition, Example 4.3.4, Proposition 7.1 and
Example 7.1.2; Serre, *Algèbre locale, multiplicités*, Chapitre IV, A, Théorème 1, and Chapitre V,
B.2–B.3; theorems `a3b3_chi_deformation` and `a3b3_chi_eq_locLen`. -/
theorem a3b3_chi_eq_coneLength (xs : List B) (hreg : RingTheory.Sequence.IsRegular B xs)
    (𝔪 : Ideal B) [𝔪.IsMaximal] (h𝔪 : Ideal.ofList xs ≤ 𝔪) (𝔞 : Ideal B)
    (hV : ∀ 𝔭 : Ideal B, 𝔭.IsPrime → 𝔞 ≤ 𝔭 → Ideal.ofList xs ≤ 𝔭 → 𝔭 = 𝔪)
    (m : ℕ) (hm : xs.length ≤ m) {G : Type u} [CommRing G]
    (ε : a3cc3_normalConeRing ((Ideal.ofList xs).map (Ideal.Quotient.mk 𝔞)) ≃+* G) :
    (∀ (Q : Ideal G) [Q.IsPrime],
        Q.comap ((ε : _ →+* G).comp (a3b3_coneMap (Ideal.ofList xs) 𝔞)) =
          𝔪.map (algebraMap B (a3cc3_normalConeRing (Ideal.ofList xs))) →
        a3s_chi m (ModuleCat.of B (B ⧸ 𝔞)) (ModuleCat.of B (B ⧸ Ideal.ofList xs)) =
          ((Module.length (Localization.AtPrime Q) (Localization.AtPrime Q)).toNat : ℤ)) ∧
    ((∀ Q : Ideal G, Q.IsPrime →
        Q.comap ((ε : _ →+* G).comp (a3b3_coneMap (Ideal.ofList xs) 𝔞)) ≠
          𝔪.map (algebraMap B (a3cc3_normalConeRing (Ideal.ofList xs)))) →
        a3s_chi m (ModuleCat.of B (B ⧸ 𝔞)) (ModuleCat.of B (B ⧸ Ideal.ofList xs)) = 0) := by
  have := a3b3_gr_isNoetherianRing hreg
  have := a3b3_grFibre_isPrime hreg 𝔪 h𝔪
  rw [a3b3_chi_deformation xs hreg 𝔪 h𝔪 𝔞 hV m hm]
  let eN : ModuleCat.of _ (a3cc3_normalConeRing (Ideal.ofList xs) ⧸
        Ideal.ofList (a3b3_grXs xs)) ≅
      (ModuleCat.restrictScalars (a3b3_coneAug (Ideal.ofList xs))).obj
        (ModuleCat.of (B ⧸ Ideal.ofList xs) (B ⧸ Ideal.ofList xs)) :=
    (Submodule.quotEquivOfEq _ _ (a3b3_ker_coneAug hreg).symm).toModuleIso ≪≫
      a3b3_quotKerIso _ (a3b3_coneAug_surjective _)
  rw [a3b3_chi_eq_of_length m _ _ _ (ModuleCat.of _ (a3cc3_normalConeRing (Ideal.ofList xs) ⧸
      Ideal.ofList (a3b3_grXs xs))) (fun i => a3b3_length_tor_congr_right _ eN.symm i)]
  refine a3b3_chi_quotRing (a3b3_grXs xs) (a3b3_grXs_isWeaklyRegular hreg) _
    (a3b3_grXs_isWeaklyRegular_fibre hreg 𝔪 h𝔪) (a3b3_grFibre_sup_isMaximal hreg 𝔪 h𝔪)
    (a3b3_coneMap (Ideal.ofList xs) 𝔞) (a3b3_coneMap_surjective (Ideal.ofList xs) 𝔞)
    (fun 𝔮 _ h𝔮 => ?_) ε m (by rw [a3b3_grXs, List.length_ofFn]; exact hm)
  have hc : 𝔮.comap (algebraMap B _) = 𝔪 := by
    refine hV _ inferInstance (fun b hb => h𝔮 ?_) (fun b hb => ?_)
    · rw [RingHom.mem_ker, a3b3_coneMap_algebraMap, Ideal.Quotient.eq_zero_iff_mem.2 hb, map_zero]
    · rw [Ideal.mem_comap, a3b3_cone_algebraMap_eq_zero _ b hb]
      exact Ideal.zero_mem _
  rw [Ideal.map_le_iff_le_comap, hc]

end HodgeLean.Adapters
