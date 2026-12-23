module

public import HodgeLean.Adapters.NormalConeB3EulerChi
public import HodgeLean.Adapters.NormalConeB3TorAlg
public import HodgeLean.Adapters.IntersectionProductCMRegular

@[expose] public section

/-! # Diagonal cone coefficient: the Euler characteristic over the normal cone

Let `S` be a Noetherian ring, `L = [y₁, …, yₙ]` weakly regular on `S`, and `P` a prime with `L`
weakly regular on `S ⧸ P` and `M₀ = P + (L)` maximal (for `S = gr_I B` this is the polynomial
ring over `B/I`, `L` the variables and `P = 𝔪 · S`). For a finite module `G` supported on `V(P)`
and every cutoff `m ≥ n`, `χ_m(G, S ⧸ (L)) = ℓ(G_P)`: along a prime filtration of `G`, the factor
`S ⧸ P` contributes `ℓ(S ⧸ (P + L)) = 1` (the Koszul complex of `L` stays exact on `S ⧸ P`), and a
factor `S ⧸ 𝔮` with `𝔮 ⊋ P` contributes `0` by Serre's vanishing theorem in the local ring at
`M₀`, where `dim (S ⧸ 𝔮)_{M₀} < dim (S ⧸ P)_{M₀} ≤ n`.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits IsLocalRing TensorProduct

universe u

section length
variable {S : Type u} [CommRing S] [IsNoetherianRing S]

/-- A finite module supported at a maximal ideal has the length of its localization there.
Source: Mathlib, `IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime`; theorems
`a3e_locLen_ses` and `a3e_locLen_quotient_self`. -/
theorem a3b3_length_eq_locLen (M₀ : PrimeSpectrum S) (hM₀ : M₀.asIdeal.IsMaximal)
    (X : Type u) [AddCommGroup X] [Module S X] [Module.Finite S X]
    (h : ∀ 𝔮 ∈ Module.support S X, 𝔮 = M₀) : Module.length S X = a3e_locLen M₀ X := by
  revert h
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime S ‹Module.Finite S X›
    (motive := fun X _ _ _ => (∀ 𝔮 ∈ Module.support S X, 𝔮 = M₀) →
      Module.length S X = a3e_locLen M₀ X) ?_ ?_ ?_
  · intro X _ _ _ _ _
    rw [Module.length_eq_zero]
    exact Module.length_eq_zero.symm
  · intro X _ _ _ 𝔮 e h
    have h𝔮 : 𝔮 ∈ Module.support S X := by
      rw [e.support_eq, Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
    obtain rfl := h 𝔮 h𝔮
    rw [e.length_eq, a3e_locLen_congr _ e, a3e_locLen_quotient_self,
      Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr
        (Ideal.isMaximal_def.mp hM₀))]
  · intro X₁ _ _ _ X₂ _ _ _ X₃ _ _ _ f g hf hg hfg h₁ h₃ h
    rw [Module.length_eq_add_of_exact f g hf hg hfg, a3e_locLen_ses M₀ f g hf hg hfg,
      h₁ fun 𝔮 h𝔮 => h 𝔮 (Module.support_subset_of_injective f hf h𝔮),
      h₃ fun 𝔮 h𝔮 => h 𝔮 (Module.support_subset_of_surjective g hg h𝔮)]

end length

section cone
variable {S : Type u} [CommRing S] [IsNoetherianRing S] (L : List S)
  (hL : RingTheory.Sequence.IsWeaklyRegular S L) (P : Ideal S) [P.IsPrime]
  (hLP : RingTheory.Sequence.IsWeaklyRegular (S ⧸ P) L) (hmax : (P ⊔ Ideal.ofList L).IsMaximal)

omit [IsNoetherianRing S] [P.IsPrime] in
include hmax in
/-- A prime containing `P` and `L` is `P + (L)`. -/
theorem a3b3_eq_sup_of_le (𝔭 : Ideal S) [𝔭.IsPrime] (h1 : P ≤ 𝔭) (h2 : Ideal.ofList L ≤ 𝔭) :
    𝔭 = P ⊔ Ideal.ofList L :=
  (hmax.eq_of_le (Ideal.IsPrime.ne_top ‹_›) (sup_le h1 h2)).symm

omit [IsNoetherianRing S] [P.IsPrime] in
include hmax in
/-- The `Tor` of a module supported on `V(P)` against `S ⧸ (L)` is supported at `P + (L)`. -/
theorem a3b3_tor_support_eq (M : ModuleCat.{u} S) (hM : ∀ 𝔮 : PrimeSpectrum S,
      Module.annihilator S M ≤ 𝔮.asIdeal → P ≤ 𝔮.asIdeal) (i : ℕ) :
    ∀ 𝔮 ∈ Module.support S (((Tor (ModuleCat.{u} S) i).obj M).obj
      (ModuleCat.of S (S ⧸ Ideal.ofList L))),
      𝔮 = ⟨P ⊔ Ideal.ofList L, hmax.isPrime⟩ := by
  intro 𝔮 h𝔮
  obtain ⟨h1, h2⟩ := a3s_annihilator_le_of_mem_support_tor M _ i 𝔮 h𝔮
  rw [Ideal.annihilator_quotient] at h2
  exact PrimeSpectrum.ext (a3b3_eq_sup_of_le L P hmax 𝔮.asIdeal (hM 𝔮 h1) h2)

omit [P.IsPrime] in
include hmax in
/-- These `Tor` modules have finite length. -/
theorem a3b3_tor_length_ne_top (M : ModuleCat.{u} S) [Module.Finite S M]
    (hM : ∀ 𝔮 : PrimeSpectrum S, Module.annihilator S M ≤ 𝔮.asIdeal → P ≤ 𝔮.asIdeal) (i : ℕ) :
    Module.length S (((Tor (ModuleCat.{u} S) i).obj M).obj
      (ModuleCat.of S (S ⧸ Ideal.ofList L))) ≠ ⊤ := by
  have := a3e_tor_finite i M (ModuleCat.of S (S ⧸ Ideal.ofList L))
  refine a3b3_length_ne_top_of_support_maximal _ fun 𝔮 h𝔮 => ?_
  rw [a3b3_tor_support_eq L P hmax M hM i 𝔮 h𝔮]
  exact hmax

omit [IsNoetherianRing S] in
include hL in
/-- `Tor_i(M, S ⧸ (L))` vanishes above the length of `L`. -/
theorem a3b3_tor_quot_isZero (M : ModuleCat.{u} S) (i : ℕ) (hi : L.length < i) :
    IsZero (((Tor (ModuleCat.{u} S) i).obj M).obj (ModuleCat.of S (S ⧸ Ideal.ofList L))) := by
  have h := a3s_isZero_tor_iterQuot L hL M i hi
  exact h.of_iso (((Tor (ModuleCat.{u} S) i).obj M).mapIso
    (a3b3_iterQuotRingEquiv L).toModuleIso).symm

omit [IsNoetherianRing S] [P.IsPrime] in
include hL hLP hmax in
/-- The factor `S ⧸ P` contributes `1`. -/
theorem a3b3_chi_quot_self (m : ℕ) :
    a3s_chi m (ModuleCat.of S (S ⧸ P)) (ModuleCat.of S (S ⧸ Ideal.ofList L)) = 1 := by
  have hpos : ∀ i, Module.length S (((Tor (ModuleCat.{u} S) (i + 1)).obj
      (ModuleCat.of S (S ⧸ P))).obj (ModuleCat.of S (S ⧸ Ideal.ofList L))) = 0 := by
    intro i
    have h := a3b3_isZero_tor_iterQuot_regular (ModuleCat.of S (S ⧸ P)) L hL hLP i
    have h' := (a3e_isZero_tor_symm _ _ _ h).of_iso (((Tor (ModuleCat.{u} S) (i + 1)).obj
      (ModuleCat.of S (S ⧸ P))).mapIso (a3b3_iterQuotRingEquiv L).toModuleIso).symm
    exact Module.length_eq_zero_iff.2 (ModuleCat.isZero_iff_subsingleton.1 h')
  have h0 : Module.length S (((Tor (ModuleCat.{u} S) 0).obj
      (ModuleCat.of S (S ⧸ P))).obj (ModuleCat.of S (S ⧸ Ideal.ofList L))) = 1 := by
    rw [(a3l_tor0Iso _ _).toLinearEquiv.length_eq]
    change Module.length S ((S ⧸ P) ⊗[S] (S ⧸ Ideal.ofList L)) = 1
    rw [(a3b3_quotTensorQuot P (Ideal.ofList L)).length_eq,
      Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr
        (Ideal.isMaximal_def.mp hmax))]
  unfold a3s_chi
  rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun i _ => by rw [hpos i]; simp), h0]
  simp

include hL hmax in
/-- The factor `S ⧸ 𝔮` with `𝔮 ⊋ P` contributes `0`. -/
theorem a3b3_chi_quot_gt (𝔮 : Ideal S) [𝔮.IsPrime] (hlt : P < 𝔮) (m : ℕ) (hm : L.length ≤ m) :
    a3s_chi m (ModuleCat.of S (S ⧸ 𝔮)) (ModuleCat.of S (S ⧸ Ideal.ofList L)) = 0 := by
  set M₀ := P ⊔ Ideal.ofList L with hM₀
  have hsupp : ∀ (i : ℕ), ∀ 𝔭 ∈ Module.support S (((Tor (ModuleCat.{u} S) i).obj
      (ModuleCat.of S (S ⧸ 𝔮))).obj (ModuleCat.of S (S ⧸ Ideal.ofList L))),
      𝔭 = ⟨M₀, hmax.isPrime⟩ := fun i =>
    a3b3_tor_support_eq L P hmax _ (fun 𝔭 h => by
      rw [Ideal.annihilator_quotient] at h
      exact hlt.le.trans h) i
  by_cases h𝔮 : 𝔮 ≤ M₀
  swap
  · unfold a3s_chi
    refine Finset.sum_eq_zero fun i _ => ?_
    have : Subsingleton (((Tor (ModuleCat.{u} S) i).obj
        (ModuleCat.of S (S ⧸ 𝔮))).obj (ModuleCat.of S (S ⧸ Ideal.ofList L))) := by
      rw [← Module.support_eq_empty_iff (R := S), Set.eq_empty_iff_forall_notMem]
      intro 𝔭 h𝔭
      obtain ⟨h1, -⟩ := a3s_annihilator_le_of_mem_support_tor _ _ i 𝔭 h𝔭
      rw [Ideal.annihilator_quotient] at h1
      rw [hsupp i 𝔭 h𝔭] at h1
      exact h𝔮 h1
    rw [Module.length_eq_zero_iff.2 this]
    simp
  -- localize at `M₀`
  have : M₀.IsPrime := hmax.isPrime
  let A := Localization.AtPrime M₀
  have hlocal : ∀ i, Module.length S (((Tor (ModuleCat.{u} S) i).obj
      (ModuleCat.of S (S ⧸ 𝔮))).obj (ModuleCat.of S (S ⧸ Ideal.ofList L))) =
      Module.length A (((Tor (ModuleCat.{u} A) i).obj
        (ModuleCat.of A (A ⧸ 𝔮.map (algebraMap S A)))).obj
        (ModuleCat.of A (A ⧸ (Ideal.ofList L).map (algebraMap S A)))) := by
    intro i
    have := a3e_tor_finite i (ModuleCat.of S (S ⧸ 𝔮)) (ModuleCat.of S (S ⧸ Ideal.ofList L))
    rw [a3b3_length_eq_locLen ⟨M₀, hmax.isPrime⟩ hmax (((Tor (ModuleCat.{u} S) i).obj
      (ModuleCat.of S (S ⧸ 𝔮))).obj (ModuleCat.of S (S ⧸ Ideal.ofList L))) (hsupp i),
      a3b3_length_tor_localization M₀ A 𝔮 (Ideal.ofList L) i]
  rw [a3b3_chi_eq_of_length m _ _ _ _ hlocal]
  let eN : ModuleCat.of A (A ⧸ (Ideal.ofList L).map (algebraMap S A)) ≅
      a3c_iterQuot (L.map (algebraMap S A)) (ModuleCat.of A A) :=
    ((Submodule.quotEquivOfEq _ _ (Ideal.map_ofList _ L)).trans
      (a3b3_iterQuotRingEquiv (L.map (algebraMap S A))).symm).toModuleIso
  rw [a3b3_chi_eq_of_length m _ _ (ModuleCat.of A (A ⧸ 𝔮.map (algebraMap S A)))
    (a3c_iterQuot (L.map (algebraMap S A)) (ModuleCat.of A A))
    (fun i => a3b3_length_tor_congr_right _ eN i)]
  -- the local ring `A`
  have hmaxA : M₀.map (algebraMap S A) = maximalIdeal A :=
    IsLocalization.AtPrime.map_eq_maximalIdeal M₀ A
  have hdisj : ∀ {J : Ideal S}, J ≤ M₀ → Disjoint (M₀.primeCompl : Set S) J := fun hJ =>
    Set.disjoint_left.2 fun x hx hxJ => hx (hJ hxJ)
  have hPA : (P.map (algebraMap S A)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M₀.primeCompl A P inferInstance (hdisj le_sup_left)
  have hPAc : (P.map (algebraMap S A)).comap (algebraMap S A) = P :=
    IsLocalization.under_map_of_isPrime_disjoint M₀.primeCompl A inferInstance (hdisj le_sup_left)
  have hcomap : ∀ 𝔮' : PrimeSpectrum A, 𝔮' ∈ Module.support A (A ⧸ 𝔮.map (algebraMap S A)) →
      𝔮 ≤ 𝔮'.asIdeal.comap (algebraMap S A) := by
    intro 𝔮' h
    rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient] at h
    exact Ideal.map_le_iff_le_comap.1 h
  refine a3s_vanishing L.length (L.map (algebraMap S A)) (List.length_map _)
    (hL.of_isLocalization A M₀.primeCompl) (fun x hx => ?_) (A ⧸ 𝔮.map (algebraMap S A))
    (fun 𝔮' h h' => ?_) (fun 𝔮' h => ?_) m hm
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A M₀ y).2
      (le_sup_right (a := P) (Ideal.subset_span hy))
  · have h1 := hcomap 𝔮' h
    have h2 : Ideal.ofList L ≤ 𝔮'.asIdeal.comap (algebraMap S A) := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_ofList]
      exact h'
    have h3 := a3b3_eq_sup_of_le L P hmax _ (hlt.le.trans h1) h2
    refine PrimeSpectrum.ext (le_antisymm (le_maximalIdeal 𝔮'.isPrime.ne_top) ?_)
    change maximalIdeal A ≤ 𝔮'.asIdeal
    rw [← hmaxA, Ideal.map_le_iff_le_comap, h3]
  · have h1 := hcomap 𝔮' h
    have hlt' : P.map (algebraMap S A) < 𝔮'.asIdeal := by
      refine lt_of_le_of_ne ((Ideal.map_mono hlt.le).trans ?_) fun he => ?_
      · rw [Ideal.map_le_iff_le_comap]
        exact h1
      · rw [← he, hPAc] at h1
        exact (lt_irrefl _ (hlt.trans_le h1))
    have hd1 := a3s_ringKrullDim_quotient_add_one_le hlt'
    -- the dimension of `A ⧸ P A`
    have : Nontrivial (A ⧸ P.map (algebraMap S A)) :=
      Ideal.Quotient.nontrivial_iff.2 hPA.ne_top
    have : IsLocalRing (A ⧸ P.map (algebraMap S A)) :=
      IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
    have hmq : Ideal.ofList ((L.map (algebraMap S A)).map (Ideal.Quotient.mk (P.map
        (algebraMap S A)))) = maximalIdeal (A ⧸ P.map (algebraMap S A)) := by
      have hM₀' : M₀.map (algebraMap S A) =
          P.map (algebraMap S A) ⊔ (Ideal.ofList L).map (algebraMap S A) := Ideal.map_sup _ _ _
      rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← hmaxA,
        hM₀', Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_ofList,
        Ideal.map_ofList]
    have hd2 := a3c_ringKrullDim_le_length _ hmq
    rw [List.length_map, List.length_map] at hd2
    have hd := hd1.trans hd2
    refine a3s_lt_of_add_one_lt (hd.trans_lt ?_)
    exact_mod_cast (WithBot.coe_lt_coe.2 (ENat.natCast_lt_natCast.2 (Nat.lt_succ_self L.length)))

include hL hLP hmax in
/-- For a finite module `G` supported on `V(P)` and every cutoff `m ≥ n`,
`χ_m(G, S ⧸ (L)) = ℓ(G_P)`.
Source: Serre, *Algèbre locale, multiplicités*, Chapitre IV, A, Théorème 1 and Appendice II
(`χ(x, G) = e(x, G)`, the multiplicity of the generic point of `V(P)`), and Chapitre V, B.3;
Fulton, *Intersection Theory*, second edition, Example 7.1.2; theorems `a3b3_chi_quot_self`,
`a3b3_chi_quot_gt` and `a3s_chi_ses`. -/
theorem a3b3_chi_eq_locLen (G : Type u) [AddCommGroup G] [Module S G] [Module.Finite S G]
    (hG : ∀ 𝔮 ∈ Module.support S G, P ≤ 𝔮.asIdeal) (m : ℕ) (hm : L.length ≤ m) :
    a3s_chi m (ModuleCat.of S G) (ModuleCat.of S (S ⧸ Ideal.ofList L)) =
      ((a3e_locLen ⟨P, inferInstance⟩ G).toNat : ℤ) := by
  suffices h : (∀ 𝔮 ∈ Module.support S G, P ≤ 𝔮.asIdeal) →
      a3s_chi m (ModuleCat.of S G) (ModuleCat.of S (S ⧸ Ideal.ofList L)) =
        ((a3e_locLen ⟨P, inferInstance⟩ G).toNat : ℤ) ∧ a3e_locLen ⟨P, inferInstance⟩ G ≠ ⊤ from
    (h hG).1
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime S ‹Module.Finite S G›
    (motive := fun N _ _ _ => (∀ 𝔮 ∈ Module.support S N, P ≤ 𝔮.asIdeal) →
      a3s_chi m (ModuleCat.of S N) (ModuleCat.of S (S ⧸ Ideal.ofList L)) =
        ((a3e_locLen ⟨P, inferInstance⟩ N).toNat : ℤ) ∧ a3e_locLen ⟨P, inferInstance⟩ N ≠ ⊤)
    ?_ ?_ ?_
  · intro N _ _ _ _ _
    have h0 : a3e_locLen ⟨P, inferInstance⟩ N = 0 := Module.length_eq_zero
    refine ⟨?_, by rw [h0]; exact ENat.zero_ne_top⟩
    rw [h0]
    unfold a3s_chi
    refine Finset.sum_eq_zero fun i _ => ?_
    have : Subsingleton (ModuleCat.of S N) := inferInstanceAs (Subsingleton N)
    rw [Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp
      (a3c_isZero_tor_of_subsingleton _ _ i))]
    simp
  · intro N _ _ _ p e hs
    have hp : p ∈ Module.support S N := by
      rw [e.support_eq, Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
    rw [a3s_chi_congr e.toModuleIso, a3e_locLen_congr _ e]
    rcases eq_or_lt_of_le (hs p hp) with h | h
    · obtain rfl : p = ⟨P, inferInstance⟩ := PrimeSpectrum.ext h.symm
      rw [a3e_locLen_quotient_self]
      exact ⟨by rw [a3b3_chi_quot_self L hL P hLP hmax m]; rfl, ENat.one_ne_top⟩
    · obtain ⟨s, hs𝔮, hsP⟩ := Set.not_subset.mp (fun hle : p.asIdeal ≤ P =>
        lt_irrefl _ (h.trans_le hle))
      have h0 : a3e_locLen ⟨P, inferInstance⟩ (S ⧸ p.asIdeal) = 0 := by
        refine a3e_locLen_eq_zero _ _ s hsP fun n => ?_
        obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective n
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ hs𝔮
      rw [h0]
      exact ⟨a3b3_chi_quot_gt L hL P hmax p.asIdeal h m hm, ENat.zero_ne_top⟩
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h₁ h₃ hs
    have s₁ := Module.support_subset_of_injective f hf
    have s₃ := Module.support_subset_of_surjective g hg
    obtain ⟨e₁, f₁⟩ := h₁ fun 𝔮 h => hs 𝔮 (s₁ h)
    obtain ⟨e₃, f₃⟩ := h₃ fun 𝔮 h => hs 𝔮 (s₃ h)
    let T : ShortComplex (ModuleCat.{u} S) :=
      ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
        (by ext x; exact hfg.apply_apply_eq_zero x)
    have hT : T.ShortExact :=
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).2 hfg
        mono_f := (ModuleCat.mono_iff_injective _).2 hf
        epi_g := (ModuleCat.epi_iff_surjective _).2 hg }
    have fin : ∀ (X : Type u) [AddCommGroup X] [Module S X] [Module.Finite S X],
        Module.support S X ⊆ Module.support S N₂ → ∀ i,
        Module.length S (((Tor (ModuleCat.{u} S) i).obj (ModuleCat.of S X)).obj
          (ModuleCat.of S (S ⧸ Ideal.ofList L))) ≠ ⊤ := by
      intro X _ _ _ hX i
      have : Module.Finite S (ModuleCat.of S X) := ‹Module.Finite S X›
      refine a3b3_tor_length_ne_top L P hmax _ (fun 𝔮 h => hs 𝔮 (hX ?_)) i
      exact (Module.mem_support_iff_of_finite (M := X)).2 h
    have e := a3s_chi_ses T hT (ModuleCat.of S (S ⧸ Ideal.ofList L)) m
      (fun i _ => fin N₁ s₁ i) (fun i _ => fin N₂ subset_rfl i) (fun i _ => fin N₃ s₃ i)
      (a3b3_tor_quot_isZero L hL _ (m + 1) (by omega))
    change a3s_chi m (ModuleCat.of S N₂) _ =
      a3s_chi m (ModuleCat.of S N₁) _ + a3s_chi m (ModuleCat.of S N₃) _ at e
    rw [e, e₁, e₃, a3e_locLen_ses _ f g hf hg hfg, ENat.toNat_add f₁ f₃]
    exact ⟨by push_cast; ring, WithTop.add_ne_top.2 ⟨f₁, f₃⟩⟩

end cone

end HodgeLean.Adapters
