module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.MonogenicFlatPowers
public import Mathlib.RingTheory.Support

@[expose] public section

/-! # Neighbourhoods on which prescribed powers form a basis
-/

noncomputable section
namespace HodgeLean.Foundations.Curves.Picard.Families
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000

theorem powers_basis_away_of_stalk_surjective {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Flat R A]
    (a : A) (n : ℕ) (p : Ideal R) [p.IsPrime]
    (hn : ∀ (m : Ideal R) [m.IsMaximal], Module.rankAtStalk A ⟨m, inferInstance⟩ = n)
    (hp : Function.Surjective (LocalizedModule.map p.primeCompl
      (Finsupp.linearCombination R (fun i : Fin n => a ^ (i : ℕ))))) :
    ∃ r ∉ p, Function.Bijective (LocalizedModule.map (Submonoid.powers r)
      (Finsupp.linearCombination R (fun i : Fin n => a ^ (i : ℕ)))) := by
  haveI : Nontrivial R := (algebraMap R p.ResidueField).domain_nontrivial
  let φ := Finsupp.linearCombination R (fun i : Fin n => a ^ (i : ℕ))
  obtain ⟨r, hr, hs⟩ :=
    Module.exists_localizedMap_away_surjective_of_localizedMap_atPrime_surjective p φ hp
  haveI : Module.Free (Localization.Away r)
      (LocalizedModule.Away r (Fin n →₀ R)) :=
    Module.free_of_isLocalizedModule (Submonoid.powers r)
      (LocalizedModule.mkLinearMap (Submonoid.powers r) (Fin n →₀ R))
  refine ⟨r, hr, Module.bijective_of_surjective_of_rankAtStalk_eq hs ?_⟩
  intro m hm
  obtain ⟨𝔪, h𝔪, hle⟩ : ∃ 𝔪 : Ideal R, 𝔪.IsMaximal ∧ PrimeSpectrum.comap
      (algebraMap R (Localization.Away r)) ⟨m, inferInstance⟩ ≤ 𝔪 :=
    (m.comap (algebraMap R (Localization.Away r))).exists_le_maximal Ideal.IsPrime.ne_top'
  letI := h𝔪
  simp [Module.rankAtStalk_isBaseChange (LocalizedModule.isBaseChange (Submonoid.powers r) _),
    Module.rankAtStalk_eq_of_le_of_finite_of_flat' A hle, hn 𝔪,
    Module.rankAtStalk_eq_finrank_of_free, Module.finrank_finsupp_self]

end HodgeLean.Foundations.Curves.Picard.Families
