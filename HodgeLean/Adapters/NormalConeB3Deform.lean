module

public import HodgeLean.Adapters.NormalConeB3HerbrandFamily
public import HodgeLean.Adapters.IntersectionProductSerreVanishing

@[expose] public section

/-! # Diagonal cone coefficient: conservation of the Euler characteristic

Let `Q₀` be a prime of a Noetherian ring above which every prime is maximal, and `M`, `N` finite
modules whose supports meet inside `V(Q₀)`. For two elements `r₁, r₂ ∉ Q₀`, regular on `M`, with the
same Herbrand difference on `R/Q₀`, the truncated Euler characteristics of `Tor(M/r₁M, N)` and
`Tor(M/r₂M, N)` agree: both are `Σ (-1)^i e_r(Tor_i(M, N))`, and each `e_r(Tor_i(M, N))` is
`ℓ(Tor_i(M, N)_{Q₀}) · e_r(R/Q₀)`.
-/

open CategoryTheory Limits

noncomputable section
namespace HodgeLean.Adapters
universe u

section deform
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- Conservation of number for `Tor`: the Euler characteristics of the two fibres `M/r₁M` and
`M/r₂M` against `N` agree.
Source: Fulton, *Intersection Theory*, second edition, Example A.2.1, Lemma A.2.2 and
Proposition 7.1 (the proof by deformation); Serre, *Algèbre locale, multiplicités*,
Chapitre V, B.2. -/
theorem a3b3_euler_deform (Q₀ : PrimeSpectrum R)
    (hmax : ∀ 𝔮 : PrimeSpectrum R, Q₀ < 𝔮 → 𝔮.asIdeal.IsMaximal)
    (M N : ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R N]
    (hsupp : ∀ 𝔮 : PrimeSpectrum R, Module.annihilator R M ≤ 𝔮.asIdeal →
      Module.annihilator R N ≤ 𝔮.asIdeal → Q₀ ≤ 𝔮)
    (r₁ r₂ : R) (h₁ : r₁ ∉ Q₀.asIdeal) (h₂ : r₂ ∉ Q₀.asIdeal)
    (hreg₁ : IsSMulRegular M r₁) (hreg₂ : IsSMulRegular M r₂)
    (hherb : a3e_herbrand r₁ (R ⧸ Q₀.asIdeal) = a3e_herbrand r₂ (R ⧸ Q₀.asIdeal)) (m : ℕ)
    (htop₁ : IsZero (((Tor (ModuleCat.{u} R) (m + 1)).obj
      (ModuleCat.of R (QuotSMulTop r₁ M))).obj N))
    (htop₂ : IsZero (((Tor (ModuleCat.{u} R) (m + 1)).obj
      (ModuleCat.of R (QuotSMulTop r₂ M))).obj N)) :
    a3s_chi m (ModuleCat.of R (QuotSMulTop r₁ M)) N =
      a3s_chi m (ModuleCat.of R (QuotSMulTop r₂ M)) N := by
  have hT : ∀ i, ∀ 𝔭 ∈ Module.support R (((Tor (ModuleCat.{u} R) i).obj M).obj N), Q₀ ≤ 𝔭 :=
    fun i 𝔭 h𝔭 => by
      obtain ⟨h1, h2⟩ := a3s_annihilator_le_of_mem_support_tor M N i 𝔭 h𝔭
      exact hsupp 𝔭 h1 h2
  have key : ∀ r, r ∉ Q₀.asIdeal → IsSMulRegular M r →
      IsZero (((Tor (ModuleCat.{u} R) (m + 1)).obj (ModuleCat.of R (QuotSMulTop r M))).obj N) →
      a3s_chi m (ModuleCat.of R (QuotSMulTop r M)) N =
        ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
          (((a3e_locLen Q₀ (((Tor (ModuleCat.{u} R) i).obj M).obj N)).toNat : ℤ) *
            a3e_herbrand r (R ⧸ Q₀.asIdeal)) := by
    intro r hr hreg htop
    have := fun i => a3e_tor_finite i M N
    rw [a3s_chi, a3e_euler_tor M N r hreg m
      (fun i _ => (a3b3_finite_kerQuot Q₀ hmax r hr _ (hT i)).2)
      (fun i _ => (a3b3_finite_kerQuot Q₀ hmax r hr _ (hT i)).1) htop]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(a3b3_herbrand_eq_locLen Q₀ hmax r hr _ (hT i)).1]
  rw [key r₁ h₁ hreg₁ htop₁, key r₂ h₂ hreg₂ htop₂, hherb]

end deform
end HodgeLean.Adapters
