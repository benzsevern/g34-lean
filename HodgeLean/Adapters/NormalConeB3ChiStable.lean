module

public import HodgeLean.Adapters.NormalConeB3TorLength
public import HodgeLean.Adapters.IntersectionProductCMStalk
public import HodgeLean.Adapters.IntersectionProductTorDim
public import HodgeLean.Adapters.IntersectionProductSerreVanishing

@[expose] public section

/-! # Diagonal cone coefficient: the diagonal Euler characteristic stabilises at `dim 𝒪_{Y,z}`

The local rings of a smooth scheme over a field are regular, so `Tor_i^{𝒪_{Y,z}}` vanishes above
`dim 𝒪_{Y,z} = coheight z`. Through the diagonal `Tor` lengths, the truncated Euler
characteristic of `Tor` over the local ring of `Y ×ₖ Y` at `δ(z)` is the same for every cutoff
`m ≥ dim 𝒪_{Y,z}`.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))

/-- Every local ring of a smooth scheme over a field is regular: on an affine chart the coordinate
ring is étale over a polynomial ring.
Source: EGA IV, 17.5.1 and 6.5; Hartshorne, *Algebraic Geometry*, Theorem II.8.8; theorems
`a3b3_exists_etale_chart` and `a3c_isRegularLocalRing_atPrime_of_etale`. -/
theorem a3b3_isRegularLocalRing_stalk [Smooth p] (y : Y) :
    IsRegularLocalRing (Y.presheaf.stalk y) := by
  obtain ⟨V, hV, hyV, n, g, -, hg⟩ := a3b3_exists_etale_chart p y
  let : Algebra (MvPolynomial (Fin n) k) Γ(Y, V) := g.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) k) Γ(Y, V) := RingHom.etale_algebraMap.mp hg
  let P : Ideal Γ(Y, V) := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  have hregular : IsRegularLocalRing (Localization.AtPrime P) :=
    a3c_isRegularLocalRing_atPrime_of_etale (R := MvPolynomial (Fin n) k) P
  let : Algebra Γ(Y, V) (Y.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hyV⟩
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) P := hV.isLocalization_stalk ⟨y, hyV⟩
  exact @IsRegularLocalRing.of_ringEquiv (Localization.AtPrime P) _ hregular
    (Y.presheaf.stalk y) _
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
      (Y.presheaf.stalk y)).toRingEquiv

/-- The diagonal `Tor` modules vanish above `dim 𝒪_{Y,z}`.
Source: theorems `a3b3_diagonalTor_length_of`, `a3b3_isRegularLocalRing_stalk` and
`a3e_isZero_tor_regular`; Mathlib, `ringKrullDim_stalk_eq_coheight`. -/
theorem a3b3_diagonalTor_length_eq_zero [Smooth p] [IsSeparated p] (u v z : Y) (i : ℕ)
    (hi : (Order.coheight z).toNat < i) :
    Module.length (a3b3_diagonalStalk p z)
        (((Tor (ModuleCat.{u} (a3b3_diagonalStalk p z)) i).obj
          (a3b3_productStalkQuot p u v z)).obj (a3b3_diagonalStalkQuot p z)) = 0 := by
  rw [a3b3_diagonalTor_length_of p u v z i]
  have := a3b3_isRegularLocalRing_stalk p z
  rw [Module.length_eq_zero_iff, ← ModuleCat.isZero_iff_subsingleton]
  refine a3e_isZero_tor_regular _ _ i ?_
  rw [ringKrullDim_stalk_eq_coheight]
  have hfin : Order.coheight z ≠ ⊤ := by
    intro h
    have h2 := (isRegularLocalRing_iff (Y.presheaf.stalk z)).mp this
    rw [ringKrullDim_stalk_eq_coheight, h] at h2
    exact absurd (WithBot.coe_injective h2) (ENat.natCast_ne_top _)
  rw [← ENat.natCast_toNat hfin]
  exact_mod_cast hi

/-- The diagonal Euler characteristic is the same for every cutoff `m ≥ dim 𝒪_{Y,z}`.
Source: theorem `a3b3_diagonalTor_length_eq_zero`. -/
theorem a3b3_chi_diagonal_stable [Smooth p] [IsSeparated p] (u v z : Y) {m m' : ℕ}
    (hm : (Order.coheight z).toNat ≤ m) (hmm' : m ≤ m') :
    a3s_chi m (a3b3_productStalkQuot p u v z) (a3b3_diagonalStalkQuot p z) =
      a3s_chi m' (a3b3_productStalkQuot p u v z) (a3b3_diagonalStalkQuot p z) := by
  induction m', hmm' using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [ih]
    unfold a3s_chi
    rw [Finset.sum_range_succ (n := n + 1),
      a3b3_diagonalTor_length_eq_zero p u v z (n + 1) (by omega)]
    simp

end HodgeLean.Adapters
