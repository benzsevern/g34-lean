module

public import HodgeLean.Adapters.IntersectionProductSerreLocal

@[expose] public section

/-! # Finite local diagonal coefficients in étale coordinates -/

noncomputable section
open CategoryTheory CategoryTheory.Limits TensorProduct IsLocalRing

namespace HodgeLean.Adapters

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable (k : Type) [Field k] {S : Type} [CommRing S] [Algebra k S]
  (d : ℕ) [Algebra (MvPolynomial (Fin d) k) S]
  [IsScalarTower k (MvPolynomial (Fin d) k) S]
  [Algebra.Etale (MvPolynomial (Fin d) k) S]
  (𝔭 𝔮 R : Ideal S) [R.IsPrime]

/-- The local intersection Euler sum equals the Euler sum against the diagonal
coordinate differences, with the same truncation.
Source: Serre, *Algèbre locale, multiplicités*, V, B.3. -/
theorem a3cc2_localEuler_eq_diagonalQuotient (A : Type) [CommRing A] [Algebra S A]
    [IsLocalization.AtPrime A R] (n : ℕ) :
    a3s_chi n (ModuleCat.of A (A ⧸ 𝔭.map (algebraMap S A)))
      (ModuleCat.of A (A ⧸ 𝔮.map (algebraMap S A))) =
    a3s_chi n (a3w_MB k 𝔭 𝔮 R)
      (a3c_iterQuot (a3v_xs k d R) (ModuleCat.of (a3v_B k S R) (a3v_B k S R))) := by
  unfold a3s_chi
  apply Finset.sum_congr rfl
  intro i _
  rw [a3w_length_tor_localization R A 𝔭 𝔮 i, a3w_length_eq k d 𝔭 𝔮 R i]

#print axioms a3cc2_localEuler_eq_diagonalQuotient

/-- The diagonal quotient has no Tor above the number of étale coordinates.
Source: Serre, *Algèbre locale, multiplicités*, IV, A, regular sequences. -/
theorem a3cc2_diagonalQuotient_tor_vanish [IsAlgClosed k] [IsDomain S]
    [Algebra.FiniteType k S] (hdim : ringKrullDim S = d) (i : ℕ) (hi : d < i) :
    IsZero (((Tor (ModuleCat.{0} (a3v_B k S R)) i).obj
      (a3w_MB k 𝔭 𝔮 R)).obj
      (a3c_iterQuot (a3v_xs k d R) (ModuleCat.of (a3v_B k S R) (a3v_B k S R)))) := by
  have hv := a3c_isZero_tor_iterQuot (a3w_MB k 𝔭 𝔮 R)
    (a3v_xs k d R) (ModuleCat.of (a3v_B k S R) (a3v_B k S R)) 0
    (a3v_xs_isWeaklyRegular k d R hdim).1
    (fun n hn => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      exact a3c_isZero_tor_self _ j) i
    (by simpa only [zero_add, a3v_xs_length] using hi)
  obtain ⟨e⟩ := a3c_tor_symm (a3w_MB k 𝔭 𝔮 R) i
    (a3c_iterQuot (a3v_xs k d R) (ModuleCat.of (a3v_B k S R) (a3v_B k S R)))
  exact hv.of_iso e.symm

#print axioms a3cc2_diagonalQuotient_tor_vanish

/-- Minimality of the intersection prime makes every diagonal Tor length finite.
Source: Serre, *Algèbre locale, multiplicités*, V, A.1 and B.3. -/
theorem a3cc2_diagonalQuotient_tor_length_ne_top [IsNoetherianRing (S ⊗[k] S)]
    (hR : R ∈ (𝔭 ⊔ 𝔮).minimalPrimes) (i : ℕ) :
    Module.length (a3v_B k S R)
      (((Tor (ModuleCat.{0} (a3v_B k S R)) i).obj (a3w_MB k 𝔭 𝔮 R)).obj
        (a3c_iterQuot (a3v_xs k d R) (ModuleCat.of (a3v_B k S R) (a3v_B k S R)))) ≠ ⊤ := by
  have : Module.Finite (a3v_B k S R)
      (a3c_iterQuot (a3v_xs k d R) (ModuleCat.of (a3v_B k S R) (a3v_B k S R))) :=
    a3c_finite_iterQuot _ _
  apply a3s_length_tor_ne_top
  intro P hM hD
  apply a3w_supp_closed k d 𝔭 𝔮 R hR P
  · exact (Module.mem_support_iff_of_finite).mpr hM
  · exact (a3s_ofList_le_annihilator_iterQuot _ _).trans hD

#print axioms a3cc2_diagonalQuotient_tor_length_ne_top

/-- Extending the diagonal Euler sum beyond the coordinate count changes no coefficient.
Source: Serre, *Algèbre locale, multiplicités*, IV, A and V, B.3. -/
theorem a3cc2_diagonalQuotient_euler_stable [IsAlgClosed k] [IsDomain S]
    [Algebra.FiniteType k S] (hdim : ringKrullDim S = d) {m n : ℕ}
    (hdm : d ≤ m) (hmn : m ≤ n) :
    a3s_chi m (a3w_MB k 𝔭 𝔮 R)
      (a3c_iterQuot (a3v_xs k d R) (ModuleCat.of (a3v_B k S R) (a3v_B k S R))) =
    a3s_chi n (a3w_MB k 𝔭 𝔮 R)
      (a3c_iterQuot (a3v_xs k d R) (ModuleCat.of (a3v_B k S R) (a3v_B k S R))) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [ih]
    unfold a3s_chi
    rw [Finset.sum_range_succ (n := n + 1)]
    have hz := a3cc2_diagonalQuotient_tor_vanish k d 𝔭 𝔮 R hdim (n + 1) (by omega)
    rw [Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hz)]
    simp

#print axioms a3cc2_diagonalQuotient_euler_stable

/-- In an étale affine presentation of the stalk, Serre's coefficient is the
Euler sum against the diagonal coordinate quotient, at its defining cutoff.
Source: Serre, *Algèbre locale, multiplicités*, V, B.3. -/
theorem a3cc2_serreMult_eq_etaleDiagonalEuler (X : AlgebraicGeometry.Scheme.{0})
    (z x y : X) [Algebra S (X.presheaf.stalk z)]
    [IsLocalization.AtPrime (X.presheaf.stalk z) R]
    (hx : a3i_stalkIdeal X z x = 𝔭.map (algebraMap S (X.presheaf.stalk z)))
    (hy : a3i_stalkIdeal X z y = 𝔮.map (algebraMap S (X.presheaf.stalk z))) :
    a3i_serreMult X z x y =
      a3s_chi (Order.coheight z).toNat (a3w_MB k 𝔭 𝔮 R)
        (a3c_iterQuot (a3v_xs k d R) (ModuleCat.of (a3v_B k S R) (a3v_B k S R))) := by
  change a3s_chi (Order.coheight z).toNat
    (ModuleCat.of _ (X.presheaf.stalk z ⧸ a3i_stalkIdeal X z x))
    (ModuleCat.of _ (X.presheaf.stalk z ⧸ a3i_stalkIdeal X z y)) = _
  rw [hx, hy]
  exact a3cc2_localEuler_eq_diagonalQuotient k d 𝔭 𝔮 R (X.presheaf.stalk z) _

#print axioms a3cc2_serreMult_eq_etaleDiagonalEuler

end HodgeLean.Adapters
