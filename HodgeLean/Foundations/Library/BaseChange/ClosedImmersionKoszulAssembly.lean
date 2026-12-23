module

public import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszulDefs
import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionEulerValues
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerField
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerValues

/-! # The closed-immersion Euler recurrence from the Koszul splitting

`closedImmersionEulerDifference_of_koszul`: on the pulled-back standard cover, the Koszul
splitting `0 → Z i → ⨁_{C(n+1, i+1)} F (d + i + 1) → Z (i + 1) → 0` with `Z 0 ≅ F d` gives, by
additivity and the biproduct power, the Euler value `(-1)^i Σ_{l ≤ i} (-1)^l C(n+1, l) χ(d + l)`
of `Z i`; at `i = n`, `Z n ≅ F (d + n + 1)` and uniqueness of Euler values give the recurrence.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Scheme.Modules BigOperators
open HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy
  (HasOrderedCechEulerValue ClosedImmersionEulerDifference)
open HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszul
  (OrderedCechEulerShortExact OrderedCechEulerBiproductPower ClosedImmersionKoszulSplitting)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts

namespace HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszulAssembly

universe u

/-- The closed-immersion Euler recurrence from Euler additivity, the biproduct power and the Koszul
splitting. Source: Stacks Project (2026), Lemma 36.16.2 (Tag 0BQS) and §33.33, Lemma 33.33.2,
citation not checked against the text. -/
theorem closedImmersionEulerDifference_of_koszul (hSE : OrderedCechEulerShortExact.{u})
    (hB : OrderedCechEulerBiproductPower.{u}) (hK : ClosedImmersionKoszulSplitting.{u}) :
    ClosedImmersionEulerDifference.{u} := by
  intro k _ n X j _ M _ _
  dsimp only
  intro χ hχ d
  have : IsSeparated (j ≫ ProjSpace.π k n) := inferInstance
  have hobt := hK n j M d
  obtain ⟨Z, ⟨e₀⟩, ⟨eₙ⟩, hS⟩ := hobt
  have hstep : ∀ i, i ≤ n → HasOrderedCechEulerValue (j ≫ ProjSpace.π k n) (Z i)
      (ProjSpace.stdCoverPullback j)
      ((-1 : ℤ) ^ i * ∑ l ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ l * (Nat.choose (n + 1) l : ℤ) * χ (d + l)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 := Hilbert.ProjectiveFibreEulerField.hasOrderedCechEulerValue_of_iso e₀.symm
        (hχ d (ProjSpace.stdCoverPullback j))
      have heq : χ d = (-1 : ℤ) ^ 0 * ∑ l ∈ Finset.range (0 + 1),
          (-1 : ℤ) ^ l * (Nat.choose (n + 1) l : ℤ) * χ (d + l) := by
        simp
      rw [heq] at h0
      exact h0
    | succ i ih =>
      intro hi
      have hobtS := hS i (by omega)
      obtain ⟨S, hSex, hq₁, hq₂, hq₃, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := hobtS
      have h₁ := Hilbert.ProjectiveFibreEulerField.hasOrderedCechEulerValue_of_iso e₁.symm (ih (by omega))
      have h₂ := Hilbert.ProjectiveFibreEulerField.hasOrderedCechEulerValue_of_iso e₂.symm
        (hB (j ≫ ProjSpace.π k n) _ (ProjSpace.stdCoverPullback j) (Nat.choose (n + 1) (i + 1))
          (χ (d + (i + 1))) (hχ (d + (i + 1)) (ProjSpace.stdCoverPullback j)))
      have h₃ := hSE (j ≫ ProjSpace.π k n) S hSex hq₁ hq₂ hq₃ (ProjSpace.stdCoverPullback j) _ _
        h₁ h₂
      have h₄ := Hilbert.ProjectiveFibreEulerField.hasOrderedCechEulerValue_of_iso e₃ h₃
      have hsq : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by
        rw [← mul_pow]
        norm_num
      have heq : (Nat.choose (n + 1) (i + 1) : ℤ) * χ (d + (i + 1)) -
            (-1 : ℤ) ^ i * ∑ l ∈ Finset.range (i + 1),
              (-1 : ℤ) ^ l * (Nat.choose (n + 1) l : ℤ) * χ (d + l) =
          (-1 : ℤ) ^ (i + 1) * ∑ l ∈ Finset.range (i + 1 + 1),
            (-1 : ℤ) ^ l * (Nat.choose (n + 1) l : ℤ) * χ (d + l) := by
        rw [Finset.sum_range_succ _ (i + 1)]
        linear_combination (-((Nat.choose (n + 1) (i + 1) : ℤ) * χ (d + (i + 1)))) * hsq
      rw [heq] at h₄
      exact h₄
  have hn := hstep n le_rfl
  have hlast := Hilbert.ProjectiveFibreEulerField.hasOrderedCechEulerValue_of_iso eₙ.symm
    (hχ (d + (n + 1)) (ProjSpace.stdCoverPullback j))
  have huniq := Hilbert.ProjectiveFibreEulerValues.hasOrderedCechEulerValue_unique hn hlast
  have hsq : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hrange : Finset.range (n + 2) = Finset.range (n + 1 + 1) := rfl
  rw [hrange, Finset.sum_range_succ _ (n + 1), Nat.choose_self, Nat.cast_one]
  linear_combination ((-1 : ℤ) ^ n) * huniq -
    (∑ l ∈ Finset.range (n + 1), (-1 : ℤ) ^ l * (Nat.choose (n + 1) l : ℤ) * χ (d + l)) * hsq

#print axioms closedImmersionEulerDifference_of_koszul

end HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszulAssembly
