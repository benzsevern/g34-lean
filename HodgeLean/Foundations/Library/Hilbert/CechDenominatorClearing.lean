module

public import HodgeLean.Foundations.Library.Hilbert.CechRedundantSeparation
public import HodgeLean.Foundations.Library.Hilbert.CoordinateLocalization

@[expose] public section

/-! # Clearing a coordinate from native homogeneous fractions -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Clearing a coordinate denominator detects the kernel of localization,
including coordinate torsion. -/
theorem nativeSection_restrict_zero_iff {n : ℕ} (D : GradedModule ℂ n)
    (S : Finset (Fin (n + 1))) (j : Fin (n + 1)) (x : GradedModule.sec D S) :
    GradedModule.secIncl D (Finset.subset_insert j S) x = 0 ↔
      ∃ N : ℕ, (GradedModule.coordinateRaiseHom D N j).secMap S x = 0 := by
  classical
  induction x using Quotient.inductionOn with
  | _ x =>
    constructor
    · intro hx
      obtain ⟨c, hc, hz⟩ := (nativeFraction_zero_iff D _ _).mp hx
      let b : Fin (n + 1) → ℕ := fun k => if k ∈ S then c k else 0
      have hb : ∀ k ∉ S, b k = 0 := by
        intro k hk
        exact ite_eq_right hk
      refine ⟨c j, (nativeFraction_zero_iff (D.shift (c j)) S _).mpr ⟨b, hb, ?_⟩⟩
      change GradedModule.monMul D b ((D.xMul j ^ c j) x.num) = 0
      rw [← GradedModule.monMul_single, ← GradedModule.monMul_add_apply]
      apply nativeMonMul_zero_of_le D c _ ?_ x.num hz
      intro k
      by_cases hk : k ∈ S
      · simp only [Pi.add_apply, b, ite_eq_left hk]
        exact Nat.le_add_right _ _
      · by_cases hkj : k = j
        · subst k
          simp only [Pi.add_apply, b, ite_eq_right hk, Pi.single_eq_same, zero_add, le_refl]
        · rw [hc k (by simpa only [Finset.mem_insert, not_or] using And.intro hkj hk)]
          exact Nat.zero_le _
    · rintro ⟨N, hN⟩
      apply GradedModule.coordinateRaiseHom_secMap_injective D N j (Finset.mem_insert_self j S)
      rw [map_zero]
      have hcomm := LinearMap.congr_fun
        ((GradedModule.coordinateRaiseHom D N j).secMap_incl (Finset.subset_insert j S))
        (GradedModule.sec.mk D S x)
      change (GradedModule.coordinateRaiseHom D N j).secMap S
        (GradedModule.sec.mk D S x) = 0 at hN
      simp only [LinearMap.comp_apply] at hcomm
      rw [hN, map_zero] at hcomm
      exact hcomm.symm

/-- A denominator vector with one specified coordinate removed. -/
def nativeEraseExponent {n : ℕ} (a : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    Fin (n + 1) → ℕ := fun k => if k = j then 0 else a k

theorem nativeEraseExponent_add_single {n : ℕ} (a : Fin (n + 1) → ℕ)
    (j : Fin (n + 1)) : nativeEraseExponent a j + Pi.single j (a j) = a := by
  classical
  funext k
  by_cases hk : k = j
  · subst k
    simp only [nativeEraseExponent, ite_true, Pi.add_apply, Pi.single_eq_same, zero_add]
  · simp only [nativeEraseExponent, ite_eq_right hk, Pi.add_apply, Pi.single_eq_of_ne hk, add_zero]

theorem nativeEraseExponent_sum {n : ℕ} (a : Fin (n + 1) → ℕ)
    (j : Fin (n + 1)) :
    (∑ k, (nativeEraseExponent a j k : ℤ)) + (a j : ℤ) = ∑ k, (a k : ℤ) := by
  have h := congrArg (fun b : Fin (n + 1) → ℕ => ∑ k, (b k : ℤ))
    (nativeEraseExponent_add_single a j)
  simpa only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib,
    ← Nat.cast_sum, Fintype.sum_pi_single'] using h

/-- Multiplication by enough copies of the extra coordinate removes that
coordinate from the denominator, with the corresponding positive twist. -/
def nativeClearCoordinateFrac {n : ℕ} (D : GradedModule ℂ n)
    (S : Finset (Fin (n + 1))) (j : Fin (n + 1))
    (x : GradedModule.Frac D (insert j S)) (N : ℕ) (hN : x.denExp j ≤ N) :
    GradedModule.Frac (D.shift N) S where
  denExp := nativeEraseExponent x.denExp j
  hden k hk := by
    classical
    by_cases hkj : k = j
    · exact ite_eq_left hkj
    · exact (ite_eq_right hkj).trans (x.hden k (by
        simpa only [Finset.mem_insert, not_or] using And.intro hkj hk))
  num := (D.xMul j ^ (N - x.denExp j)) x.num
  hnum := by
    have hm := GradedModule.xMul_pow_mem_grade D j (N - x.denExp j) _ x.num x.hnum
    change _ ∈ D.grade ((∑ k, (nativeEraseExponent x.denExp j k : ℤ)) + (N : ℤ))
    have hs := nativeEraseExponent_sum x.denExp j
    have hsub : ((N - x.denExp j : ℕ) : ℤ) = (N : ℤ) - (x.denExp j : ℤ) :=
      Nat.cast_sub hN
    have he : (∑ k, (nativeEraseExponent x.denExp j k : ℤ)) + (N : ℤ) =
        (∑ k, (x.denExp k : ℤ)) + (N - x.denExp j : ℕ) := by omega
    rw [he]
    exact hm

theorem nativeClearCoordinateFrac_spec {n : ℕ} (D : GradedModule ℂ n)
    (S : Finset (Fin (n + 1))) (j : Fin (n + 1))
    (x : GradedModule.Frac D (insert j S)) (N : ℕ) (hN : x.denExp j ≤ N) :
    GradedModule.secIncl (D.shift N) (Finset.subset_insert j S)
      (GradedModule.sec.mk _ S (nativeClearCoordinateFrac D S j x N hN)) =
      (GradedModule.coordinateRaiseHom D N j).secMap (insert j S)
        (GradedModule.sec.mk _ _ x) := by
  apply (GradedModule.sec_mk_eq _ _).mpr
  refine ⟨0, fun _ _ => rfl, ?_⟩
  change GradedModule.monMul D (0 + x.denExp)
      ((D.xMul j ^ (N - x.denExp j)) x.num) =
    GradedModule.monMul D (0 + nativeEraseExponent x.denExp j) ((D.xMul j ^ N) x.num)
  rw [zero_add, zero_add, ← GradedModule.monMul_single, ← GradedModule.monMul_single,
    ← GradedModule.monMul_add_apply, ← GradedModule.monMul_add_apply]
  apply GradedModule.monMul_congr
  intro k
  have he := congrFun (nativeEraseExponent_add_single x.denExp j) k
  by_cases hk : k = j
  · subst k
    simp only [Pi.add_apply, Pi.single_eq_same, nativeEraseExponent, ite_eq_left rfl] at *
    omega
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hk, add_zero] at *
    exact he.symm

/-- Every section on the enlarged intersection descends after multiplication
by all sufficiently large powers of the extra coordinate. The witness is an
actual homogeneous fraction on the smaller intersection. -/
theorem nativeSection_clear_coordinate {n : ℕ} (D : GradedModule ℂ n)
    (S : Finset (Fin (n + 1))) (j : Fin (n + 1))
    (x : GradedModule.sec D (insert j S)) :
    ∃ B : ℕ, ∀ N : ℕ, B ≤ N → ∃ y : GradedModule.sec (D.shift N) S,
      GradedModule.secIncl (D.shift N) (Finset.subset_insert j S) y =
        (GradedModule.coordinateRaiseHom D N j).secMap (insert j S) x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    exact ⟨x.denExp j, fun N hN => ⟨GradedModule.sec.mk _ _
      (nativeClearCoordinateFrac D S j x N hN), nativeClearCoordinateFrac_spec D S j x N hN⟩⟩

#print axioms nativeSection_restrict_zero_iff
#print axioms nativeEraseExponent
#print axioms nativeEraseExponent_add_single
#print axioms nativeEraseExponent_sum
#print axioms nativeClearCoordinateFrac
#print axioms nativeClearCoordinateFrac_spec
#print axioms nativeSection_clear_coordinate
end HodgeLean.Foundations.Library.Hilbert
