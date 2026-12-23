module

public import HodgeLean.Adapters.IntersectionProductLocalAssembly

@[expose] public section

/-! # Flat local extension of intersection multiplicities
-/

noncomputable section
open CategoryTheory
open scoped TensorProduct
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- The length of each base-changed Tor group is weighted by the length of the local fibre. -/
theorem flat_tor_length {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (M N : ModuleCat.{0} A) (i : ℕ) :
    Module.length B (((Tor (ModuleCat.{0} B) i).obj
      ((ModuleCat.extendScalars (algebraMap A B)).obj M)).obj
        ((ModuleCat.extendScalars (algebraMap A B)).obj N)) =
      Module.length A (((Tor (ModuleCat.{0} A) i).obj M).obj N) *
        Module.length B (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) := by
  obtain ⟨e⟩ := a3i_local_flat_tor_basechange (algebraMap A B)
    (RingHom.flat_algebraMap_iff.mpr inferInstance) M N i
  rw [e.toLinearEquiv.length_eq, a3w_length_extendScalars]
  exact IsLocalRing.length_baseChange A B (((Tor (ModuleCat.{0} A) i).obj M).obj N)

/-- Flat extension weights the truncated Serre pairing by the local fibre length. -/
theorem flat_chi {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (M N : ModuleCat.{0} A) (m : ℕ) :
    a3s_chi m ((ModuleCat.extendScalars (algebraMap A B)).obj M)
        ((ModuleCat.extendScalars (algebraMap A B)).obj N) =
      a3s_chi m M N *
        ((Module.length B (B ⧸ (IsLocalRing.maximalIdeal A).map
          (algebraMap A B))).toNat : ℤ) := by
  simp only [a3s_chi, flat_tor_length, ENat.toNat_mul, Nat.cast_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Extending both quotient modules weights their Serre pairing by the local fibre length. -/
theorem flat_quotient_chi {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (I J : Ideal A) (m : ℕ) :
    a3s_chi m (ModuleCat.of B (B ⧸ I.map (algebraMap A B)))
        (ModuleCat.of B (B ⧸ J.map (algebraMap A B))) =
      a3s_chi m (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A (A ⧸ J)) *
        ((Module.length B (B ⧸ (IsLocalRing.maximalIdeal A).map
          (algebraMap A B))).toNat : ℤ) := by
  have ht := flat_chi (B := B) (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A (A ⧸ J)) m
  rw [a3s_chi_congr (a3w_extQuot I), a3s_chi_symm,
    a3s_chi_congr (a3w_extQuot J), a3s_chi_symm] at ht
  exact ht

/-- With residue-field fibre, flat local extension preserves the quotient Serre pairing. -/
theorem flat_quotient_chi_of_maximalIdeal {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B)
    (I J : Ideal A) (m : ℕ) :
    a3s_chi m (ModuleCat.of B (B ⧸ I.map (algebraMap A B)))
        (ModuleCat.of B (B ⧸ J.map (algebraMap A B))) =
      a3s_chi m (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A (A ⧸ J)) := by
  have hlen : Module.length B (B ⧸ IsLocalRing.maximalIdeal B) = 1 := by
    apply Module.length_eq_one_iff.mpr
    apply isSimpleModule_iff_isCoatom.mpr
    exact Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal _)
  rw [flat_quotient_chi, hmax, hlen, ENat.toNat_one, Nat.cast_one, mul_one]

end HodgeLean.Foundations.Motives
