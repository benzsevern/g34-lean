module

public import HodgeLean.Papers.QS3Transport

@[expose] public section

/-! Exponent multiset transport for QS3 supplier data.
-/
set_option maxHeartbeats 200000
noncomputable section
namespace HodgeLean.Papers
open MulAction Multiplicative
variable {G : Type*} [Group G]

theorem qs3_local_transport {m : ℕ} (H : Subgroup G)
    (χ : H →* Multiplicative (ZMod m)) (c g : G)
    (q : Quotient (orbitRel (Subgroup.zpowers g) (G ⧸ H))) :
    χ (papersLocalMonodromy H (c * g * c⁻¹) (qs3_orbitEquiv H c g q)) =
      χ (papersLocalMonodromy H g q) := by
  let e := qs3_orbitEquiv H c g
  have he : (Quotient.mk'' (e q).out :
      Quotient (orbitRel (Subgroup.zpowers (c * g * c⁻¹)) (G ⧸ H))) =
      Quotient.mk'' (c • q.out) := by
    calc
      _ = e q := Quotient.out_eq' _
      _ = e (Quotient.mk'' q.out) := congrArg e (Quotient.out_eq' q).symm
      _ = _ := rfl
  obtain ⟨n, hn⟩ := (qs3_orbit_zpow (c * g * c⁻¹) _ _).mp (Quotient.exact he)
  apply qs3_character_transport H χ ((c * g * c⁻¹) ^ n * c) g (c * g * c⁻¹)
  · have hc : c * g = (c * g * c⁻¹) * c := by group
    have hp : (c * g * c⁻¹) ^ n * (c * g * c⁻¹) =
        (c * g * c⁻¹) * (c * g * c⁻¹) ^ n :=
      (Commute.refl (c * g * c⁻¹)).zpow_left n
    calc
      _ = (c * g * c⁻¹) ^ n * (c * g) := mul_assoc _ _ _
      _ = (c * g * c⁻¹) ^ n * ((c * g * c⁻¹) * c) := congrArg _ hc
      _ = _ := by rw [← mul_assoc, hp, mul_assoc]
  · simpa only [mul_smul] using hn.symm

theorem qs3_exps_conj [Finite G] {m : ℕ} (H : Subgroup G)
    (χ : H →* Multiplicative (ZMod m)) (c g : G) :
    papersExps H χ (c * g * c⁻¹) = papersExps H χ g := by
  classical
  letI := Fintype.ofFinite (Quotient (orbitRel (Subgroup.zpowers g) (G ⧸ H)))
  letI := Fintype.ofFinite
    (Quotient (orbitRel (Subgroup.zpowers (c * g * c⁻¹)) (G ⧸ H)))
  unfold papersExps
  rw [← Multiset.map_univ_val_equiv (qs3_orbitEquiv H c g), Multiset.map_map]
  congr 2
  funext q
  exact congrArg toAdd (qs3_local_transport H χ c g q)

theorem qs3_exps_scale [Finite G] {m : ℕ} (H : Subgroup G)
    (χ χ' : H →* Multiplicative (ZMod m)) (a : (ZMod m)ˣ)
    (hχ : ∀ x, toAdd (χ' x) = a * toAdd (χ x)) (g : G) :
    papersExps H χ' g = (papersExps H χ g).map (fun x => (a : ZMod m) * x) := by
  classical
  unfold papersExps
  simp only [hχ]
  rw [Multiset.filter_map, Multiset.filter_map, Multiset.map_map]
  congr 1
  apply Multiset.filter_congr
  intro q hq
  simp only [Function.comp_apply]
  have hz (x : ZMod m) : (a : ZMod m) * x = 0 ↔ x = 0 := by
    constructor
    · intro hx
      have hh := congrArg (fun z => (↑a⁻¹ : ZMod m) * z) hx
      simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using hh
    · rintro rfl; exact mul_zero _
  exact (hz _).not

end HodgeLean.Papers
