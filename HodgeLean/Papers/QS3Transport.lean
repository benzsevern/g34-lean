module

public import HodgeLean.Papers.SkeletonG34FiniteDefs

@[expose] public section

/-! Finite orbit transport for QS3 supplier data.
-/
set_option maxHeartbeats 200000
noncomputable section
namespace HodgeLean.Papers
open MulAction

variable {G : Type*} [Group G]

theorem qs3_orbit_zpow (g : G) {X : Type*} [MulAction G X] (x y : X) :
    orbitRel (Subgroup.zpowers g) X x y ↔ ∃ n : ℤ, g ^ n • y = x := by
  change (∃ k : Subgroup.zpowers g, k • y = x) ↔ _
  constructor
  · rintro ⟨⟨k, hk⟩, he⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
    exact ⟨n, he⟩
  · rintro ⟨n, hn⟩
    exact ⟨⟨g ^ n, Subgroup.zpow_mem_zpowers g n⟩, hn⟩

def qs3_smulEquiv {X : Type*} [MulAction G X] (c : G) : X ≃ X where
  toFun := (c • ·)
  invFun := (c⁻¹ • ·)
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]

theorem qs3_conj_zpow_smul {X : Type*} [MulAction G X] (c g : G) (n : ℤ) (x : X) :
    (c * g * c⁻¹) ^ n • (c • x) = c • (g ^ n • x) := by
  simp only [smul_smul]
  rw [← SemiconjBy.zpow_right (show SemiconjBy c g (c * g * c⁻¹) by
    change c * g = (c * g * c⁻¹) * c
    group) n]

def qs3_orbitEquiv (H : Subgroup G) (c g : G) :
    Quotient (orbitRel (Subgroup.zpowers g) (G ⧸ H)) ≃
      Quotient (orbitRel (Subgroup.zpowers (c * g * c⁻¹)) (G ⧸ H)) :=
  Quotient.congr (qs3_smulEquiv c) (by
    intro x y
    rw [qs3_orbit_zpow, qs3_orbit_zpow]
    change (∃ n : ℤ, g ^ n • y = x) ↔
      ∃ n : ℤ, (c * g * c⁻¹) ^ n • (c • y) = c • x
    simp only [qs3_conj_zpow_smul, smul_left_cancel_iff])

theorem qs3_period_transport {X : Type*} [MulAction G X] (c g g' : G)
    (hc : c * g = g' * c) (x : X) :
    Function.minimalPeriod (g' • ·) (c • x) = Function.minimalPeriod (g • ·) x := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  rw [MulAction.isPeriodicPt_smul_iff, MulAction.isPeriodicPt_smul_iff]
  have hn : c * g ^ n = g' ^ n * c := SemiconjBy.pow_right hc n
  rw [smul_smul, ← hn, mul_smul, smul_left_cancel_iff]

theorem qs3_character_transport {m : ℕ} (H : Subgroup G)
    (χ : H →* Multiplicative (ZMod m)) (c g g' : G) (hc : c * g = g' * c)
    (x y : G ⧸ H) (hy : y = c • x) :
    χ ⟨y.out⁻¹ * g' ^ Function.minimalPeriod (g' • ·) y * y.out,
      QuotientGroup.out_conj_pow_minimalPeriod_mem H g' y⟩ =
    χ ⟨x.out⁻¹ * g ^ Function.minimalPeriod (g • ·) x * x.out,
      QuotientGroup.out_conj_pow_minimalPeriod_mem H g x⟩ := by
  have hp : Function.minimalPeriod (g' • ·) y = Function.minimalPeriod (g • ·) x := by
    rw [hy]; exact qs3_period_transport c g g' hc x
  have hxy : (c * x.out : G)⁻¹ * y.out ∈ H := by
    apply QuotientGroup.eq.mp
    rw [← smul_eq_mul, Quotient.mk_smul_out, QuotientGroup.out_eq', hy]
  let h : H := ⟨(c * x.out)⁻¹ * y.out, hxy⟩
  let u : H := ⟨x.out⁻¹ * g ^ Function.minimalPeriod (g • ·) x * x.out,
    QuotientGroup.out_conj_pow_minimalPeriod_mem H g x⟩
  have hv : (⟨y.out⁻¹ * g' ^ Function.minimalPeriod (g' • ·) y * y.out,
      QuotientGroup.out_conj_pow_minimalPeriod_mem H g' y⟩ : H) = h⁻¹ * u * h := by
    apply Subtype.ext
    change y.out⁻¹ * g' ^ Function.minimalPeriod (g' • ·) y * y.out =
      ((c * x.out)⁻¹ * y.out)⁻¹ *
      (x.out⁻¹ * g ^ Function.minimalPeriod (g • ·) x * x.out) *
      ((c * x.out)⁻¹ * y.out)
    rw [hp]
    have hn := SemiconjBy.pow_right hc (Function.minimalPeriod (g • ·) x)
    have he : g' ^ Function.minimalPeriod (g • ·) x =
        c * g ^ Function.minimalPeriod (g • ·) x * c⁻¹ := by
      rw [hn]; group
    rw [he]
    group
  rw [hv, map_mul, map_mul, map_inv]
  simp [mul_comm, u]

end HodgeLean.Papers
