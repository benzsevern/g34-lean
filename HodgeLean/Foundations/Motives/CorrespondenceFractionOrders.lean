module

public import HodgeLean.Foundations.ChowCorrespondenceValuation

@[expose] public section

/-! # Transport of integer orders under field extension
-/

noncomputable section
open AlgebraicGeometry
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Equality of local element orders transports to equality of rational-function orders. -/
theorem ordZ_map_of_local_orders
    {A B K L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [CommRing B] [IsDomain B] [IsNoetherianRing B] [Ring.KrullDimLE 1 B]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra B L] [IsFractionRing B L]
    (f : A →+* B) (g : K →+* L)
    (hcomp : ∀ a, g (algebraMap A K a) = algebraMap B L (f a))
    (hord : ∀ a, Ring.ord B (f a) = Ring.ord A a) (φ : K) :
    a2r_ordZ B L (g φ) = a2r_ordZ A K φ := by
  have hf : Function.Injective f := by
    intro a b hab
    apply IsFractionRing.injective A K
    apply g.injective
    rw [hcomp a, hcomp b, hab]
  by_cases hφ : φ = 0
  · rw [hφ, map_zero, a2r_ordZ_zero, a2r_ordZ_zero]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) φ
  have ha : a ≠ 0 := by
    intro ha
    apply hφ
    rw [ha, map_zero, zero_div]
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have haK : algebraMap A K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha
  have hbK : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb0
  have haB : f a ≠ 0 := (map_ne_zero_iff f hf).mpr ha
  have hbB : f b ≠ 0 := (map_ne_zero_iff f hf).mpr hb0
  have haL : algebraMap B L (f a) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr haB
  have hbL : algebraMap B L (f b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hbB
  rw [map_div₀, hcomp a, hcomp b, a2r_ordZ_div haL hbL, a2r_ordZ_div haK hbK,
    a2r_ordZ_algebraMap haB, a2r_ordZ_algebraMap hbB,
    a2r_ordZ_algebraMap ha, a2r_ordZ_algebraMap hb0, hord a, hord b]

end HodgeLean.Foundations.Motives
