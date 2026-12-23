module

public import HodgeLean.Adapters.IntersectionProductTorLocal
public import HodgeLean.Adapters.IntersectionProductHerbrandDim

@[expose] public section

/-! # Diagonal cone coefficient: localized lengths of a quotient ring

For a surjection `φ : S → G` and a prime `P` of `S`, the localized length `ℓ(G_P)` of `G` as an
`S`-module is the length of the local ring `G_Q` when `Q` is a prime of `G` over `P`, and it is
zero when no prime of `G` lies over `P`.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory

universe u

section
variable {S G : Type u} [CommRing S] [CommRing G] (φ : S →+* G) (hφ : Function.Surjective φ)

include hφ in
/-- The localized length of a quotient ring at a prime under a prime `Q` is the length of `G_Q`.
Source: Mathlib, `Localization.localRingHom`; theorem `a3q_locLen_eq_length`. -/
theorem a3b3_locLen_restrict (Q : Ideal G) [Q.IsPrime] :
    a3e_locLen ⟨Q.comap φ, inferInstance⟩ ((ModuleCat.restrictScalars φ).obj (ModuleCat.of G G)) =
      Module.length (Localization.AtPrime Q) (Localization.AtPrime Q) := by
  set P := Q.comap φ
  let X := Localization.AtPrime Q
  let ψ := Localization.localRingHom P Q φ rfl
  let : Algebra S X := ((algebraMap G X).comp φ).toAlgebra
  let : Algebra (Localization.AtPrime P) X := ψ.toAlgebra
  have : IsScalarTower S (Localization.AtPrime P) X := IsScalarTower.of_algebraMap_eq fun s => by
    change algebraMap G X (φ s) = ψ (algebraMap S _ s)
    rw [Localization.localRingHom_to_map]
  have hψ : Function.Surjective ψ := by
    intro x
    obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl x
    obtain ⟨a, rfl⟩ := hφ a
    obtain ⟨t, ht⟩ := t
    obtain ⟨s, rfl⟩ := hφ t
    refine ⟨IsLocalization.mk' _ a (⟨s, ht⟩ : P.primeCompl), ?_⟩
    rw [Localization.localRingHom_mk']
  let g : (ModuleCat.restrictScalars φ).obj (ModuleCat.of G G) →ₗ[S] X :=
    { toFun := fun x => algebraMap G X (show G from x)
      map_add' := fun x y => map_add (algebraMap G X) (show G from x) y
      map_smul' := fun a x => by
        change algebraMap G X (φ a * (show G from x)) = algebraMap G X (φ a) * _
        rw [map_mul] }
  have hg : IsLocalizedModule P.primeCompl g := by
    constructor
    · rintro ⟨s, hs⟩
      have hu : IsUnit (algebraMap G X (φ s)) :=
        IsLocalization.map_units X (⟨φ s, hs⟩ : Q.primeCompl)
      rw [Module.End.isUnit_iff]
      constructor
      · intro x y hxy
        change algebraMap G X (φ s) * x = algebraMap G X (φ s) * y at hxy
        exact hu.mul_left_cancel hxy
      · intro y
        refine ⟨(hu.unit⁻¹ : Xˣ) * y, ?_⟩
        change algebraMap G X (φ s) * ((hu.unit⁻¹ : Xˣ) * y) = y
        rw [← mul_assoc, hu.mul_val_inv, one_mul]
    · intro x
      obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl x
      obtain ⟨t, ht⟩ := t
      obtain ⟨s, rfl⟩ := hφ t
      refine ⟨⟨a, ⟨s, ht⟩⟩, ?_⟩
      change algebraMap G X (φ s) * IsLocalization.mk' X a (⟨φ s, ht⟩ : Q.primeCompl) =
        algebraMap G X a
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm]
      exact IsLocalization.mk'_mul_cancel_right a (⟨φ s, ht⟩ : Q.primeCompl)
    · intro x y hxy
      obtain ⟨⟨t, ht⟩, h⟩ := (IsLocalization.eq_iff_exists Q.primeCompl X).1 hxy
      obtain ⟨s, rfl⟩ := hφ t
      exact ⟨⟨s, ht⟩, h⟩
  rw [a3q_locLen_eq_length (B := Localization.AtPrime P) ⟨P, inferInstance⟩ _ X g]
  exact Module.length_eq_of_surjective hψ

include hφ in
/-- The localized length of a quotient ring at a prime under which no prime of `G` lies is zero. -/
theorem a3b3_locLen_restrict_eq_zero (P : PrimeSpectrum S)
    (h : ∀ Q : Ideal G, Q.IsPrime → Q.comap φ ≠ P.asIdeal) :
    a3e_locLen P ((ModuleCat.restrictScalars φ).obj (ModuleCat.of G G)) = 0 := by
  have hk : ¬ RingHom.ker φ ≤ P.asIdeal := by
    intro hle
    have hp : (P.asIdeal.map φ).IsPrime := Ideal.map_isPrime_of_surjective hφ hle
    refine h _ hp ?_
    rw [Ideal.comap_map_of_surjective _ hφ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hle
  obtain ⟨s, hs, hsP⟩ := Set.not_subset.mp hk
  refine a3e_locLen_eq_zero P _ s hsP fun x => ?_
  change φ s * (show G from x) = 0
  rw [RingHom.mem_ker.1 hs, zero_mul]

include hφ in
/-- The localized length of a quotient ring, read through a ring isomorphism of the target. -/
theorem a3b3_locLen_restrict_equiv {G' : Type u} [CommRing G'] (ε : G ≃+* G') (Q : Ideal G')
    [Q.IsPrime] :
    a3e_locLen ⟨Q.comap ((ε : G →+* G').comp φ), inferInstance⟩
        ((ModuleCat.restrictScalars φ).obj (ModuleCat.of G G)) =
      Module.length (Localization.AtPrime Q) (Localization.AtPrime Q) := by
  rw [← a3b3_locLen_restrict ((ε : G →+* G').comp φ) (ε.surjective.comp hφ) Q]
  refine a3e_locLen_congr _ ?_
  exact
    { toFun := fun x => ε (show G from x)
      invFun := fun y => ε.symm (show G' from y)
      map_add' := fun x y => map_add ε (show G from x) y
      map_smul' := fun a x => by
        change ε (φ a * (show G from x)) = ε (φ a) * ε (show G from x)
        rw [map_mul]
      left_inv := fun x => ε.symm_apply_apply (show G from x)
      right_inv := fun y => ε.apply_symm_apply (show G' from y) }

include hφ in
/-- The vanishing of the localized length, read through a ring isomorphism of the target. -/
theorem a3b3_locLen_restrict_equiv_eq_zero {G' : Type u} [CommRing G'] (ε : G ≃+* G')
    (P : PrimeSpectrum S)
    (h : ∀ Q : Ideal G', Q.IsPrime → Q.comap ((ε : G →+* G').comp φ) ≠ P.asIdeal) :
    a3e_locLen P ((ModuleCat.restrictScalars φ).obj (ModuleCat.of G G)) = 0 := by
  refine a3b3_locLen_restrict_eq_zero φ hφ P fun Q hQ hc => h (Q.map ε) ?_ ?_
  · exact Ideal.map_isPrime_of_equiv ε
  · rw [← Ideal.comap_comap, ← hc]
    congr 1
    ext x
    rw [Ideal.mem_comap, Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rwa [show x = y from ε.injective hxy.symm]
    · intro hx
      exact ⟨x, hx, rfl⟩

end

end HodgeLean.Adapters
