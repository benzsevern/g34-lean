module

public import HodgeLean.Adapters.NormalConeB3Local

@[expose] public section

/-! # Diagonal cone coefficient: localization of the Kähler conormal algebras

For `B = A_f`, `B ⊗ₖ B` is the localization of `A ⊗ₖ A` away from `f ⊗ f`, the diagonal ideal
extends, and modulo the diagonal ideal `f ⊗ 1 = 1 ⊗ f`. So `Sym_B(Ω_{B/k})` is the localization of
`Sym_A(Ω_{A/k})` away from `f`, and the Kähler conormal algebras of a scheme over a field form a
coequifibered diagram on the small affine Zariski site.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry TensorProduct
universe u

section kaehler
variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] (f : A) [IsLocalization.Away f B]

local notation "ρ" => IsScalarTower.toAlgHom k A B

/-- `B ⊗ₖ B` is the localization of `A ⊗ₖ A` away from `f ⊗ f`.
Source: Mathlib, `IsLocalization.tensorProduct_tensorProduct`,
`IsLocalization.tensorProduct_tensorProduct_right` and `IsLocalization.Away.mul'`. -/
theorem a3b3_tensor_isLocalizationAway :
    @IsLocalization.Away (A ⊗[k] A) _ (f ⊗ₜ[k] f) (B ⊗[k] B) _
      (Algebra.TensorProduct.map ρ ρ).toRingHom.toAlgebra := by
  let i1 : Algebra (A ⊗[k] A) (B ⊗[k] A) :=
    (Algebra.TensorProduct.map ρ (AlgHom.id k A)).toRingHom.toAlgebra
  let i2 : Algebra (B ⊗[k] A) (B ⊗[k] B) :=
    (Algebra.TensorProduct.map (AlgHom.id k B) ρ).toRingHom.toAlgebra
  let i3 : Algebra (A ⊗[k] A) (B ⊗[k] B) :=
    (Algebra.TensorProduct.map ρ ρ).toRingHom.toAlgebra
  have t1 : IsScalarTower A (A ⊗[k] A) (B ⊗[k] A) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply]
  have h1 : IsLocalization (Algebra.algebraMapSubmonoid (A ⊗[k] A) (Submonoid.powers f))
      (B ⊗[k] A) :=
    IsLocalization.tensorProduct_tensorProduct k A (Submonoid.powers f) B (by
      ext a; simp [RingHom.algebraMap_toAlgebra])
  have h1' : IsLocalization.Away (f ⊗ₜ[k] (1 : A)) (B ⊗[k] A) := by
    have : Algebra.algebraMapSubmonoid (A ⊗[k] A) (Submonoid.powers f) =
        Submonoid.powers (f ⊗ₜ[k] (1 : A)) := by
      rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]; rfl
    show IsLocalization (Submonoid.powers _) _
    rw [← this]; exact h1
  have t2 : IsScalarTower B (B ⊗[k] A) (B ⊗[k] B) := by
    refine IsScalarTower.of_algebraMap_eq fun b => ?_
    simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply]
  have h2 : IsLocalization ((Submonoid.powers f).map
      (Algebra.TensorProduct.includeRight (R := k) (A := B))) (B ⊗[k] B) :=
    IsLocalization.tensorProduct_tensorProduct_right k B (Submonoid.powers f) B (by
      ext a; simp [RingHom.algebraMap_toAlgebra])
  have h2' : IsLocalization.Away (algebraMap (A ⊗[k] A) (B ⊗[k] A) ((1 : A) ⊗ₜ[k] f))
      (B ⊗[k] B) := by
    have : (Submonoid.powers f).map (Algebra.TensorProduct.includeRight (R := k) (A := B)) =
        Submonoid.powers (algebraMap (A ⊗[k] A) (B ⊗[k] A) ((1 : A) ⊗ₜ[k] f)) := by
      rw [Submonoid.map_powers]
      congr 1
      simp [RingHom.algebraMap_toAlgebra]
    show IsLocalization (Submonoid.powers _) _
    rw [← this]; exact h2
  have t3 : IsScalarTower (A ⊗[k] A) (B ⊗[k] A) (B ⊗[k] B) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    simp only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    rfl
  have := IsLocalization.Away.mul' (B ⊗[k] A) (B ⊗[k] B) (f ⊗ₜ[k] (1 : A)) ((1 : A) ⊗ₜ[k] f)
  rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at this

omit [IsLocalization.Away f B] in
private theorem a3b3_tmul_sub_mem_ideal (a b : A) :
    a ⊗ₜ[k] b - b ⊗ₜ[k] a ∈ KaehlerDifferential.ideal k A := by
  rw [KaehlerDifferential.ideal, RingHom.mem_ker, map_sub,
    Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul, mul_comm,
    sub_self]

include f in
/-- The diagonal ideal of `B ⊗ₖ B` is the extension of that of `A ⊗ₖ A`.
Source: Mathlib, `KaehlerDifferential.span_range_eq_ideal` and `IsLocalization.mk'_spec`. -/
theorem a3b3_kaehlerIdeal_map_eq :
    (KaehlerDifferential.ideal k A).map (Algebra.TensorProduct.map ρ ρ).toRingHom =
      KaehlerDifferential.ideal k B := by
  refine le_antisymm (a3b3_kaehlerIdeal_map_le ρ) ?_
  rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.span_le]
  rintro _ ⟨b, rfl⟩
  obtain ⟨a, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) b
  set u : B := algebraMap A B (f ^ n)
  have hu : IsUnit u := IsLocalization.map_units B (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
  set m : B := IsLocalization.mk' B a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
  have hm : m * u = algebraMap A B a := IsLocalization.mk'_spec B a _
  have hmap : (Algebra.TensorProduct.map ρ ρ).toRingHom ((f ^ n) ⊗ₜ[k] a - a ⊗ₜ[k] (f ^ n)) =
      (u ⊗ₜ[k] u) * ((1 : B) ⊗ₜ[k] m - m ⊗ₜ[k] (1 : B)) := by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, Algebra.TensorProduct.map_tmul,
      IsScalarTower.coe_toAlgHom', mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      ← hm, u]
    rw [mul_comm m]
  have hunit : IsUnit (u ⊗ₜ[k] u) := by
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    exact isUnit_iff_exists_inv.2 ⟨v ⊗ₜ[k] v, by
      rw [Algebra.TensorProduct.tmul_mul_tmul, hv, Algebra.TensorProduct.one_def]⟩
  obtain ⟨w, hw⟩ := hunit.exists_left_inv
  have : (1 : B) ⊗ₜ[k] m - m ⊗ₜ[k] (1 : B) =
      w * (Algebra.TensorProduct.map ρ ρ).toRingHom ((f ^ n) ⊗ₜ[k] a - a ⊗ₜ[k] (f ^ n)) := by
    rw [hmap, ← mul_assoc, hw, one_mul]
  change (1 : B) ⊗ₜ[k] m - m ⊗ₜ[k] (1 : B) ∈ _
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (a3b3_tmul_sub_mem_ideal _ _))

include f in
/-- The Kähler conormal algebras localize: for `B = A_f`, `Sym_B(Ω_{B/k})` is the localization of
`Sym_A(Ω_{A/k})` away from `f`.
Source: Hartshorne, *Algebraic Geometry*, II, §8; Matsumura, *Commutative Ring Theory*, §25. -/
theorem a3b3_kaehlerConormalMap_isLocalizationAway :
    @IsLocalization.Away (a3b3_conormalAlg (KaehlerDifferential.ideal k A)) _
      (algebraMap (A ⊗[k] A) _ (f ⊗ₜ[k] (1 : A)))
      (a3b3_conormalAlg (KaehlerDifferential.ideal k B)) _
      (a3b3_kaehlerConormalMap ρ).toAlgebra := by
  have h := a3b3_conormalMap_isLocalizationAway' (Algebra.TensorProduct.map ρ ρ).toRingHom
    (f ⊗ₜ[k] f) (a3b3_tensor_isLocalizationAway f) _ _ (a3b3_kaehlerIdeal_map_eq f)
    (a3b3_kaehlerIdeal_map_le ρ)
  let := (a3b3_kaehlerConormalMap ρ).toAlgebra
  change IsLocalization.Away _ _ at h
  set x := algebraMap (A ⊗[k] A) (a3b3_conormalAlg (KaehlerDifferential.ideal k A))
    (f ⊗ₜ[k] (1 : A))
  have hx : algebraMap (A ⊗[k] A) (a3b3_conormalAlg (KaehlerDifferential.ideal k A))
      (f ⊗ₜ[k] f) = x * x := by
    have h1 : algebraMap (A ⊗[k] A) (a3b3_conormalAlg (KaehlerDifferential.ideal k A))
        ((1 : A) ⊗ₜ[k] f) = x := by
      rw [← sub_eq_zero, ← map_sub]
      exact a3b3_conormalAlg_algebraMap_eq_zero _ _ (a3b3_tmul_sub_mem_ideal _ _)
    calc _ = algebraMap (A ⊗[k] A) (a3b3_conormalAlg (KaehlerDifferential.ideal k A))
          (f ⊗ₜ[k] (1 : A)) * algebraMap (A ⊗[k] A)
            (a3b3_conormalAlg (KaehlerDifferential.ideal k A)) ((1 : A) ⊗ₜ[k] f) := by
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = x * x := by rw [h1]
  rw [hx] at h
  have : IsLocalization.Away (x * x) (a3b3_conormalAlg (KaehlerDifferential.ideal k B)) := h
  refine IsLocalization.Away.mk x ?_ (fun s => ?_) (fun a b hab => ?_)
  · have hu := IsLocalization.Away.algebraMap_isUnit
      (S := a3b3_conormalAlg (KaehlerDifferential.ideal k B)) (x * x)
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (x * x) s
    exact ⟨2 * n, a, by rw [← ha, pow_mul, map_mul, sq]⟩
  · obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (x * x) hab
    exact ⟨2 * n, by rw [pow_mul, sq]; exact hn⟩

end kaehler

open Scheme.AffineZariskiSite in
/-- The Kähler conormal algebras of a scheme over a field localize: over a basic open `D(f)` of an
affine `U`, `Sym(Ω_{Γ(D f)/k})` is the localization of `Sym(Ω_{Γ(U)/k})` away from `f`.
Source: Hartshorne, *Algebraic Geometry*, II, §8; Mathlib,
`coequifibered_iff_forall_isLocalizationAway` and `IsAffineOpen.isLocalization_basicOpen`. -/
theorem a3b3_tangentDiagramMap_coequifibered {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) : (a3b3_tangentDiagramMap p).Coequifibered := by
  refine coequifibered_iff_forall_isLocalizationAway.mpr fun U f => ?_
  let : Algebra k Γ(Y, U.1) := (a3b2_fieldMap k Y p U.1).toAlgebra
  let : Algebra k Γ(Y, (U.basicOpen f).1) := (a3b2_fieldMap k Y p (U.basicOpen f).1).toAlgebra
  let : Algebra Γ(Y, U.1) Γ(Y, (U.basicOpen f).1) :=
    (a3b3_restrict (homOfLE (U.basicOpen_le f))).toAlgebra
  have : IsScalarTower k Γ(Y, U.1) Γ(Y, (U.basicOpen f).1) :=
    IsScalarTower.of_algebraMap_eq' (a3b3_fieldMap_restrict p (homOfLE (U.basicOpen_le f))).symm
  have : IsLocalization.Away f Γ(Y, (U.basicOpen f).1) := U.2.isLocalization_basicOpen f
  exact a3b3_kaehlerConormalMap_isLocalizationAway f
end HodgeLean.Adapters
