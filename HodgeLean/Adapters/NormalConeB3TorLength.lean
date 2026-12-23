module

public import HodgeLean.Adapters.NormalConeB3TorAlg
public import HodgeLean.Adapters.NormalConeB3Stalk
public import HodgeLean.Adapters.NormalConeB3Comap
public import HodgeLean.Adapters.NormalConeB3TangentIso

@[expose] public section

/-! # Diagonal cone coefficient: the diagonal `Tor` lengths

The local ring of `Y ×ₖ Y` at `δ(z)` is the localization of `Γ(U) ⊗ₖ Γ(U)` at `μ⁻¹ 𝔭_z` for an
affine open `U ∋ z`, the stalks of the product and diagonal ideals are the extensions of
`𝔭_u ⊗ 1 + 1 ⊗ 𝔭_v` and `ker μ`, and the lengths of their `Tor` modules are those of
`Tor^{𝒪_{Y,z}}(𝒪/𝔭_u, 𝒪/𝔭_v)` (`a3b3_length_tor_diag`).
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry TensorProduct

universe u

/-- A localization at a prime, viewed over a ring isomorphic to the base, is the localization at
the pulled-back prime.
Source: Mathlib, `IsLocalization.isLocalization_of_base_ringEquiv`. -/
theorem a3b3_isLocalization_atPrime_comap {R P S : Type*} [CommRing R] [CommRing P] [CommRing S]
    [Algebra P S] (Q : Ideal P) [Q.IsPrime] [IsLocalization.AtPrime S Q] (e : R ≃+* P) :
    letI := ((algebraMap P S).comp e.toRingHom).toAlgebra
    IsLocalization.AtPrime S (Q.comap e.toRingHom) := by
  let := ((algebraMap P S).comp e.toRingHom).toAlgebra
  have h := IsLocalization.isLocalization_of_base_ringEquiv Q.primeCompl S e.symm
  have hM : Q.primeCompl.map e.symm = (Q.comap e.toRingHom).primeCompl := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change e (e.symm y) ∉ Q
      rw [RingEquiv.apply_symm_apply]
      exact hy
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
  rw [hM] at h
  exact h


/-- The diagonal `Tor` lengths: over the local ring `B` of `Y ×ₖ Y` at `δ(z)`, the length of
`Tor_i^B(B/𝔞, B/𝔡)` is the length over `𝒪_{Y,z}` of `Tor_i(𝒪/𝔭_u, 𝒪/𝔭_v)`.
Source: Serre, *Algèbre locale, multiplicités*, Chapitre V, B.3; theorems `a3b3_length_tor_diag`,
`a3b3_stalkIdeal_eq`, `a3b3_comap_ideal` and `a3b3_diagonalIdeal_prodOpen`. -/
theorem a3b3_diagonalTor_length_of {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated p] (u v z : Y) (i : ℕ) :
    Module.length (a3b3_diagonalStalk p z)
        (((Tor (ModuleCat.{u} (a3b3_diagonalStalk p z)) i).obj
          (a3b3_productStalkQuot p u v z)).obj (a3b3_diagonalStalkQuot p z)) =
      Module.length (Y.presheaf.stalk z) (a3i_torModule Y z u v i) := by
  obtain ⟨_, ⟨V, hV₀, rfl⟩, hzV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have hV : IsAffineOpen V := hV₀
  let U : Y.affineOpens := ⟨V, hV⟩
  let := (a3b2_fieldMap k Y p U.1).toAlgebra
  let W := a3b3_prodOpen p U
  have hle : U.1 ≤ pullback.diagonal p ⁻¹ᵁ W.1 := (a3b3_prodOpen_preimage p U).ge
  have hδ : pullback.diagonal p z ∈ W.1 := hle hzV
  let φe := RingEquiv.ofBijective _ (a3b3_prodMap_bijective p U)
  -- the local ring of the product at `δ(z)`
  let : Algebra Γ((pullback p p : Scheme.{u}), W.1) (a3b3_diagonalStalk p z) :=
    ((pullback p p : Scheme.{u}).presheaf.germ W.1 _ hδ).hom.toAlgebra
  have : IsLocalization.AtPrime (a3b3_diagonalStalk p z)
      (W.2.primeIdealOf ⟨pullback.diagonal p z, hδ⟩).asIdeal :=
    W.2.isLocalization_stalk ⟨pullback.diagonal p z, hδ⟩
  let : Algebra (Γ(Y, U.1) ⊗[k] Γ(Y, U.1)) (a3b3_diagonalStalk p z) :=
    ((algebraMap Γ((pullback p p : Scheme.{u}), W.1) (a3b3_diagonalStalk p z)).comp
      φe.toRingHom).toAlgebra
  have hlocT := a3b3_isLocalization_atPrime_comap (S := a3b3_diagonalStalk p z)
    (W.2.primeIdealOf ⟨pullback.diagonal p z, hδ⟩).asIdeal φe
  set Pz := (hV.primeIdealOf ⟨z, hzV⟩).asIdeal
  have hQ : (W.2.primeIdealOf ⟨pullback.diagonal p z, hδ⟩).asIdeal.comap φe.toRingHom =
      a3b3_dM k Γ(Y, U.1) Pz := by
    have h1 := congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE (f := pullback.diagonal p) W.1 W.2 V hV hle hzV)
    rw [← h1]
    change Ideal.comap φe.toRingHom (Ideal.comap _ Pz) = _
    rw [Ideal.comap_comap]
    congr 1
    exact a3b3_diagonal_appLE_tangentToProduct p U.1 W.1 rfl hle
  have hsub : (Ideal.comap φe.toRingHom
      (W.2.primeIdealOf ⟨pullback.diagonal p z, hδ⟩).asIdeal).primeCompl =
      (a3b3_dM k Γ(Y, U.1) Pz).primeCompl := by
    ext x
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hQ]
  have : IsLocalization.AtPrime (a3b3_diagonalStalk p z) (a3b3_dM k Γ(Y, U.1) Pz) := by
    unfold IsLocalization.AtPrime
    rw [← hsub]
    exact hlocT
  clear hlocT hsub hQ
  -- the local ring of `Y` at `z`
  let : Algebra Γ(Y, U.1) (Y.presheaf.stalk z) := (Y.presheaf.germ U.1 z hzV).hom.toAlgebra
  have : IsLocalization.AtPrime (Y.presheaf.stalk z) Pz := hV.isLocalization_stalk ⟨z, hzV⟩
  set pu := (ccm3_primeIdeal Y u).ideal U
  set pv := (ccm3_primeIdeal Y v).ideal U
  have hu : a3i_stalkIdeal Y z u = pu.map (algebraMap Γ(Y, U.1) (Y.presheaf.stalk z)) := by
    rw [a3b3_a3i_stalkIdeal_eq, a3b3_stalkIdeal_eq _ U hzV]
    rfl
  have hv : a3i_stalkIdeal Y z v = pv.map (algebraMap Γ(Y, U.1) (Y.presheaf.stalk z)) := by
    rw [a3b3_a3i_stalkIdeal_eq, a3b3_stalkIdeal_eq _ U hzV]
    rfl
  -- the stalks of the diagonal and product ideals
  have h𝔡 : a3b3_stalkIdeal (a3b3_diagonalIdeal p) (pullback.diagonal p z) =
      (RingHom.ker (a3d_mu k Γ(Y, U.1))).map
        (algebraMap (Γ(Y, U.1) ⊗[k] Γ(Y, U.1)) (a3b3_diagonalStalk p z)) := by
    rw [a3b3_stalkIdeal_eq _ W hδ, a3b3_diagonalIdeal_prodOpen p U, Ideal.map_map]
    rfl
  have ef : ((pullback.fst p p).appLE U.1 W.1 (a3b3_prodOpen_le_fst p U)).hom =
      (a3b3_prodMap p U).comp (algebraMap Γ(Y, U.1) (Γ(Y, U.1) ⊗[k] Γ(Y, U.1))) := by
    ext a
    rw [RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, a3b3_prodMap_tmul, map_one, mul_one]
  have es : ((pullback.snd p p).appLE U.1 W.1 (a3b3_prodOpen_le_snd p U)).hom =
      (a3b3_prodMap p U).comp (a3d_inr k Γ(Y, U.1)) := by
    ext a
    rw [RingHom.comp_apply]
    change _ = a3b3_prodMap p U (1 ⊗ₜ[k] a)
    rw [a3b3_prodMap_tmul, map_one, one_mul]
  have h𝔞 : a3b3_stalkIdeal (a3b3_productIdeal p u v) (pullback.diagonal p z) =
      (a3b3_prodIdeal0 k Γ(Y, U.1) pu pv).map
        (algebraMap (Γ(Y, U.1) ⊗[k] Γ(Y, U.1)) (a3b3_diagonalStalk p z)) := by
    rw [a3b3_stalkIdeal_eq _ W hδ]
    have e1 : (a3b3_productIdeal p u v).ideal W =
        ((ccm3_primeIdeal Y u).comap (pullback.fst p p)).ideal W ⊔
          ((ccm3_primeIdeal Y v).comap (pullback.snd p p)).ideal W := rfl
    rw [e1, a3b3_comap_ideal (pullback.fst p p) _ U W (a3b3_prodOpen_le_fst p U),
      a3b3_comap_ideal (pullback.snd p p) _ U W (a3b3_prodOpen_le_snd p U), ef, es,
      ← Ideal.map_map, ← Ideal.map_map, ← Ideal.map_sup, Ideal.map_map]
    rfl
  unfold a3i_torModule
  rw [hu, hv]
  change Module.length (a3b3_diagonalStalk p z) (((Tor (ModuleCat.{u} (a3b3_diagonalStalk p z)) i).obj
      (ModuleCat.of _ (a3b3_diagonalStalk p z ⧸
        a3b3_stalkIdeal (a3b3_productIdeal p u v) (pullback.diagonal p z)))).obj
      (ModuleCat.of _ (a3b3_diagonalStalk p z ⧸
        a3b3_stalkIdeal (a3b3_diagonalIdeal p) (pullback.diagonal p z)))) = _
  rw [h𝔞, h𝔡]
  exact a3b3_length_tor_diag k Γ(Y, U.1) Pz pu pv (a3b3_diagonalStalk p z) (Y.presheaf.stalk z) i

end HodgeLean.Adapters
