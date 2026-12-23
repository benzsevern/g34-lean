/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: hironaka, https://github.com/resolutionorg/hironaka
Commit: 044d89c9455859446fc5e986667319f910e15f4b
File: Hironaka/Algebra/Smooth/StandardSmoothLift.lean
  Copyright (c) 2026 Resolution. All rights reserved.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Ported.Hironaka.Algebra.Smooth.StandardSmoothLift
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Smooth.Quotient
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

/-! # The local lift and the localized inclusion

Helper lemmas for the body of `map_inf_sq_le_mul_of_smooth` (α, `SmoothLiftOpen.lean`). Throughout `T'` is a ring
and `I` an ideal with `I ^ 2 = ⊥`.

- `exists_flat_lift_of_isStandardSmooth`: a standard smooth `T' ⧸ I`-algebra `S` is the reduction of a flat
  `T'`-algebra `B`, through a surjection `q : B → S` with kernel inside `I B`. The relations of a submersive
  presentation of `S` are lifted coefficientwise (`Algebra.StandardSmoothLift`, ported from the Hironaka
  project); the lifted Jacobian maps to a unit modulo the square-zero ideal `I B`, so it is a unit, `B` is
  standard smooth over `T'`, hence flat (Mathlib `Algebra.Smooth.flat`).
- `pow_mul_mem_of_flat_lift`: for a presentation `π : T'[x₁, …, xₙ] → B₀` (compatible with the structure maps,
  kernel `K`) and `g` with such a lift `B` of the localization `B₀[1/π g]`, every `u ∈ I P ∩ K²` has
  `gᵐ u ∈ I K` for some `m`. The images of the variables lift to `B`; Mathlib's
  `LinearMap.ker_inf_smul_top_eq_smul_of_flat` (for a surjection onto the flat `B`) then gives the inclusion
  after inverting `g`.
-/

noncomputable section

namespace HodgeLean.Foundations.Library.Families.SmoothLiftLocal

/-- A standard smooth algebra `S` over `T' ⧸ I` (`I ^ 2 = ⊥`) is the reduction of a flat `T'`-algebra `B`: there
is a surjection `q : B → S`, compatible with the structure maps, whose kernel lies in `I B`. -/
theorem exists_flat_lift_of_isStandardSmooth {T' : Type} [CommRing T'] (I : Ideal T')
    (hI : I ^ 2 = ⊥) (S : Type) [CommRing S] [Algebra (T' ⧸ I) S]
    [Algebra.IsStandardSmooth (T' ⧸ I) S] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra T' B) (q : B →+* S), Module.Flat T' B ∧
      Function.Surjective q ∧
      (∀ t : T', q (algebraMap T' B t) = algebraMap (T' ⧸ I) S (Ideal.Quotient.mk I t)) ∧
      RingHom.ker q ≤ I.map (algebraMap T' B) := by
  classical
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth (T' ⧸ I) S›.out
  have hφ : Function.Surjective (algebraMap T' (T' ⧸ I)) := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.mk_surjective
  have hv : ∀ r, MvPolynomial.map (algebraMap T' (T' ⧸ I))
      (Algebra.StandardSmoothLift.liftRelation hφ P r) = P.relation r :=
    Algebra.StandardSmoothLift.map_liftRelation hφ P
  -- the comparison map `q : T'[ι] ⧸ (F) → S`
  obtain ⟨q, hq⟩ : ∃ q : Algebra.StandardSmoothLift.LiftedQuot hφ P →+* S, ∀ p,
      q (Ideal.Quotient.mk _ p) =
        MvPolynomial.aeval P.val (MvPolynomial.map (algebraMap T' (T' ⧸ I)) p) := by
    have hle : Ideal.span (Set.range (Algebra.StandardSmoothLift.liftRelation hφ P)) ≤
        RingHom.ker ((MvPolynomial.aeval P.val).toRingHom.comp
          (MvPolynomial.map (algebraMap T' (T' ⧸ I)))) := by
      rw [Ideal.span_le]
      rintro _ ⟨r, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hv]
      exact P.aeval_val_relation r
    exact ⟨Ideal.Quotient.lift _ ((MvPolynomial.aeval P.val).toRingHom.comp
      (MvPolynomial.map (algebraMap T' (T' ⧸ I)))) (fun a ha => RingHom.mem_ker.mp (hle ha)),
      fun p => Ideal.Quotient.lift_mk _ _ _⟩
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨p, hp⟩ := MvPolynomial.map_surjective _ hφ (P.σ y)
    exact ⟨Ideal.Quotient.mk _ p, by rw [hq, hp, P.aeval_val_σ]⟩
  have hqT : ∀ t : T', q (algebraMap T' (Algebra.StandardSmoothLift.LiftedQuot hφ P) t) =
      algebraMap (T' ⧸ I) S (Ideal.Quotient.mk I t) := fun t => by
    rw [IsScalarTower.algebraMap_apply T' (MvPolynomial ι T')
        (Algebra.StandardSmoothLift.LiftedQuot hφ P), Ideal.Quotient.algebraMap_eq, hq,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C, MvPolynomial.aeval_C,
      Ideal.Quotient.algebraMap_eq]
  -- the kernel of `q` lies in `I B`
  have hker : RingHom.ker q ≤ I.map (algebraMap T' (Algebra.StandardSmoothLift.LiftedQuot hφ P)) := by
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : MvPolynomial.map (algebraMap T' (T' ⧸ I)) p ∈ Ideal.span (Set.range P.relation) := by
      rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker,
        ← hq]
      exact RingHom.mem_ker.mp hx
    have h2 : Ideal.span (Set.range P.relation) =
        (Ideal.span (Set.range (Algebra.StandardSmoothLift.liftRelation hφ P))).map
          (MvPolynomial.map (algebraMap T' (T' ⧸ I))) := by
      rw [Ideal.map_span, ← Set.range_comp]
      exact congrArg (fun s => Ideal.span (Set.range s)) (funext fun r => (hv r).symm)
    rw [h2] at h1
    obtain ⟨p', hp', hpp'⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (MvPolynomial.map_surjective _ hφ)).mp h1
    have h3 : p - p' ∈ I.map (algebraMap T' (MvPolynomial ι T')) := by
      have h4 : p - p' ∈ RingHom.ker (MvPolynomial.map (σ := ι) (algebraMap T' (T' ⧸ I))) := by
        rw [RingHom.mem_ker, map_sub, hpp', sub_self]
      rwa [MvPolynomial.ker_map, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker,
        ← MvPolynomial.algebraMap_eq] at h4
    have h5 : (Ideal.Quotient.mk _ p : Algebra.StandardSmoothLift.LiftedQuot hφ P) =
        Ideal.Quotient.mk _ (p - p') := by
      rw [Ideal.Quotient.eq, sub_sub_cancel]
      exact hp'
    rw [h5]
    have h6 : I.map (algebraMap T' (MvPolynomial ι T')) ≤
        (I.map (algebraMap T' (Algebra.StandardSmoothLift.LiftedQuot hφ P))).comap
          (Ideal.Quotient.mk _) := by
      rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]
      intro t ht
      exact Ideal.mem_map_of_mem _ ht
    exact h6 h3
  -- the lifted Jacobian maps to the Jacobian of `P`
  have hjac : q (Algebra.StandardSmoothLift.liftedJac hφ P) = P.jacobian := by
    have : Fintype σ := Fintype.ofFinite σ
    rw [show Algebra.StandardSmoothLift.liftedJac hφ P =
        (Algebra.StandardSmoothLift.liftedPre hφ P).jacobian from rfl,
      (Algebra.StandardSmoothLift.liftedPre hφ P).jacobian_eq_jacobiMatrix_det]
    change q (Ideal.Quotient.mk _ (Algebra.StandardSmoothLift.liftedPre hφ P).jacobiMatrix.det) = _
    rw [hq, P.jacobian_eq_jacobiMatrix_det, Algebra.Generators.algebraMap_apply]
    congr 1
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    rw [RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply, ← MvPolynomial.pderiv_map]
    change MvPolynomial.pderiv (P.map i) (MvPolynomial.map (algebraMap T' (T' ⧸ I))
      (Algebra.StandardSmoothLift.liftRelation hφ P j)) = MvPolynomial.pderiv (P.map i) (P.relation j)
    rw [hv]
  -- so the lifted Jacobian is a unit: `q` has square-zero kernel
  have hunit : IsUnit (Algebra.StandardSmoothLift.liftedJac hφ P) := by
    obtain ⟨y, hy⟩ := hqs (↑P.jacobian_isUnit.unit⁻¹ : S)
    have h1 : q (Algebra.StandardSmoothLift.liftedJac hφ P * y) = 1 := by
      rw [map_mul, hjac, hy, IsUnit.mul_val_inv]
    have h2 : Algebra.StandardSmoothLift.liftedJac hφ P * y - 1 ∈
        I.map (algebraMap T' (Algebra.StandardSmoothLift.LiftedQuot hφ P)) :=
      hker (by rw [RingHom.mem_ker, map_sub, h1, map_one, sub_self])
    have h3 : IsNilpotent (Algebra.StandardSmoothLift.liftedJac hφ P * y - 1) := by
      refine ⟨2, ?_⟩
      have h4 := Ideal.pow_mem_pow h2 2
      rwa [← Ideal.map_pow, hI, Ideal.map_bot, Ideal.mem_bot] at h4
    have h5 := h3.isUnit_one_add
    rw [add_sub_cancel] at h5
    exact isUnit_of_mul_isUnit_left h5
  -- `B` is standard smooth over `T'`, hence flat
  have : Algebra.IsStandardSmooth T' (Algebra.StandardSmoothLift.LiftedQuot hφ P) :=
    (Algebra.SubmersivePresentation.mk (Algebra.StandardSmoothLift.liftedPre hφ P)
      hunit).isStandardSmooth
  exact ⟨Algebra.StandardSmoothLift.LiftedQuot hφ P, inferInstance, inferInstance, q,
    inferInstance, hqs, hqT, hker⟩

/-- For a presentation `π : T'[x₁, …, xₙ] → B₀` of a `T' ⧸ I`-algebra (`I ^ 2 = ⊥`), compatible with the structure
maps, with kernel `K`, and an element `g` such that the localization `B₀[1/π g]` is the reduction of a flat
`T'`-algebra `B` (a surjection `q : B → B₀[1/π g]` with kernel inside `I B`): every `u ∈ I P ∩ K²` has
`gᵐ u ∈ I K` for some `m` (`P = T'[x₁, …, xₙ]`). -/
theorem pow_mul_mem_of_flat_lift {T' : Type} [CommRing T'] (I : Ideal T') (hI : I ^ 2 = ⊥)
    {n : ℕ} {B₀ : Type} [CommRing B₀] [Algebra (T' ⧸ I) B₀]
    (π : MvPolynomial (Fin n) T' →+* B₀) (hπ : Function.Surjective π)
    (hπT : ∀ t : T', π (algebraMap T' (MvPolynomial (Fin n) T') t) =
      algebraMap (T' ⧸ I) B₀ (Ideal.Quotient.mk I t))
    (g : MvPolynomial (Fin n) T') (B : Type) [CommRing B] [Algebra T' B] [Module.Flat T' B]
    (q : B →+* Localization.Away (π g)) (hq : Function.Surjective q)
    (hqT : ∀ t : T', q (algebraMap T' B t) =
      algebraMap (T' ⧸ I) (Localization.Away (π g)) (Ideal.Quotient.mk I t))
    (hqker : RingHom.ker q ≤ I.map (algebraMap T' B))
    {u : MvPolynomial (Fin n) T'}
    (hu : u ∈ I.map (algebraMap T' (MvPolynomial (Fin n) T')) ⊓ RingHom.ker π ^ 2) :
    ∃ m : ℕ, g ^ m * u ∈ I.map (algebraMap T' (MvPolynomial (Fin n) T')) * RingHom.ker π := by
  classical
  -- the map `ℓ : P[1/g] → B₀[1/π g]` induced by `π`: onto, with kernel `K P[1/g]`
  obtain ⟨ℓ, hℓs, hℓ⟩ : ∃ ℓ : Localization.Away g →+* Localization.Away (π g),
      Function.Surjective ℓ ∧ ∀ p, ℓ (algebraMap _ (Localization.Away g) p) =
        algebraMap B₀ (Localization.Away (π g)) (π p) := by
    refine ⟨IsLocalization.Away.map (Localization.Away g) (Localization.Away (π g)) π g,
      (IsLocalization.Away.map_surjective_iff (Localization.Away g) (Localization.Away (π g))
        π g).mpr fun a => ?_,
      fun p => by rw [IsLocalization.Away.map, IsLocalization.map_eq]⟩
    obtain ⟨b, rfl⟩ := hπ a
    exact ⟨b, 0, by rw [pow_zero, one_mul]⟩
  have hℓker : ∀ z, ℓ z = 0 → z ∈ (RingHom.ker π).map (algebraMap _ (Localization.Away g)) := by
    intro z hz
    obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hpz⟩ := IsLocalization.surj (Submonoid.powers g) z
    have hpz' : z * algebraMap _ (Localization.Away g) (g ^ m) =
        algebraMap _ (Localization.Away g) p := hpz
    have h1 : algebraMap B₀ (Localization.Away (π g)) (π p) = 0 := by
      rw [← hℓ, ← hpz', map_mul, hz, zero_mul]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (π g))
      (Localization.Away (π g)) (π p)).mp h1
    have h2 : g ^ k * p ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_mul, map_pow]
      exact hk
    have h3 : z * algebraMap _ (Localization.Away g) (g ^ (m + k)) ∈
        (RingHom.ker π).map (algebraMap _ (Localization.Away g)) := by
      rw [pow_add, map_mul, ← mul_assoc, hpz', ← map_mul, mul_comm p]
      exact Ideal.mem_map_of_mem _ h2
    exact (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units (Localization.Away g)
      (⟨g ^ (m + k), m + k, rfl⟩ : Submonoid.powers g))).mp h3
  -- lifts of the variables to `B`, and lifts of the elements of `B` to `P[1/g]`
  choose b hb using fun i : Fin n =>
    hq (algebraMap B₀ (Localization.Away (π g)) (π (MvPolynomial.X i)))
  choose c hc using fun y : B => hℓs (q y)
  -- `f : T'[x, B] → B` (onto) and `ε : T'[x, B] → P[1/g]`
  obtain ⟨f, hfX, hfY⟩ : ∃ f : MvPolynomial (Fin n ⊕ B) T' →ₐ[T'] B,
      (∀ i, f (MvPolynomial.X (Sum.inl i)) = b i) ∧ ∀ y, f (MvPolynomial.X (Sum.inr y)) = y :=
    ⟨MvPolynomial.aeval (Sum.elim b id), fun i => by rw [MvPolynomial.aeval_X, Sum.elim_inl],
      fun y => by rw [MvPolynomial.aeval_X, Sum.elim_inr, id_eq]⟩
  obtain ⟨ε, hεX, hεY⟩ : ∃ ε : MvPolynomial (Fin n ⊕ B) T' →ₐ[T'] Localization.Away g,
      (∀ i, ε (MvPolynomial.X (Sum.inl i)) =
        algebraMap (MvPolynomial (Fin n) T') (Localization.Away g) (MvPolynomial.X i)) ∧
        ∀ y, ε (MvPolynomial.X (Sum.inr y)) = c y :=
    ⟨MvPolynomial.aeval (Sum.elim (fun i =>
        algebraMap (MvPolynomial (Fin n) T') (Localization.Away g) (MvPolynomial.X i)) c),
      fun i => by rw [MvPolynomial.aeval_X, Sum.elim_inl],
      fun y => by rw [MvPolynomial.aeval_X, Sum.elim_inr]⟩
  have hf : Function.Surjective f := fun y => ⟨MvPolynomial.X (Sum.inr y), hfY y⟩
  have hεθ : ∀ p, ε (MvPolynomial.rename Sum.inl p) = algebraMap _ (Localization.Away g) p := by
    have h : ε.comp (MvPolynomial.rename Sum.inl) =
        IsScalarTower.toAlgHom T' (MvPolynomial (Fin n) T') (Localization.Away g) :=
      MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, MvPolynomial.rename_X, hεX, IsScalarTower.toAlgHom_apply]
    intro p
    have h' := AlgHom.congr_fun h p
    rwa [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply] at h'
  have hℓε : ∀ w, ℓ (ε w) = q (f w) := by
    have h : ℓ.comp (ε : MvPolynomial (Fin n ⊕ B) T' →+* Localization.Away g) =
        q.comp (f : MvPolynomial (Fin n ⊕ B) T' →+* B) := by
      refine MvPolynomial.ringHom_ext (fun t => ?_) (fun j => ?_)
      · show ℓ (ε (MvPolynomial.C t)) = q (f (MvPolynomial.C t))
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, hqT,
          IsScalarTower.algebraMap_apply T' (MvPolynomial (Fin n) T') (Localization.Away g), hℓ,
          hπT]
        exact (IsScalarTower.algebraMap_apply _ _ _ _).symm
      · rcases j with i | y
        · show ℓ (ε (MvPolynomial.X (Sum.inl i))) = q (f (MvPolynomial.X (Sum.inl i)))
          rw [hεX, hfX, hb, hℓ]
        · show ℓ (ε (MvPolynomial.X (Sum.inr y))) = q (f (MvPolynomial.X (Sum.inr y)))
          rw [hεY, hfY, hc]
    exact fun w => RingHom.congr_fun h w
  have hqψ : ∀ p, q (f (MvPolynomial.rename Sum.inl p)) =
      algebraMap B₀ (Localization.Away (π g)) (π p) := fun p => by
    rw [← hℓε, hεθ, hℓ]
  -- `u` maps to `0` in `B`: `K` maps into the square-zero ideal `I B`
  have hu0 : f (MvPolynomial.rename Sum.inl u) = 0 := by
    let φ : MvPolynomial (Fin n) T' →+* B := (f.comp (MvPolynomial.rename Sum.inl)).toRingHom
    have hle : (RingHom.ker π).map φ ≤ I.map (algebraMap T' B) := by
      rw [Ideal.map_le_iff_le_comap]
      intro k hk
      rw [Ideal.mem_comap]
      apply hqker
      have h := hqψ k
      rw [RingHom.mem_ker.mp hk, map_zero] at h
      exact h
    have h1 : φ u ∈ (RingHom.ker π ^ 2).map φ := Ideal.mem_map_of_mem φ (Submodule.mem_inf.mp hu).2
    rw [Ideal.map_pow] at h1
    have h2 := Ideal.pow_right_mono hle 2 h1
    rw [← Ideal.map_pow, hI, Ideal.map_bot, Ideal.mem_bot] at h2
    exact h2
  -- flatness of `B`: the image of `u` in `T'[x, B]` lies in `I • ker f`
  have hθu : MvPolynomial.rename Sum.inl u ∈ I • LinearMap.ker f.toLinearMap := by
    rw [← LinearMap.ker_inf_smul_top_eq_smul_of_flat I f.toLinearMap hf]
    refine Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr hu0, ?_⟩
    rw [Ideal.smul_top_eq_map]
    have hle : I.map (algebraMap T' (MvPolynomial (Fin n) T')) ≤
        (I.map (algebraMap T' (MvPolynomial (Fin n ⊕ B) T'))).comap
          (MvPolynomial.rename Sum.inl) :=
      Ideal.map_le_iff_le_comap.mpr fun t ht => by
        rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes]
        exact Ideal.mem_map_of_mem _ ht
    exact hle (Submodule.mem_inf.mp hu).1
  -- push `I • ker f` to `P[1/g]`
  have hε : ∀ z ∈ I • LinearMap.ker f.toLinearMap,
      ε z ∈ (I.map (algebraMap T' (MvPolynomial (Fin n) T')) * RingHom.ker π).map
        (algebraMap _ (Localization.Away g)) := by
    intro z hz
    induction hz using Submodule.smul_induction_on' with
    | smul t ht w hw =>
      have hw' : f w = 0 := LinearMap.mem_ker.mp hw
      rw [map_smul, Algebra.smul_def,
        IsScalarTower.algebraMap_apply T' (MvPolynomial (Fin n) T') (Localization.Away g),
        Ideal.map_mul]
      refine Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ht)) (hℓker _ ?_)
      rw [hℓε, hw', map_zero]
    | add y _ z _ hy hz =>
      rw [map_add]
      exact add_mem hy hz
  have h5 := hε _ hθu
  rw [hεθ] at h5
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers g) (Localization.Away g) _ u).mp h5
  exact ⟨m, hm⟩

end HodgeLean.Foundations.Library.Families.SmoothLiftLocal

end
