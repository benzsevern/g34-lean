module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Derivation.ToSquareZero
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Smooth.Fiber

/-! # The Artinian lifting criterion at a closed point

Let `f : X ⟶ Spec ℂ` be locally of finite presentation and `x` a closed point of `X`. If every `ℂ`-point of `X`
at `x` with values in an Artinian local `ℂ`-algebra `T` lifts along every small surjection `T' → T` (`T'`
Artinian local with residue field `ℂ`, `ker · 𝔪 = 0`), then the stalk map of `f` at `x` is formally smooth:
`formallySmooth_stalkMap_of_forall_small_lift`. Its statement is that of
`formallySmooth_stalkMap_of_forall_small_lift_target`, unfolded, with `[Nontrivial T]` in the small-lift binders.
`ThetaModuliSmooth.formallySmooth_stalkMap_of_forall_small_lift_aux` is this theorem.

The proof has three parts.
1. Algebra (`formallySmooth_of_forall_mem_sup_pow`, `mem_of_lift_of_sq_eq_bot`,
   `mem_mul_of_forall_mem_sup_pow`): for a presentation `P → S` of the local ring `S` with `P`
   Noetherian local and formally smooth with finite free `Ω[P⁄ℂ]`, Mathlib's Jacobian criterion
   reduces formal smoothness of `S` to: `f ∈ I` with `df ∈ 𝔪 Ω` lies in `𝔪 I`. A lift
   `S → P ⧸ (𝔪 I + 𝔪ⁿ⁺¹)` of `S → S ⧸ 𝔪ⁿ` differs from the projection by a derivation into a
   square-zero ideal killed by `𝔪`; it kills `df`, so `f ∈ 𝔪 I + 𝔪ⁿ⁺¹` for all `n`, and Krull's
   intersection theorem gives `f ∈ 𝔪 I`.
2. Presentation (`formallySmooth_of_hasSmallLifts`): a local ring essentially of finite type over
   `ℂ` is a quotient of a localized polynomial ring, as in Mathlib's
   `Algebra.FormallySmooth.of_formallySmooth_residueField_tensor`.
3. Schemes (`hasSmallLifts_stalk`, `bijective_algebraMap_residueField_stalk`,
   `formallySmooth_stalkMap_of_formallySmooth`): `Spec T ⟶ X` at `x` for local `T` are local maps
   out of the stalk (`Scheme.stalkClosedPointTo`, `Scheme.fromSpecStalk`), and the residue field
   at a closed point is `ℂ` (`residueFieldIsoBase`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing TensorProduct

namespace HodgeLean.Foundations.Library.Families.ArtinianLiftingCriterion

/-! ### Part 1: the algebraic lifting argument -/

section Core

variable {P S : Type*} [CommRing P] [CommRing S] [Algebra ℂ P] [Algebra ℂ S] [Algebra P S]
  [IsScalarTower ℂ P S] [IsLocalRing P] [IsLocalRing S]

omit [Algebra ℂ P] in
/-- `(I + 𝔪ⁿ)² ⊆ 𝔪 I + 𝔪ⁿ⁺¹` for an ideal `I ⊆ 𝔪` and `n ≥ 1`.
Source: Sernesi, *Deformations of Algebraic Schemes*, Grundlehren 334 (2006), proof of Prop. 2.2.5(i)
(citation not checked against the text). -/
theorem sup_pow_sq_le {I : Ideal P} (hI : I ≤ maximalIdeal P) {n : ℕ} (hn : 0 < n) :
    (I ⊔ maximalIdeal P ^ n) ^ 2 ≤ maximalIdeal P * I ⊔ maximalIdeal P ^ (n + 1) := by
  rw [sq, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
  · exact le_sup_of_le_left (Ideal.mul_mono_left hI)
  · exact le_sup_of_le_left ((Ideal.mul_mono_right (Ideal.pow_le_self hn.ne')).trans
      (mul_comm I (maximalIdeal P)).le)
  · exact le_sup_of_le_left (Ideal.mul_mono_left (Ideal.pow_le_self hn.ne'))
  · rw [← pow_add]
    exact le_sup_of_le_right (Ideal.pow_le_pow_right (by omega))

omit [IsLocalRing S] in
/-- The lifting step: a lift `g : S → P ⧸ K` of `P → S` modulo a square-zero ideal `J` killed by
`𝔪` differs from the projection by a derivation into `J`; that derivation kills `f` when `df ∈ 𝔪 Ω`,
so `f ∈ K` whenever `f ↦ 0` in `S`.
Source: Sernesi, *Deformations of Algebraic Schemes*, Grundlehren 334 (2006), proof of Prop. 2.2.5(i)
and Thm. C.4 (citation not checked against the text); Mathlib `derivationToSquareZeroOfLift`. -/
theorem mem_of_lift_of_sq_eq_bot {K : Ideal P} {J : Ideal (P ⧸ K)} (hJ2 : J ^ 2 = ⊥)
    (hkill : ∀ a ∈ maximalIdeal P, ∀ j ∈ J, Ideal.Quotient.mk K a * j = 0)
    (g : S →ₐ[ℂ] P ⧸ K) (hg : ∀ p : P, g (algebraMap P S p) - Ideal.Quotient.mk K p ∈ J)
    {f : P} (hf : algebraMap P S f = 0)
    (hdf : KaehlerDifferential.D ℂ P f ∈ maximalIdeal P • (⊤ : Submodule P Ω[P⁄ℂ])) :
    f ∈ K := by
  let f₁ : P →ₐ[ℂ] P ⧸ K := g.comp (IsScalarTower.toAlgHom ℂ P S)
  have e : (Ideal.Quotient.mkₐ ℂ J).comp f₁ = IsScalarTower.toAlgHom ℂ P ((P ⧸ K) ⧸ J) := by
    refine AlgHom.ext fun p => ?_
    change Ideal.Quotient.mk J (g (algebraMap P S p)) =
      Ideal.Quotient.mk J (Ideal.Quotient.mk K p)
    rw [Ideal.Quotient.eq]
    exact hg p
  let D : Derivation ℂ P J := derivationToSquareZeroOfLift J hJ2 f₁ e
  have hzero : D.liftKaehlerDifferential (KaehlerDifferential.D ℂ P f) = 0 := by
    refine Submodule.smul_induction_on (p := fun ω => D.liftKaehlerDifferential ω = 0) hdf ?_ ?_
    · intro a ha ω _
      rw [map_smul]
      refine Subtype.ext ?_
      rw [Submodule.coe_smul_of_tower, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
      exact hkill a ha _ (D.liftKaehlerDifferential ω).2
    · intro ω₁ ω₂ h₁ h₂
      rw [map_add, h₁, h₂, add_zero]
  rw [Derivation.liftKaehlerDifferential_comp_D] at hzero
  have h0 : f₁ f - algebraMap P (P ⧸ K) f = 0 := by
    rw [← derivationToSquareZeroOfLift_apply J hJ2 f₁ e f]
    exact congrArg Subtype.val hzero
  have hf1 : f₁ f = 0 := by
    change g (algebraMap P S f) = 0
    rw [hf, map_zero]
  rwa [hf1, zero_sub, neg_eq_zero, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem] at h0

omit [Algebra ℂ P] in
/-- Krull's intersection theorem in the form used here: `⋂ₙ (𝔪 I + 𝔪ⁿ⁺¹) = 𝔪 I` in a Noetherian local
ring. Source: Sernesi, *Deformations of Algebraic Schemes*, Grundlehren 334 (2006), Thm. C.4
(citation not checked against the text); Mathlib `Ideal.iInf_pow_smul_eq_bot_of_isLocalRing`. -/
theorem mem_mul_of_forall_mem_sup_pow [IsNoetherianRing P] {I : Ideal P} {f : P}
    (h : ∀ n : ℕ, 0 < n → f ∈ maximalIdeal P * I ⊔ maximalIdeal P ^ (n + 1)) :
    f ∈ maximalIdeal P * I := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal P)
    (M := P ⧸ (maximalIdeal P * I)) (show (maximalIdeal P).IsMaximal from inferInstance).ne_top
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mem_bot P, ← hK, Submodule.mem_iInf]
  intro i
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h (i + 1) i.succ_pos)
  rw [← hab, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr ha, zero_add]
  have hb' : b ∈ maximalIdeal P ^ i := Ideal.pow_le_pow_right (by omega) hb
  have hmk : (Submodule.Quotient.mk b : P ⧸ (maximalIdeal P * I)) =
      b • Submodule.Quotient.mk (1 : P) := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [hmk]
  exact Submodule.smul_mem_smul hb' Submodule.mem_top

/-- The Jacobian criterion step: for a presentation `P → S` with `P` Noetherian local, formally smooth
over `ℂ`, with `Ω[P⁄ℂ]` finite free, `S` is formally smooth once every `f ∈ I` with `df ∈ 𝔪 Ω` lies in
`𝔪 I + 𝔪ⁿ⁺¹` for all `n ≥ 1`. Source: Sernesi, *Deformations of Algebraic Schemes*, Grundlehren 334
(2006), Thm. C.4 and Prop. C.6 (citation not checked against the text); Mathlib
`Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField`. -/
theorem formallySmooth_of_forall_mem_sup_pow [IsNoetherianRing P] [Algebra.FormallySmooth ℂ P]
    [Module.Free P Ω[P⁄ℂ]] [Module.Finite P Ω[P⁄ℂ]] (hsurj : Function.Surjective (algebraMap P S))
    (hstep : ∀ n : ℕ, 0 < n → ∀ f : P, algebraMap P S f = 0 →
      KaehlerDifferential.D ℂ P f ∈ maximalIdeal P • (⊤ : Submodule P Ω[P⁄ℂ]) →
      f ∈ maximalIdeal P * RingHom.ker (algebraMap P S) ⊔ maximalIdeal P ^ (n + 1)) :
    Algebra.FormallySmooth ℂ S := by
  rw [Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField P hsurj
    (Ideal.fg_of_isNoetherianRing _)]
  have hsurjk : Function.Surjective (algebraMap P (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq P S (ResidueField S), ResidueField.algebraMap_eq]
    exact residue_surjective.comp hsurj
  let f₀ : P →ₐ[P] ResidueField S := Algebra.ofId P (ResidueField S)
  have hf₀ : Function.Surjective f₀ := hsurjk
  have hker : RingHom.ker f₀ = maximalIdeal P :=
    ker_eq_maximalIdeal (f₀ : P →+* ResidueField S) hf₀
  let e' : ResidueField S ≃ₗ[P] P ⧸ RingHom.ker f₀ :=
    (Ideal.quotientKerAlgEquivOfSurjective hf₀).symm.toLinearEquiv
  -- `1 ⊗ ω = 0` in `κ ⊗ Ω` forces `ω ∈ 𝔪 Ω`.
  have ha : ∀ ω : Ω[P⁄ℂ], (1 : ResidueField S) ⊗ₜ[P] ω = 0 →
      ω ∈ maximalIdeal P • (⊤ : Submodule P Ω[P⁄ℂ]) := by
    intro ω hω
    have h1 : TensorProduct.quotTensorEquivQuotSMul Ω[P⁄ℂ] (RingHom.ker f₀)
        ((1 : P ⧸ RingHom.ker f₀) ⊗ₜ[P] ω) = 0 := by
      have h2 : (1 : P ⧸ RingHom.ker f₀) ⊗ₜ[P] ω =
          TensorProduct.congr e' (LinearEquiv.refl P Ω[P⁄ℂ]) ((1 : ResidueField S) ⊗ₜ[P] ω) := by
        rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, AlgEquiv.toLinearEquiv_apply,
          map_one]
      rw [h2, hω, map_zero, map_zero]
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero,
      hker] at h1
    exact h1
  -- `y ∈ 𝔪 I` forces `1 ⊗ y = 0` in `κ ⊗ I`.
  have hb : ∀ y : RingHom.ker (algebraMap P S),
      (y : P) ∈ maximalIdeal P * RingHom.ker (algebraMap P S) →
        (1 : ResidueField S) ⊗ₜ[P] y = 0 := by
    intro y hy
    have hy' : y ∈ maximalIdeal P • (⊤ : Submodule P (RingHom.ker (algebraMap P S))) := by
      rw [Submodule.mem_smul_top_iff]
      exact hy
    refine Submodule.smul_induction_on (p := fun z => (1 : ResidueField S) ⊗ₜ[P] z = 0) hy' ?_ ?_
    · intro a ha z _
      have hza : algebraMap P (ResidueField S) a = 0 :=
        RingHom.mem_ker.mp (show a ∈ RingHom.ker f₀ by rw [hker]; exact ha)
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hza, TensorProduct.zero_tmul]
    · intro z₁ z₂ h₁ h₂
      rw [TensorProduct.tmul_add, h₁, h₂, add_zero]
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨y, rfl⟩ := TensorProduct.mk_surjective P (RingHom.ker (algebraMap P S))
    (ResidueField S) hsurjk v
  rw [TensorProduct.mk_apply] at hv ⊢
  rw [KaehlerDifferential.cotangentComplexBaseChange_tmul, one_smul,
    KaehlerDifferential.kerToTensor_apply] at hv
  refine hb y (mem_mul_of_forall_mem_sup_pow fun n hn => ?_)
  exact hstep n hn y (RingHom.mem_ker.mp y.2) (ha _ hv)

/-- A surjective `ℂ`-algebra map of local rings identifies the residue fields: the residue field of
the source is `ℂ` exactly when the residue field of the target is.
Source: Sernesi, *Deformations of Algebraic Schemes*, Grundlehren 334 (2006), §2.2 (local Artinian
`ℂ`-algebras with residue field `ℂ`; citation not checked against the text). -/
theorem algebraMap_residueField_apply {R : Type*} [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    (c : ℂ) : algebraMap ℂ (ResidueField R) c = residue R (algebraMap ℂ R c) := by
  rw [IsScalarTower.algebraMap_apply ℂ R (ResidueField R), ResidueField.algebraMap_eq]

/-- A surjective `ℂ`-algebra map of local rings identifies the residue fields over `ℂ`. Source:
Sernesi, *Deformations of Algebraic Schemes*, Grundlehren 334 (2006), §2.2 (citation not checked
against the text). -/
theorem bijective_algebraMap_residueField_iff {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra ℂ A] [Algebra ℂ B] (φ : A →ₐ[ℂ] B)
    (hφ : Function.Surjective φ) :
    Function.Bijective (algebraMap ℂ (ResidueField A)) ↔
      Function.Bijective (algebraMap ℂ (ResidueField B)) := by
  have := IsLocalHom.of_surjective (φ : A →+* B) hφ
  have hm : ∀ a : A, a ∈ maximalIdeal A ↔ φ a ∈ maximalIdeal B := fun a => by
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
    exact ⟨fun h hu => h (isUnit_of_map_unit (φ : A →+* B) a hu), fun h hu => h (hu.map φ)⟩
  refine ⟨fun h => ⟨(algebraMap ℂ _).injective, fun r => ?_⟩,
    fun h => ⟨(algebraMap ℂ _).injective, fun r => ?_⟩⟩
  · obtain ⟨b, rfl⟩ := residue_surjective r
    obtain ⟨a, rfl⟩ := hφ b
    obtain ⟨c, hc⟩ := h.2 (residue A a)
    refine ⟨c, ?_⟩
    rw [algebraMap_residueField_apply] at hc ⊢
    have h1 : algebraMap ℂ A c - a ∈ maximalIdeal A := by
      rw [← residue_eq_zero_iff, map_sub, hc, sub_self]
    have h2 := (hm _).mp h1
    rw [map_sub, AlgHom.commutes] at h2
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact h2
  · obtain ⟨a, rfl⟩ := residue_surjective r
    obtain ⟨c, hc⟩ := h.2 (residue B (φ a))
    refine ⟨c, ?_⟩
    rw [algebraMap_residueField_apply] at hc ⊢
    have h1 : algebraMap ℂ B c - φ a ∈ maximalIdeal B := by
      rw [← residue_eq_zero_iff, map_sub, hc, sub_self]
    rw [← AlgHom.commutes φ c, ← map_sub, ← hm] at h1
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact h1

end Core

/-! ### Part 2: small lifts and the presentation -/

/-- Lifting of `ℂ`-algebra maps out of `S` along small surjections `T' → T` of Artinian local
`ℂ`-algebras with residue field `ℂ` (the algebraic form of the hypothesis of S1-L2, for surjective
maps onto a nonzero `T`).
Source: Sernesi, *Deformations of Algebraic Schemes*, Grundlehren 334 (2006), §2.2, Prop. 2.2.5(i)
(citation not checked against the text). -/
def HasSmallLifts (S : Type*) [CommRing S] [Algebra ℂ S] : Prop :=
  ∀ (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
    [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T), Function.Surjective π →
    Function.Bijective (algebraMap ℂ (ResidueField T')) →
    RingHom.ker π * maximalIdeal T' = ⊥ → Nontrivial T →
    ∀ g : S →ₐ[ℂ] T, Function.Surjective g → ∃ g' : S →ₐ[ℂ] T', π.comp g' = g

/-- From small lifts to the lifting step: for a presentation `P → S` with `P` Noetherian local and
residue field `ℂ` on `S`, every `f ↦ 0` with `df ∈ 𝔪 Ω` lies in `𝔪 I + 𝔪ⁿ⁺¹`, using the small
surjection `P ⧸ (𝔪 I + 𝔪ⁿ⁺¹) → S ⧸ 𝔪ⁿ`.
Source: Sernesi, *Deformations of Algebraic Schemes*, Grundlehren 334 (2006), proof of Prop. 2.2.5(i)
(citation not checked against the text). -/
theorem mem_sup_pow_of_hasSmallLifts {P S : Type} [CommRing P] [CommRing S] [Algebra ℂ P]
    [Algebra ℂ S] [Algebra P S] [IsScalarTower ℂ P S] [IsLocalRing P] [IsLocalRing S]
    [IsNoetherianRing P] (hsurj : Function.Surjective (algebraMap P S))
    (hres : Function.Bijective (algebraMap ℂ (ResidueField S))) (hS : HasSmallLifts S)
    {n : ℕ} (hn : 0 < n) {f : P} (hf : algebraMap P S f = 0)
    (hdf : KaehlerDifferential.D ℂ P f ∈ maximalIdeal P • (⊤ : Submodule P Ω[P⁄ℂ])) :
    f ∈ maximalIdeal P * RingHom.ker (algebraMap P S) ⊔ maximalIdeal P ^ (n + 1) := by
  obtain ⟨I, hIdef⟩ : ∃ I, I = RingHom.ker (algebraMap P S) := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = maximalIdeal P * I ⊔ maximalIdeal P ^ (n + 1) := ⟨_, rfl⟩
  rw [← hIdef, ← hKdef]
  have hmP : (maximalIdeal P).IsMaximal := inferInstance
  have hmS : (maximalIdeal S).IsMaximal := inferInstance
  have hI : I ≤ maximalIdeal P := hIdef ▸ le_maximalIdeal (RingHom.ker_ne_top _)
  have hKm : K ≤ maximalIdeal P :=
    hKdef ▸ sup_le Ideal.mul_le_left (Ideal.pow_le_self n.succ_ne_zero)
  have : Nontrivial (P ⧸ K) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top hmP.ne_top hKm)
  have : IsLocalRing (P ⧸ K) :=
    .of_surjective' (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
  have hmK : maximalIdeal (P ⧸ K) = (maximalIdeal P).map (Ideal.Quotient.mk K) :=
    (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have : IsArtinianRing (P ⧸ K) := by
    rw [isArtinianRing_iff_isNilpotent_maximalIdeal]
    refine ⟨n + 1, ?_⟩
    rw [hmK, ← Ideal.map_pow, Ideal.zero_eq_bot]
    exact (Ideal.map_eq_bot_iff_le_ker _).mpr
      ((le_sup_right.trans hKdef.ge).trans (Ideal.mk_ker (I := K)).ge)
  -- the target `T = S ⧸ 𝔪ₛⁿ` and the small surjection `π : P ⧸ K → T`
  have hmPS : (maximalIdeal P).map (algebraMap P S) = maximalIdeal S :=
    map_maximalIdeal_of_surjective _ hsurj
  have : Nontrivial (S ⧸ maximalIdeal S ^ n) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top hmS.ne_top (Ideal.pow_le_self hn.ne'))
  have hKS : K.map (algebraMap P S) ≤ maximalIdeal S ^ n := by
    rw [hKdef, Ideal.map_sup, Ideal.map_mul, Ideal.map_pow, hmPS, hIdef,
      (Ideal.map_eq_bot_iff_le_ker _).mpr le_rfl, Ideal.mul_bot, bot_sup_eq]
    exact Ideal.pow_le_pow_right n.le_succ
  let π : P ⧸ K →ₐ[ℂ] S ⧸ maximalIdeal S ^ n := Ideal.Quotient.liftₐ K
    ((Ideal.Quotient.mkₐ ℂ (maximalIdeal S ^ n)).comp (IsScalarTower.toAlgHom ℂ P S))
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hKS (Ideal.mem_map_of_mem _ ha)))
  have hπ : ∀ p : P, π (Ideal.Quotient.mk K p) = Ideal.Quotient.mk _ (algebraMap P S p) :=
    fun p => rfl
  have hπsurj : Function.Surjective π := by
    intro t
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨p, rfl⟩ := hsurj s
    exact ⟨Ideal.Quotient.mk K p, hπ p⟩
  -- the square-zero ideal `J = (I + 𝔪ⁿ) / K`, which contains `ker π`
  have hkerπ : RingHom.ker π ≤ (I ⊔ maximalIdeal P ^ n).map (Ideal.Quotient.mk K) := by
    intro t ht
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
    refine Ideal.mem_map_of_mem _ ?_
    have h1 : algebraMap P S p ∈ maximalIdeal S ^ n := by
      rw [RingHom.mem_ker, hπ, Ideal.Quotient.eq_zero_iff_mem] at ht
      exact ht
    rw [← hmPS, ← Ideal.map_pow] at h1
    have h2 : p ∈ ((maximalIdeal P ^ n).map (algebraMap P S)).comap (algebraMap P S) :=
      Ideal.mem_comap.mpr h1
    rw [Ideal.comap_map_of_surjective' _ hsurj, ← hIdef, sup_comm] at h2
    exact h2
  have hJ2 : ((I ⊔ maximalIdeal P ^ n).map (Ideal.Quotient.mk K)) ^ 2 = ⊥ := by
    rw [← Ideal.map_pow]
    exact (Ideal.map_eq_bot_iff_le_ker _).mpr
      (((sup_pow_sq_le hI hn).trans hKdef.ge).trans (Ideal.mk_ker (I := K)).ge)
  have hmul : maximalIdeal P * (I ⊔ maximalIdeal P ^ n) = K := by
    rw [Ideal.mul_sup, ← pow_succ', hKdef]
  have hJm : (I ⊔ maximalIdeal P ^ n).map (Ideal.Quotient.mk K) * maximalIdeal (P ⧸ K) = ⊥ := by
    rw [hmK, ← Ideal.map_mul, mul_comm, hmul]
    exact (Ideal.map_eq_bot_iff_le_ker _).mpr (Ideal.mk_ker (I := K)).ge
  have hresP : Function.Bijective (algebraMap ℂ (ResidueField P)) :=
    (bijective_algebraMap_residueField_iff (IsScalarTower.toAlgHom ℂ P S) hsurj).mpr hres
  have hresK : Function.Bijective (algebraMap ℂ (ResidueField (P ⧸ K))) :=
    (bijective_algebraMap_residueField_iff (Ideal.Quotient.mkₐ ℂ K)
      (Ideal.Quotient.mkₐ_surjective ℂ K)).mp hresP
  have hkerm : RingHom.ker π * maximalIdeal (P ⧸ K) = ⊥ :=
    eq_bot_iff.mpr ((Ideal.mul_mono_left hkerπ).trans hJm.le)
  obtain ⟨g', hg'⟩ := hS (P ⧸ K) (S ⧸ maximalIdeal S ^ n) π hπsurj hresK hkerm inferInstance
    (Ideal.Quotient.mkₐ ℂ _) (Ideal.Quotient.mkₐ_surjective ℂ _)
  refine mem_of_lift_of_sq_eq_bot hJ2 ?_ g' ?_ hf hdf
  · intro a ha j hj
    have hma : Ideal.Quotient.mk K a ∈ maximalIdeal (P ⧸ K) := hmK ▸ Ideal.mem_map_of_mem _ ha
    have h3 := Ideal.mul_mem_mul hj hma
    rw [hJm, Ideal.mem_bot, mul_comm] at h3
    exact h3
  · intro p
    apply hkerπ
    rw [RingHom.mem_ker, map_sub, ← AlgHom.comp_apply, hg', hπ, Ideal.Quotient.mkₐ_eq_mk,
      sub_self]

/-- A local `ℂ`-algebra `S` essentially of finite type (a localization of a finite type `B` at a
prime), with residue field `ℂ` and small lifts, is formally smooth over `ℂ`.
Source: Sernesi, *Deformations of Algebraic Schemes*, Grundlehren 334 (2006), Prop. 2.2.5(i),
Thm. C.4 and Prop. C.6 (citation not checked against the text); Mathlib
`Algebra.FormallySmooth.of_formallySmooth_residueField_tensor` (the presentation). -/
theorem formallySmooth_of_hasSmallLifts {B S : Type} [CommRing B] [CommRing S] [IsLocalRing S]
    [Algebra ℂ B] [Algebra ℂ S] [Algebra B S] [IsScalarTower ℂ B S] [Algebra.FiniteType ℂ B]
    (𝔭 : Ideal B) [𝔭.IsPrime] [IsLocalization.AtPrime S 𝔭]
    (hres : Function.Bijective (algebraMap ℂ (ResidueField S))) (hS : HasSmallLifts S) :
    Algebra.FormallySmooth ℂ S := by
  obtain ⟨n, φ₀, hφ₀⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ B)
  let 𝔮 : Ideal (MvPolynomial (Fin n) ℂ) := 𝔭.comap φ₀
  let ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] S := (IsScalarTower.toAlgHom ℂ B S).comp φ₀
  have hunit : ∀ y : 𝔮.primeCompl, IsUnit (ψ y) := fun y =>
    IsLocalization.map_units S (⟨φ₀ y, y.2⟩ : 𝔭.primeCompl)
  let fP : Localization.AtPrime 𝔮 →ₐ[ℂ] S := IsLocalization.liftAlgHom (M := 𝔮.primeCompl) hunit
  let : Algebra (Localization.AtPrime 𝔮) S := fP.toRingHom.toAlgebra
  have : IsScalarTower ℂ (Localization.AtPrime 𝔮) S :=
    IsScalarTower.of_algebraMap_eq' fP.comp_algebraMap.symm
  have hsurj : Function.Surjective (algebraMap (Localization.AtPrime 𝔮) S) := by
    intro s
    obtain ⟨b, ⟨t, ht⟩, rfl⟩ := IsLocalization.exists_mk'_eq 𝔭.primeCompl s
    obtain ⟨a, rfl⟩ := hφ₀ b
    obtain ⟨a', ha'⟩ := hφ₀ t
    have ha'' : a' ∈ 𝔮.primeCompl := by
      change φ₀ a' ∉ 𝔭
      rw [ha']
      exact ht
    refine ⟨IsLocalization.mk' (Localization.AtPrime 𝔮) a ⟨a', ha''⟩, ?_⟩
    change IsLocalization.lift hunit (IsLocalization.mk' (Localization.AtPrime 𝔮) a ⟨a', ha''⟩) = _
    rw [IsLocalization.lift_mk'_spec]
    change algebraMap B S (φ₀ a) =
      algebraMap B S (φ₀ a') * IsLocalization.mk' S (φ₀ a) ⟨t, ht⟩
    rw [ha']
    exact (IsLocalization.mk'_spec' S (φ₀ a) ⟨t, ht⟩).symm
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℂ) (Localization.AtPrime 𝔮) :=
    .of_isLocalization 𝔮.primeCompl
  have : Module.Free (Localization.AtPrime 𝔮) Ω[Localization.AtPrime 𝔮⁄ℂ] :=
    .of_equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ (MvPolynomial (Fin n) ℂ)
      (Localization.AtPrime 𝔮))
  exact formallySmooth_of_forall_mem_sup_pow (P := Localization.AtPrime 𝔮) hsurj
    fun m hm f hf hdf => mem_sup_pow_of_hasSmallLifts hsurj hres hS hm hf hdf

/-! ### Part 3: from schemes to stalks -/

section Scheme

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) (x : X)

/-- `Spec ℂ` has one point, and `ℂ → 𝒪_{Spec ℂ, y}` is an isomorphism.
Source: Mathlib `AlgebraicGeometry.ΓSpecIso_hom_stalkClosedPointIso_inv` (the stalk of `Spec R` at
the closed point of a local ring `R` is `R`). -/
theorem isIso_ΓSpecIso_inv_germ (y : Spec (CommRingCat.of ℂ)) :
    IsIso ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (Spec (CommRingCat.of ℂ)).presheaf.germ ⊤ y trivial) := by
  obtain rfl : y = closedPoint (CommRingCat.of ℂ) := Subsingleton.elim _ _
  rw [← ΓSpecIso_hom_stalkClosedPointIso_inv, Iso.inv_hom_id_assoc]
  infer_instance

/-- With the `ℂ`-algebra structure on `𝒪_{X,x}` given by `f`, the composite `Spec 𝒪_{X,x} → X → Spec ℂ`
is `Spec` of the structure map.
Source: Mathlib `AlgebraicGeometry.Scheme.SpecMap_stalkMap_fromSpecStalk` and
`AlgebraicGeometry.Spec.fromSpecStalk_eq`. -/
theorem fromSpecStalk_comp_eq [Algebra ℂ (X.presheaf.stalk x)]
    (halg : algebraMap ℂ (X.presheaf.stalk x) = ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (Spec (CommRingCat.of ℂ)).presheaf.germ ⊤ (f x) trivial ≫ f.stalkMap x).hom) :
    X.fromSpecStalk x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ (X.presheaf.stalk x))) := by
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq, ← Spec.map_comp, halg,
    CommRingCat.ofHom_hom, Category.assoc]

/-- Precomposing with an isomorphism of commutative rings does not change formal smoothness.
Source: Mathlib `RingHom.FormallySmooth.comp` and `RingHom.FormallySmooth.of_bijective`. -/
theorem formallySmooth_of_isIso_comp {R R' A : CommRingCat} (e : R ⟶ R') [IsIso e] (g : R' ⟶ A)
    (h : (e ≫ g).hom.FormallySmooth) : g.hom.FormallySmooth := by
  have h2 : (inv e).hom.FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have h3 := h2.comp h
  rwa [← CommRingCat.hom_comp, IsIso.inv_hom_id_assoc] at h3

/-- Formal smoothness of `ℂ → 𝒪_{X,x}` (for the structure given by `f`) is formal smoothness of the
stalk map of `f`.
Source: Mathlib `RingHom.FormallySmooth.comp` and `RingHom.FormallySmooth.of_bijective`. -/
theorem formallySmooth_stalkMap_of_formallySmooth [Algebra ℂ (X.presheaf.stalk x)]
    (halg : algebraMap ℂ (X.presheaf.stalk x) = ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (Spec (CommRingCat.of ℂ)).presheaf.germ ⊤ (f x) trivial ≫ f.stalkMap x).hom)
    (h : Algebra.FormallySmooth ℂ (X.presheaf.stalk x)) : (f.stalkMap x).hom.FormallySmooth := by
  have := isIso_ΓSpecIso_inv_germ (f x)
  have h1 : (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (Spec (CommRingCat.of ℂ)).presheaf.germ ⊤ (f x) trivial) ≫ f.stalkMap x).hom.FormallySmooth := by
    rw [Category.assoc, ← halg]
    exact RingHom.formallySmooth_algebraMap.mpr h
  exact formallySmooth_of_isIso_comp _ _ h1

/-- At a closed point of a scheme locally of finite type over `ℂ`, the residue field of the stalk is
`ℂ` (for the structure given by `f`).
Source: Mathlib `AlgebraicGeometry.residueFieldIsoBase` (Hilbert's Nullstellensatz). -/
theorem bijective_algebraMap_residueField_stalk [LocallyOfFiniteType f]
    (hx : IsClosed ({x} : Set X)) [Algebra ℂ (X.presheaf.stalk x)]
    (halg : algebraMap ℂ (X.presheaf.stalk x) = ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (Spec (CommRingCat.of ℂ)).presheaf.germ ⊤ (f x) trivial ≫ f.stalkMap x).hom) :
    Function.Bijective (algebraMap ℂ (ResidueField (X.presheaf.stalk x))) := by
  have e1 : (residueFieldIsoBase f x hx).inv =
      CommRingCat.ofHom (algebraMap ℂ (X.presheaf.stalk x)) ≫ X.residue x := by
    apply Spec.map_injective
    rw [SpecMap_residueFieldIsoBase_inv, Scheme.fromSpecResidueField, Category.assoc,
      fromSpecStalk_comp_eq f x halg, Spec.map_comp]
  have key : algebraMap ℂ (ResidueField (X.presheaf.stalk x)) =
      (residueFieldIsoBase f x hx).inv.hom := by
    rw [e1]
    exact RingHom.ext fun c => algebraMap_residueField_apply c
  rw [key]
  exact ConcreteCategory.bijective_of_isIso _

/-- The scheme form of the small lifting hypothesis at `x` gives small lifts of `ℂ`-algebra maps out
of the stalk `𝒪_{X,x}`.
Source: Mathlib `AlgebraicGeometry.Scheme.Spec_stalkClosedPointTo_fromSpecStalk` (maps from the
spectrum of a local ring are local maps out of stalks); Sernesi, *Deformations of Algebraic
Schemes*, Grundlehren 334 (2006), Prop. 2.2.5(i) (citation not checked against the text). -/
theorem hasSmallLifts_stalk [Algebra ℂ (X.presheaf.stalk x)]
    (halg : algebraMap ℂ (X.presheaf.stalk x) = ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (Spec (CommRingCat.of ℂ)).presheaf.germ ⊤ (f x) trivial ≫ f.stalkMap x).hom)
    (h : ∀ (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
      [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T), Function.Surjective π →
      Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')) →
      RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥ →
      ∀ y : Spec (CommRingCat.of T) ⟶ X,
        y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ T)) → (∀ p, y p = x) →
        ∃ z : Spec (CommRingCat.of T') ⟶ X,
          z ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ T')) ∧
            Spec.map (CommRingCat.ofHom (π : T' →+* T)) ≫ z = y) :
    HasSmallLifts (X.presheaf.stalk x) := by
  intro T' T _ _ _ _ _ _ π hπ hres hker _ g hg
  have : IsLocalRing T := .of_surjective' (π : T' →+* T) hπ
  have : IsLocalHom (CommRingCat.ofHom (g : X.presheaf.stalk x →+* T)).hom :=
    IsLocalHom.of_surjective _ hg
  have : IsLocalHom (CommRingCat.ofHom (π : T' →+* T)).hom := IsLocalHom.of_surjective _ hπ
  obtain ⟨y, hy⟩ : ∃ y : Spec (CommRingCat.of T) ⟶ X,
      y = Spec.map (CommRingCat.ofHom (g : X.presheaf.stalk x →+* T)) ≫ X.fromSpecStalk x :=
    ⟨_, rfl⟩
  have hyf : y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ T)) := by
    rw [hy, Category.assoc, fromSpecStalk_comp_eq f x halg, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, g.comp_algebraMap]
  have hpt : ∀ p : Spec (CommRingCat.of T), p = closedPoint (CommRingCat.of T) := by
    intro p
    have : p.asIdeal.IsPrime := p.isPrime
    have : (p.asIdeal.comap π).IsPrime := inferInstance
    have hq : (p.asIdeal.comap π).IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
    have h1 : p.asIdeal = maximalIdeal T := by
      rw [← Ideal.map_comap_of_surjective π hπ p.asIdeal, IsLocalRing.eq_maximalIdeal hq]
      exact map_maximalIdeal_of_surjective (π : T' →+* T) hπ
    exact PrimeSpectrum.ext h1
  have hyx : ∀ p, y p = x := by
    intro p
    rw [hpt p, hy]
    exact (Scheme.Hom.comp_apply _ _ _).trans
      ((congrArg (fun q => X.fromSpecStalk x q) Spec_closedPoint).trans
        Scheme.fromSpecStalk_closedPoint)
  obtain ⟨z, hzf, hπz⟩ := h T' T π hπ hres hker y hyf hyx
  have hzx : z (closedPoint (CommRingCat.of T')) = x :=
    (((congrArg (fun q => z q) (Spec_closedPoint (f := CommRingCat.ofHom (π : T' →+* T)))).symm.trans
      (Scheme.Hom.comp_apply _ _ _).symm).trans
        (congrArg (fun w : Spec (CommRingCat.of T) ⟶ X => w (closedPoint (CommRingCat.of T))) hπz)).trans
      (hyx _)
  obtain ⟨φ, hφ⟩ : ∃ φ : X.presheaf.stalk x ⟶ CommRingCat.of T',
      φ = X.presheaf.stalkSpecializes (specializes_of_eq hzx) ≫ Scheme.stalkClosedPointTo z :=
    ⟨_, rfl⟩
  have hz : Spec.map φ ≫ X.fromSpecStalk x = z := by
    rw [hφ, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have hφalg : ∀ c : ℂ, φ.hom (algebraMap ℂ (X.presheaf.stalk x) c) = algebraMap ℂ T' c := by
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap ℂ (X.presheaf.stalk x)) ≫ φ) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ T')) := by
      rw [Spec.map_comp, ← fromSpecStalk_comp_eq f x halg, ← Category.assoc, hz, hzf]
    intro c
    exact congrArg (fun ψ => ψ.hom c) (Spec.map_injective h1)
  refine ⟨{ toRingHom := φ.hom, commutes' := hφalg }, ?_⟩
  have h2 : Spec.map (φ ≫ CommRingCat.ofHom (π : T' →+* T)) ≫ X.fromSpecStalk x =
      Spec.map (CommRingCat.ofHom (g : X.presheaf.stalk x →+* T)) ≫ X.fromSpecStalk x := by
    rw [Spec.map_comp, Category.assoc, hz, hπz, hy]
  have h3 := Spec.map_injective ((cancel_mono (X.fromSpecStalk x)).mp h2)
  refine AlgHom.ext fun s => ?_
  exact congrArg (fun ψ => ψ.hom s) h3

end Scheme

/-- **S1-L2** (= W4-L2): the Artinian lifting criterion at a closed point. For `f : X ⟶ Spec ℂ`
locally of finite presentation and `x` a closed point, if every `T`-point of `X` at `x` over `ℂ`
lifts along every small surjection `T' → T` of Artinian local `ℂ`-algebras with residue field `ℂ`,
then the stalk map of `f` at `x` is formally smooth. The statement is the text of
`formallySmooth_stalkMap_of_forall_small_lift_target`, unfolded.
Source: Sernesi, *Deformations of Algebraic Schemes*, Grundlehren 334 (2006), Prop. 2.2.5(i),
Thm. C.4 and Prop. C.6 (citation not checked against the text); Mathlib
`Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField` (Jacobian criterion). -/
theorem formallySmooth_stalkMap_of_forall_small_lift {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFinitePresentation f] (x : X)
    (hx : IsClosed ({x} : Set X))
    (h : ∀ (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
      [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T), Function.Surjective π →
      Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')) →
      RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥ →
      ∀ y : Spec (CommRingCat.of T) ⟶ X,
        y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ T)) → (∀ p, y p = x) →
        ∃ z : Spec (CommRingCat.of T') ⟶ X,
          z ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ T')) ∧
            Spec.map (CommRingCat.ofHom (π : T' →+* T)) ≫ z = y) :
    (f.stalkMap x).hom.FormallySmooth := by
  let : Algebra ℂ (X.presheaf.stalk x) := ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
    (Spec (CommRingCat.of ℂ)).presheaf.germ ⊤ (f x) trivial ≫ f.stalkMap x).hom.toAlgebra
  have halg : algebraMap ℂ (X.presheaf.stalk x) = ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (Spec (CommRingCat.of ℂ)).presheaf.germ ⊤ (f x) trivial ≫ f.stalkMap x).hom := rfl
  refine formallySmooth_stalkMap_of_formallySmooth f x halg ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let : Algebra ℂ Γ(X, U) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have hsc : ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (Spec (CommRingCat.of ℂ)).presheaf.germ ⊤ (f x) trivial ≫ f.stalkMap x) =
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ U le_top) ≫
        X.presheaf.germ U x hxU := by
    have hle : U ≤ f ⁻¹ᵁ ⊤ := le_top
    have e3 : f.app ⊤ ≫ X.presheaf.map (homOfLE hle).op = f.appLE ⊤ U le_top :=
      (congrArg (fun φ => φ ≫ X.presheaf.map (homOfLE hle).op) (Scheme.Hom.app_eq_appLE f)).trans
        (Scheme.Hom.appLE_map f le_rfl (homOfLE hle).op)
    exact (congrArg (fun φ => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ φ)
      ((f.germ_stalkMap ⊤ x trivial).trans
        ((congrArg (fun φ => f.app ⊤ ≫ φ)
          (TopCat.Presheaf.germ_res X.presheaf (homOfLE hle) x hxU).symm).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (fun φ => φ ≫ X.presheaf.germ U x hxU) e3))))).trans
      (Category.assoc _ _ _).symm
  have : IsScalarTower ℂ Γ(X, U) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hsc)
  have : Algebra.FiniteType ℂ Γ(X, U) :=
    (f.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv.surjective)
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  exact formallySmooth_of_hasSmallLifts (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
    (bijective_algebraMap_residueField_stalk f x hx halg) (hasSmallLifts_stalk f x halg h)

end HodgeLean.Foundations.Library.Families.ArtinianLiftingCriterion
