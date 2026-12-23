/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: Theorems/Thm_AlgebraicGeometry_Scheme_exists_isImmersion_proj_of_affineCover_cocycle_basicOpen_eq_of_locallyOfFiniteType.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.RelativeAmpleCocycleTools
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_glueOfCocycle_preimage_basicOpen_eq_of_basicOpen_eq_inf
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Hom_app_cocycle_and_basicOpen_app_eq_inf_of_basicOpen_eq_inf
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Localization.SectionLocalization
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentLocal
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.InvertibleCoherence
public import HodgeLean.Foundations.Library.BaseChange.LineCoherence

@[expose] public section

/-! # The ample twist of chart frames: tools for step E2′ (HM-A2P-pol)

Tools from which the body of `RelativeAmpleCocycle.exists_isFrameOn_affineCover_of_chartFrames_aux` is assembled
(`RelativeAmpleCocycleProofs.lean`):
* `isQuasicoherent_of_isInvertible`: an invertible sheaf is quasi-coherent (NYLL's twisted quasi-coherence at the
  structure sheaf);
* `isOpenImmersion_of_isPullback_opens_ι`, `image_top_eq_preimage_of_isPullback_opens_ι`: a pullback of an open
  immersion `V.ι` is an open immersion onto the preimage of `V`;
* `exists_isFrameOn_of_ampleCocycle`: an ample cocycle `(V, w)` on `Y` is the transition data of a module `E` with
  global sections that are frames on the `V i` (FLT's projective presentation of the glued module);
* `isFrameOn_restrict_image`, `exists_isFrameOn_cover_of_chartFrames`: chart frames of `j^* 𝓛`, for an open
  immersion `j`, are frames of `𝓛` on the images;
* `exists_forall_eq_pow_smul_of_basicOpen_eq_inf`: a section of a quasi-coherent module on one chart of an ample
  cocycle extends, after a power of the cocycle, to a compatible family on all charts (the module analogue of FLT's
  extension of functions; NYLL's section localization on quasi-compact quasi-separated opens);
* `exists_ampleCocycle_of_isFrameOn_of_cocycle`: frames of a quasi-coherent module on finer charts and an ample
  cocycle on the coarse charts give an ample cocycle on the finer charts (the frames of the twist `𝓜(K)`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.RelativeAmpleCocycle

/-- Restricting a regular function twice is restricting it once.
Source: Mathlib `TopCat.Presheaf` functoriality (`Functor.map_comp`). -/
theorem presheaf_map_homOfLE_map_homOfLE {X : Scheme.{u}} {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U)
    (x : Γ(X, U)) :
    X.presheaf.map (homOfLE h₁).op (X.presheaf.map (homOfLE h₂).op x) =
      X.presheaf.map (homOfLE (h₁.trans h₂)).op x := by
  change (X.presheaf.map (homOfLE h₂).op ≫ X.presheaf.map (homOfLE h₁).op).hom x = _
  rw [← Functor.map_comp]
  rfl

/-- Restricting a module section twice is restricting it once.
Source: Mathlib `TopCat.Presheaf` functoriality (`Functor.map_comp`). -/
theorem modules_map_homOfLE_map_homOfLE {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens} (h₁ : W ≤ V)
    (h₂ : V ≤ U) (x : Γ(M, U)) :
    M.presheaf.map (homOfLE h₁).op (M.presheaf.map (homOfLE h₂).op x) =
      M.presheaf.map (homOfLE (h₁.trans h₂)).op x := by
  rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
  rfl

/-- A morphism of modules commutes with restriction of sections.
Source: Mathlib `Scheme.Modules.Hom.mapPresheaf` (naturality). -/
theorem modules_hom_app_map_homOfLE {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) {U W : X.Opens} (h : W ≤ U)
    (x : Γ(M, U)) :
    φ.app W (M.presheaf.map (homOfLE h).op x) = N.presheaf.map (homOfLE h).op (φ.app U x) := by
  have := φ.mapPresheaf.naturality (homOfLE h).op
  exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(M, U) → Γ(N, W))) this) x

/-- Coefficients against a frame are unique.
Source: NYLL port, `Scheme.Modules.IsFrameOn` (definition; checked against source). -/
theorem eq_of_smul_eq_of_isFrameOn {X : Scheme.{u}} {M : X.Modules} {U V W : X.Opens} {s : Γ(M, U)}
    (hs : Scheme.Modules.IsFrameOn s V) (hWU : W ≤ U) (hWV : W ≤ V) {g g' : Γ(X, W)}
    (h : g • M.presheaf.map (homOfLE hWU).op s = g' • M.presheaf.map (homOfLE hWU).op s) : g = g' :=
  (hs hWU hWV).1 h

/-- Two relations `P ^ e • (m - A ^ k₁ • m') = 0` and `P = A * B` give `m = A ^ k • B ^ (e + E') • m'` after the
power `P ^ (e + E')`, for `k = k₁ + e + E'`.
Source: the module axioms (Mathlib `linear_combination`, normalization `module`). -/
theorem pow_smul_eq_of_pow_smul_sub_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P A B : R) (hP : P = A * B) {m m' : M} {k₁ e E' k : ℕ}
    (d : P ^ e • (m - A ^ k₁ • m') = 0) (hk : k = k₁ + (e + E')) :
    P ^ (e + E') • m = A ^ k • (B ^ (e + E') • m') := by
  subst hP hk
  linear_combination (norm := module) (A * B) ^ E' • d

/-- The cocycle identity of frame coordinates, as an identity of modules: from `t₁ • s = P • τ₃`,
`t₂ • s = A • τ₂`, `C • s' = B • τ₃'`, `τ₂ = A ^ K • s'`, `τ₃ = A ^ K • τ₃'` and `P = A * B` follows
`t₁ • s = (t₂ * C) • s`.
Source: the module axioms (Mathlib `linear_combination`, normalization `module`). -/
theorem smul_eq_mul_smul_of_frame_relations {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {t1 t2 C P A B : R} {sι sκ τκa τμa τμb : M} {K : ℕ}
    (f1 : t1 • sι = P • τμa) (f2 : t2 • sι = A • τκa) (f3 : C • sκ = B • τμb)
    (f4 : τκa = A ^ K • sκ) (f5 : τμa = A ^ K • τμb) (f6 : P = A * B) :
    t1 • sι = (t2 * C) • sι := by
  subst f6
  linear_combination (norm := module) f1 + (A * B) • f5 - C • f2 - (C * A) • f4 - (A * A ^ K) • f3

/-- The frame coordinate of a twisted section, as an identity of modules: from `t • s = A • τ`, `τ = A ^ K • s₁`,
`s₁ = w • s₂` and `ρ • s = s₂` follows `t • s = (A ^ (K + 1) * w * ρ) • s`.
Source: the module axioms (Mathlib `linear_combination`, normalization `module`). -/
theorem smul_eq_coord_smul_of_frame_relations {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {t A w' ρ : R} {K : ℕ} {sι τa sk sj : M}
    (h1 : t • sι = A • τa) (h2 : τa = A ^ K • sk) (h3 : sk = w' • sj) (h4 : ρ • sι = sj) :
    t • sι = (A ^ (K + 1) * w' * ρ) • sι := by
  linear_combination (norm := module) h1 + A • h2 + (A * A ^ K) • h3 - (A * A ^ K * w') • h4

/-- **Invertible sheaves are quasi-coherent.** `𝒪 ⊗ 𝓛^{⊗1} ≅ 𝓛`, and twisting the quasi-coherent `𝒪` by a power
of an invertible sheaf keeps it quasi-coherent. Source: Stacks Project, Tag 01CR (Lemma 17.25.4: an invertible
module is locally free of rank 1, hence quasi-coherent; citation not checked against the text); NYLL port,
`Scheme.Modules.IsInvertible.isQuasicoherent_tensorPow` (checked against source). -/
theorem isQuasicoherent_of_isInvertible {X : Scheme.{0}} {L : X.Modules} (hL : Scheme.Modules.IsInvertible L) :
    L.IsQuasicoherent := by
  have : (𝟙_ X.Modules).IsQuasicoherent :=
    HodgeLean.Foundations.Curves.Picard.LineBundles.unit_isQuasicoherent X
  have h := hL.isQuasicoherent_tensorPow (𝟙_ X.Modules) 1
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((Scheme.Modules.sheafOfModulesEquivalence X).functor.mapIso (λ_ _ ≪≫ Scheme.Modules.tensorPowOneIso L)) h

/-- A pullback of the inclusion of an open `V` along `π` is an open immersion.
Source: Mathlib `AlgebraicGeometry.isPullback_morphismRestrict` and `CategoryTheory.IsPullback.isoIsPullback`. -/
theorem isOpenImmersion_of_isPullback_opens_ι {X Z A : Scheme.{u}} {π : X ⟶ Z} {V : Z.Opens}
    {f' : A ⟶ V.toScheme} {j : A ⟶ X} (hj : IsPullback f' j V.ι π) : IsOpenImmersion j := by
  rw [← hj.isoIsPullback_hom_snd _ _ (isPullback_morphismRestrict π V)]
  infer_instance

/-- The image of a pullback of the inclusion of an open `V` along `π` is `π⁻¹ V`.
Source: Mathlib `AlgebraicGeometry.isPullback_morphismRestrict` and `Scheme.Hom.opensRange_comp_of_isIso`. -/
theorem image_top_eq_preimage_of_isPullback_opens_ι {X Z A : Scheme.{u}} {π : X ⟶ Z} {V : Z.Opens}
    {f' : A ⟶ V.toScheme} {j : A ⟶ X} [IsOpenImmersion j] (hj : IsPullback f' j V.ι π) :
    j ''ᵁ ⊤ = π ⁻¹ᵁ V := by
  obtain ⟨e, rfl⟩ : ∃ e : A ≅ (π ⁻¹ᵁ V).toScheme, e.hom ≫ (π ⁻¹ᵁ V).ι = j :=
    ⟨_, hj.isoIsPullback_hom_snd _ _ (isPullback_morphismRestrict π V)⟩
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

/-- **An ample cocycle is the transition data of frames.** Let `V` be a finite affine open cover of `Y` and
`w i j ∈ Γ(Y, V i)` with `w i i = 1`, the cocycle identity and `D(w i j) = V i ⊓ V j`. The module glued from the
cocycle `w` has global sections `s i` that are frames on `V i` with `s j = w i j • s i` on `V i`. Source: EGA
0_I (1960), §5.4.5 (an invertible sheaf from transition functions; citation not checked against the text); FLT
port of anthropics/fermats-last-theorem at 6e837e75,
`Scheme.Modules.exists_projPresentation_glueOfCocycle_preimage_basicOpen_eq_of_basicOpen_eq_inf` (applied with
`k = 1` and the coordinates `w j i` plus a zero coordinate; checked against source). -/
theorem exists_isFrameOn_of_ampleCocycle {Y : Scheme.{0}} {r : ℕ} (V : Fin r → Y.Opens)
    (hVaff : ∀ i, IsAffineOpen (V i)) (hcov : (⨆ i, V i) = ⊤)
    (w : ∀ i : Fin r, Fin r → Γ(Y, V i)) (hw1 : ∀ i, w i i = 1)
    (hw2 : ∀ i j k : Fin r,
      Y.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (w i k) =
        Y.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (w i j) *
          Y.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (w j k))
    (hw3 : ∀ i j : Fin r, Y.basicOpen (w i j) = V i ⊓ V j) :
    ∃ (E : Y.Modules) (s : Fin r → Γ(E, ⊤)),
      (∀ i, Scheme.Modules.IsFrameOn (s i) (V i)) ∧
      (∀ i j, E.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op (s j) =
        w i j • E.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op (s i)) := by
  classical
  let c : Scheme.Modules.UnitCocycle V :=
    { u := fun i j => Y.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (w i j)
      refl := fun i => by rw [hw1, map_one]
      cocycle := fun i j k => by
        have h := congrArg (Y.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ⊓ V k ≤ V i ⊓ V j)).op)
          (hw2 i j k)
        rw [map_mul, presheaf_map_homOfLE_map_homOfLE, presheaf_map_homOfLE_map_homOfLE,
          presheaf_map_homOfLE_map_homOfLE] at h
        change Y.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) :
              V i ⊓ V j ⊓ V k ≤ V i ⊓ V j)).op
              (Y.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (w i j)) *
            Y.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
              V i ⊓ V j ⊓ V k ≤ V j ⊓ V k)).op
              (Y.presheaf.map (homOfLE (inf_le_left : V j ⊓ V k ≤ V j)).op (w j k)) =
          Y.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
              V i ⊓ V j ⊓ V k ≤ V i ⊓ V k)).op
            (Y.presheaf.map (homOfLE (inf_le_left : V i ⊓ V k ≤ V i)).op (w i k))
        rw [presheaf_map_homOfLE_map_homOfLE, presheaf_map_homOfLE_map_homOfLE, presheaf_map_homOfLE_map_homOfLE]
        exact h.symm }
  let a : Fin (r + 1) → ∀ j : Fin r, Γ(Y, V j) := fun α j =>
    if h : α = Fin.last r then 0 else w j (α.castPred h)
  have hae : ∀ i j : Fin r, a (Fin.castSucc i) j = w j i ^ 1 := by
    intro i j
    simp only [a, dite_eq_right (Fin.castSucc_ne_last i), Fin.castPred_castSucc, pow_one]
  have ha : ∀ (α : Fin (r + 1)) (j m : Fin r),
      Y.presheaf.map (homOfLE (inf_le_left : V j ⊓ V m ≤ V j)).op (a α j) =
        Y.presheaf.map (homOfLE (inf_le_left : V j ⊓ V m ≤ V j)).op (w j m) ^ 1 *
          Y.presheaf.map (homOfLE (inf_le_right : V j ⊓ V m ≤ V m)).op (a α m) := by
    intro α j m
    rw [pow_one]
    by_cases h : α = Fin.last r
    · simp only [a, dite_eq_left h, map_zero, mul_zero]
    · simp only [a, dite_eq_right h]
      exact hw2 j m (α.castPred h)
  obtain ⟨𝔓, -, hV, -, hratio⟩ :=
    Scheme.Modules.exists_projPresentation_glueOfCocycle_preimage_basicOpen_eq_of_basicOpen_eq_inf
      Γ(Y, ⊤) Y Y.toSpecΓ r V hVaff hcov w hw1 hw3 1 one_pos c (fun i j => (pow_one _).symm) r a ha
      Fin.castSucc (Fin.castSucc_injective r) hae
  refine ⟨Scheme.Modules.glueOfCocycle c, fun i => 𝔓.σ (Fin.castSucc i), fun i => ?_, fun i j => ?_⟩
  · intro W' _ hW'
    exact 𝔓.frame (Fin.castSucc i) W' (hW'.trans (hV i))
  · have h := congrArg ((Scheme.Modules.glueOfCocycle c).presheaf.map (homOfLE (hV i)).op)
      (𝔓.app_ratio_smul (Fin.castSucc i) (Fin.castSucc j))
    rw [Scheme.Modules.map_smul, map_homOfLE_map_le_top, map_homOfLE_map_le_top] at h
    rw [← h]
    congr 1
    have h2 := hratio i (Fin.castSucc j)
    rw [hae j i, pow_one] at h2
    exact h2

/-- **Frames restrict along an open immersion.** A frame `s` of `M|_Y` on `V`, for an open immersion `f : Y ⟶ X`,
is a frame of `M` on `f(V)`.
Source: Mathlib `Scheme.Modules.restrictAppIso` and `Scheme.Modules.smul_restrictAppIso_hom` (definitional);
NYLL port, `Scheme.Modules.IsFrameOn` (checked against source). -/
theorem isFrameOn_restrict_image {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (M : X.Modules)
    {U V : Y.Opens} (s : Γ(M.restrict f, U)) (hs : Scheme.Modules.IsFrameOn s V) :
    Scheme.Modules.IsFrameOn ((M.restrictAppIso f U).hom s) (f ''ᵁ V) := by
  intro W hWU hWV
  have hW : f ''ᵁ (f ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right]
    exact hWU.trans (f.image_le_opensRange U)
  obtain ⟨W₁, rfl⟩ : ∃ W₁, f ''ᵁ W₁ = W := ⟨_, hW⟩
  have hW₁U : W₁ ≤ U := (f.image_le_image_iff W₁ U).1 hWU
  have hW₁V : W₁ ≤ V := (f.image_le_image_iff W₁ V).1 hWV
  have hiso : Function.Bijective (f.appIso W₁).hom :=
    Function.bijective_iff_has_inverse.2
      ⟨(f.appIso W₁).inv, fun g => Iso.hom_inv_id_apply _ _, fun g => Iso.inv_hom_id_apply _ _⟩
  have heq : (fun g : Γ(X, f ''ᵁ W₁) => g • M.presheaf.map (homOfLE hWU).op ((M.restrictAppIso f U).hom s)) =
      (fun g' : Γ(Y, W₁) => g' • (M.restrict f).presheaf.map (homOfLE hW₁U).op s) ∘ (f.appIso W₁).hom := by
    funext g
    change _ = (f.appIso W₁).inv ((f.appIso W₁).hom g) •
      M.presheaf.map (homOfLE hWU).op ((M.restrictAppIso f U).hom s)
    rw [Iso.hom_inv_id_apply]
  have key : Function.Bijective
      ((fun g' : Γ(Y, W₁) => g' • (M.restrict f).presheaf.map (homOfLE hW₁U).op s) ∘ (f.appIso W₁).hom) :=
    (hs hW₁U hW₁V).comp hiso
  rw [← heq] at key
  exact key

/-- **Chart frames move to the ambient scheme.** Let `j : A ⟶ X` be an open immersion with image `F`. Frames
`s i` of `j^* 𝓛` on a finite affine cover `W i` of `A`, with `s k = w i k • s i` on `W i` and
`D(w i k) = W i ⊓ W k`, give frames of `𝓛` on the affine cover `j(W i)` of `F`, with the transported transition
functions.
Source: Mathlib `Scheme.Modules.restrictFunctorIsoPullback` and `AlgebraicGeometry.Scheme.image_basicOpen`; NYLL
port, `Scheme.Modules.IsFrameOn.map_iso` (checked against source). -/
theorem exists_isFrameOn_cover_of_chartFrames {X A : Scheme.{u}} (j : A ⟶ X) [IsOpenImmersion j]
    (𝓛 : X.Modules) (F : X.Opens) (hF : j ''ᵁ ⊤ = F)
    (h : ∃ (q : ℕ) (W : Fin q → A.Opens) (_ : ∀ i, IsAffineOpen (W i)) (_ : (⨆ i, W i) = ⊤)
      (s : Fin q → Γ((Scheme.Modules.pullback j).obj 𝓛, ⊤)) (w : ∀ i : Fin q, Fin q → Γ(A, W i)),
      (∀ i, Scheme.Modules.IsFrameOn (s i) (W i)) ∧
      (∀ i k, ((Scheme.Modules.pullback j).obj 𝓛).presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s k) =
        w i k • ((Scheme.Modules.pullback j).obj 𝓛).presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s i)) ∧
      (∀ i k, A.basicOpen (w i k) = W i ⊓ W k)) :
    ∃ (q : ℕ) (W : Fin q → X.Opens) (hWF : ∀ i, W i ≤ F) (_ : ∀ i, IsAffineOpen (W i))
      (_ : (⨆ i, W i) = F) (s : Fin q → Γ(𝓛, F)) (w : ∀ i : Fin q, Fin q → Γ(X, W i)),
      (∀ i, Scheme.Modules.IsFrameOn (s i) (W i)) ∧
      (∀ i k, 𝓛.presheaf.map (homOfLE (hWF i)).op (s k) = w i k • 𝓛.presheaf.map (homOfLE (hWF i)).op (s i)) ∧
      (∀ i k, X.basicOpen (w i k) = W i ⊓ W k) := by
  subst hF
  obtain ⟨q, W₀, hW₀aff, hW₀cov, s₀, w₀, hs₀, hsw₀, hw₀⟩ := h
  let φ : (Scheme.Modules.pullback j).obj 𝓛 ≅ 𝓛.restrict j :=
    ((Scheme.Modules.restrictFunctorIsoPullback j).app 𝓛).symm
  refine ⟨q, fun i => j ''ᵁ W₀ i, fun i => j.image_mono le_top,
    fun i => (hW₀aff i).image_of_isOpenImmersion j, ?_,
    fun i => (𝓛.restrictAppIso j ⊤).hom (φ.hom.app ⊤ (s₀ i)), fun i k => (j.appIso (W₀ i)).inv (w₀ i k),
    fun i => ?_, fun i k => ?_, fun i k => ?_⟩
  · rw [← Scheme.Hom.image_iSup, hW₀cov]
  · exact isFrameOn_restrict_image j 𝓛 _ ((hs₀ i).map_iso φ)
  · have h1 := congrArg (φ.hom.app (W₀ i)) (hsw₀ i k)
    rw [Scheme.Modules.Hom.app_smul, modules_hom_app_map_homOfLE, modules_hom_app_map_homOfLE] at h1
    exact h1
  · rw [← Scheme.image_basicOpen j (w₀ i k), hw₀ i k]
    apply TopologicalSpace.Opens.ext
    simp only [TopologicalSpace.Opens.coe_inf, Scheme.Hom.coe_image]
    exact Set.image_inter j.isOpenEmbedding.injective

/-- **Twisted extension of a module section.** Let `𝓜` be quasi-coherent, `F` a finite family of quasi-compact
quasi-separated opens and `v b c ∈ Γ(F b)` with `v b b = 1`, the cocycle identity and `D(v b c) = F b ⊓ F c`. A
section `σ` of `𝓜` on `F a₀` extends, for every large `k`, to sections `τ b` on all `F b` with `τ a₀ = σ` and
`τ b = v b c ^ k • τ c` on `F b ⊓ F c`.
Source: EGA I (1960), Thm. 9.3.1 (sections of a quasi-coherent sheaf over `X_f` extend after multiplying by a power
of `f`, `X` quasi-compact quasi-separated; citation not checked against the text); the FLT port's
`Scheme.exists_forall_exists_eq_and_map_eq_pow_mul_map_of_basicOpen_eq_inf` (the case `𝓜 = 𝒪`, whose proof this
follows; checked against source); NYLL port, `Scheme.Modules.basicOpenLocalization_of_isQuasicoherent_of_qcqs`
(checked against source). -/
theorem exists_forall_eq_pow_smul_of_basicOpen_eq_inf {X : Scheme.{u}} (𝓜 : X.Modules) [𝓜.IsQuasicoherent]
    {r : ℕ} (F : Fin r → X.Opens) (hFc : ∀ b, IsCompact (F b : Set X))
    (hFqs : ∀ b, IsQuasiSeparated (F b : Set X))
    (v : ∀ b : Fin r, Fin r → Γ(X, F b)) (hv1 : ∀ b, v b b = 1)
    (hv2 : ∀ b c d : Fin r,
      X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (v b d) =
        X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (v b c) *
          X.presheaf.map (homOfLE (inf_le_right : F b ⊓ F c ≤ F c)).op (v c d))
    (hv3 : ∀ b c : Fin r, X.basicOpen (v b c) = F b ⊓ F c) (a₀ : Fin r) (σ : Γ(𝓜, F a₀)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ τ : ∀ b, Γ(𝓜, F b), τ a₀ = σ ∧
      ∀ b c, 𝓜.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (τ b) =
        X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (v b c) ^ k •
          𝓜.presheaf.map (homOfLE (inf_le_right : F b ⊓ F c ≤ F c)).op (τ c) := by
  classical
  have stepA : ∀ b : Fin r, ∃ (t : Γ(𝓜, F b)) (n : ℕ),
      𝓜.presheaf.map (homOfLE (inf_le_left : F b ⊓ F a₀ ≤ F b)).op t =
        X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F a₀ ≤ F b)).op (v b a₀) ^ n •
          𝓜.presheaf.map (homOfLE (inf_le_right : F b ⊓ F a₀ ≤ F a₀)).op σ := by
    intro b
    have hloc :=
      (Scheme.Modules.basicOpenLocalization_of_isQuasicoherent_of_qcqs 𝓜 (hFc b) (hFqs b) (v b a₀)).1
    have hle : X.basicOpen (v b a₀) ≤ F a₀ := (hv3 b a₀).le.trans inf_le_right
    obtain ⟨n, y, hy⟩ := hloc (𝓜.presheaf.map (homOfLE hle).op σ)
    refine ⟨y, n, ?_⟩
    have h := congrArg (𝓜.presheaf.map (homOfLE (hv3 b a₀).ge).op) hy
    rw [Scheme.Modules.map_smul, modules_map_homOfLE_map_homOfLE, modules_map_homOfLE_map_homOfLE,
      presheaf_map_homOfLE_map_homOfLE, map_pow] at h
    exact h
  choose t₀ n₀ ht₀ using stepA
  let t : ∀ b, Γ(𝓜, F b) := Function.update t₀ a₀ σ
  let n : Fin r → ℕ := Function.update n₀ a₀ 0
  have ht : ∀ b, 𝓜.presheaf.map (homOfLE (inf_le_left : F b ⊓ F a₀ ≤ F b)).op (t b) =
      X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F a₀ ≤ F b)).op (v b a₀) ^ n b •
        𝓜.presheaf.map (homOfLE (inf_le_right : F b ⊓ F a₀ ≤ F a₀)).op σ := by
    intro b
    by_cases hb : b = a₀
    · subst hb
      simp only [t, n, Function.update_self, pow_zero, one_smul]
    · simp only [t, n, Function.update_of_ne hb]
      exact ht₀ b
  let k₁ : ℕ := Finset.univ.sup n
  have hn : ∀ b, n b ≤ k₁ := fun b => Finset.le_sup (f := n) (Finset.mem_univ b)
  let bb : ∀ b, Γ(𝓜, F b) := fun b => v b a₀ ^ (k₁ - n b) • t b
  have hbb : ∀ b, 𝓜.presheaf.map (homOfLE (inf_le_left : F b ⊓ F a₀ ≤ F b)).op (bb b) =
      X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F a₀ ≤ F b)).op (v b a₀) ^ k₁ •
        𝓜.presheaf.map (homOfLE (inf_le_right : F b ⊓ F a₀ ≤ F a₀)).op σ := by
    intro b
    simp only [bb, Scheme.Modules.map_smul, map_pow, ht, smul_smul]
    rw [← pow_add, Nat.sub_add_cancel (hn b)]
  have hbba₀ : bb a₀ = σ := by
    simp only [bb, t, n, Function.update_self, hv1, one_pow, one_smul]
  have stepB : ∀ b c : Fin r, ∃ e : ℕ,
      X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (v b a₀) ^ e •
        (𝓜.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (bb b) -
          X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (v b c) ^ k₁ •
            𝓜.presheaf.map (homOfLE (inf_le_right : F b ⊓ F c ≤ F c)).op (bb c)) = 0 := by
    intro b c
    have hc : IsCompact ((F b ⊓ F c : X.Opens) : Set X) := by
      rw [← hv3 b c]
      exact isCompact_basicOpen X (hFc b) (v b c)
    have hqs : IsQuasiSeparated ((F b ⊓ F c : X.Opens) : Set X) :=
      (hFqs b).of_subset (fun x hx => hx.1)
    have hT : X.basicOpen (X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (v b a₀)) =
        (F b ⊓ F c) ⊓ (F b ⊓ F a₀) := by
      rw [Scheme.basicOpen_res, hv3]
    have hloc := (Scheme.Modules.basicOpenLocalization_of_isQuasicoherent_of_qcqs 𝓜 hc hqs
      (X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (v b a₀))).2
    have hvan : ∀ (O : X.Opens) (hO : O ≤ F b ⊓ F c), O ≤ F b ⊓ F a₀ →
        𝓜.presheaf.map (homOfLE hO).op
          (𝓜.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (bb b) -
            X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (v b c) ^ k₁ •
              𝓜.presheaf.map (homOfLE (inf_le_right : F b ⊓ F c ≤ F c)).op (bb c)) = 0 := by
      intro O hO hO'
      have hO'' : O ≤ F c ⊓ F a₀ := le_inf (hO.trans inf_le_right) (hO'.trans inf_le_right)
      have e1 := congrArg (𝓜.presheaf.map (homOfLE hO').op) (hbb b)
      have e2 := congrArg (𝓜.presheaf.map (homOfLE hO'').op) (hbb c)
      have e3 := congrArg (X.presheaf.map (homOfLE hO).op) (hv2 b c a₀)
      simp only [Scheme.Modules.map_smul, map_pow, map_mul, modules_map_homOfLE_map_homOfLE,
        presheaf_map_homOfLE_map_homOfLE] at e1 e2 e3
      simp only [map_sub, Scheme.Modules.map_smul, map_pow, modules_map_homOfLE_map_homOfLE,
        presheaf_map_homOfLE_map_homOfLE]
      rw [e1, e2, e3, mul_pow, smul_smul, sub_self]
    obtain ⟨e, he⟩ := hloc _ (hvan _ (X.basicOpen_le _) (hT.le.trans inf_le_right))
    exact ⟨e, he⟩
  choose e he using stepB
  let E : ℕ := Finset.univ.sup (fun bc : Fin r × Fin r => e bc.1 bc.2)
  have hE : ∀ b c, e b c ≤ E := fun b c =>
    Finset.le_sup (f := fun bc : Fin r × Fin r => e bc.1 bc.2) (Finset.mem_univ (b, c))
  refine ⟨k₁ + E, fun k hk => ⟨fun b => v b a₀ ^ (k - k₁) • bb b, ?_, ?_⟩⟩
  · simp only [hbba₀, hv1, one_pow, one_smul]
  · intro b c
    obtain ⟨E', hE'⟩ : ∃ E', k = k₁ + (e b c + E') := ⟨k - k₁ - e b c, by have := hE b c; omega⟩
    have hkk : k - k₁ = e b c + E' := by omega
    simp only [Scheme.Modules.map_smul, map_pow, hkk]
    exact pow_smul_eq_of_pow_smul_sub_eq_zero _ _ _ (hv2 b c a₀) (he b c) hE'

/-- **The ample twist of chart frames.** Let `𝓜` be quasi-coherent, `F` a finite cover of `X` by quasi-compact
quasi-separated opens with an ample cocycle `v` (`v b b = 1`, the cocycle identity, `D(v b c) = F b ⊓ F c`), and for
each `b` let `s b i ∈ Γ(𝓜, F b)` be frames on a finite affine cover `W b i` of `F b` with `s b k = w b i k • s b i`
on `W b i` and `D(w b i k) = W b i ⊓ W b k`. Then the affine cover of `X` by all the `W b i` carries an ample
cocycle: the frame coordinates `T` of `v • τ`, for `τ` the twisted extensions of the `s b i` (the frames of
`𝓜 ⊗ 𝓛_v^{⊗K}` for large `K`). Source: EGA II (1961), Prop. 4.5.6 and Cor. 4.6.13(ii) (twisting by a high power of an
ample sheaf makes the frames global; citation not checked against the text); Stacks Project, Tag 01VJ (Lemma 29.38.4
(3)⇒(1), checked against source). -/
theorem exists_ampleCocycle_of_isFrameOn_of_cocycle {X : Scheme.{u}} (𝓜 : X.Modules) [𝓜.IsQuasicoherent]
    {r : ℕ} (F : Fin r → X.Opens) (hFc : ∀ b, IsCompact (F b : Set X))
    (hFqs : ∀ b, IsQuasiSeparated (F b : Set X)) (hFcov : (⨆ b, F b) = ⊤)
    (v : ∀ b : Fin r, Fin r → Γ(X, F b)) (hv1 : ∀ b, v b b = 1)
    (hv2 : ∀ b c d : Fin r,
      X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (v b d) =
        X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (v b c) *
          X.presheaf.map (homOfLE (inf_le_right : F b ⊓ F c ≤ F c)).op (v c d))
    (hv3 : ∀ b c : Fin r, X.basicOpen (v b c) = F b ⊓ F c)
    (q : Fin r → ℕ) (W : ∀ b, Fin (q b) → X.Opens) (hWF : ∀ b i, W b i ≤ F b)
    (hWaff : ∀ b i, IsAffineOpen (W b i)) (hWcov : ∀ b, (⨆ i, W b i) = F b)
    (s : ∀ b, Fin (q b) → Γ(𝓜, F b)) (w : ∀ b (i : Fin (q b)), Fin (q b) → Γ(X, W b i))
    (hs : ∀ b i, Scheme.Modules.IsFrameOn (s b i) (W b i))
    (hsw : ∀ b i k, 𝓜.presheaf.map (homOfLE (hWF b i)).op (s b k) =
      w b i k • 𝓜.presheaf.map (homOfLE (hWF b i)).op (s b i))
    (hw3 : ∀ b i k, X.basicOpen (w b i k) = W b i ⊓ W b k) :
    ∃ (n : ℕ) (W' : Fin n → X.Opens) (_ : ∀ i, IsAffineOpen (W' i)) (_ : (⨆ i, W' i) = ⊤)
      (w' : ∀ i : Fin n, Fin n → Γ(X, W' i)),
      (∀ i, w' i i = 1) ∧
      (∀ i j k : Fin n,
        X.presheaf.map (homOfLE (inf_le_left : W' i ⊓ W' j ≤ W' i)).op (w' i k) =
          X.presheaf.map (homOfLE (inf_le_left : W' i ⊓ W' j ≤ W' i)).op (w' i j) *
            X.presheaf.map (homOfLE (inf_le_right : W' i ⊓ W' j ≤ W' j)).op (w' j k)) ∧
      (∀ i j : Fin n, X.basicOpen (w' i j) = W' i ⊓ W' j) := by
  classical
  have hext : ∀ ι : (Σ b : Fin r, Fin (q b)), ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ τ : ∀ b, Γ(𝓜, F b),
      τ ι.1 = s ι.1 ι.2 ∧
      ∀ b c, 𝓜.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (τ b) =
        X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (v b c) ^ k •
          𝓜.presheaf.map (homOfLE (inf_le_right : F b ⊓ F c ≤ F c)).op (τ c) :=
    fun ι => exists_forall_eq_pow_smul_of_basicOpen_eq_inf 𝓜 F hFc hFqs v hv1 hv2 hv3 ι.1 (s ι.1 ι.2)
  choose k₀ hk₀ using hext
  let K : ℕ := Finset.univ.sup k₀
  have hτ : ∀ ι : (Σ b : Fin r, Fin (q b)), ∃ τ : ∀ b, Γ(𝓜, F b), τ ι.1 = s ι.1 ι.2 ∧
      ∀ b c, 𝓜.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (τ b) =
        X.presheaf.map (homOfLE (inf_le_left : F b ⊓ F c ≤ F b)).op (v b c) ^ K •
          𝓜.presheaf.map (homOfLE (inf_le_right : F b ⊓ F c ≤ F c)).op (τ c) :=
    fun ι => hk₀ ι K (Finset.le_sup (f := k₀) (Finset.mem_univ ι))
  choose τ hτs hτc using hτ
  have hT : ∀ ι κ : (Σ b : Fin r, Fin (q b)), ∃ g : Γ(X, W ι.1 ι.2),
      g • 𝓜.presheaf.map (homOfLE (hWF ι.1 ι.2)).op (s ι.1 ι.2) =
        𝓜.presheaf.map (homOfLE (hWF ι.1 ι.2)).op (v ι.1 κ.1 • τ κ ι.1) :=
    fun ι κ => ((hs ι.1 ι.2).existsUnique (hWF ι.1 ι.2) le_rfl _).exists
  choose T hTeq using hT
  have P1 : ∀ ι, T ι ι = 1 := by
    intro ι
    apply eq_of_smul_eq_of_isFrameOn (hs ι.1 ι.2) (hWF ι.1 ι.2) le_rfl
    rw [hTeq, hv1, one_smul, one_smul, hτs]
  have P2 : ∀ ι κ μ : (Σ b : Fin r, Fin (q b)),
      X.presheaf.map (homOfLE (inf_le_left : W ι.1 ι.2 ⊓ W κ.1 κ.2 ≤ W ι.1 ι.2)).op (T ι μ) =
        X.presheaf.map (homOfLE (inf_le_left : W ι.1 ι.2 ⊓ W κ.1 κ.2 ≤ W ι.1 ι.2)).op (T ι κ) *
          X.presheaf.map (homOfLE (inf_le_right : W ι.1 ι.2 ⊓ W κ.1 κ.2 ≤ W κ.1 κ.2)).op (T κ μ) := by
    intro ι κ μ
    have hOa : W ι.1 ι.2 ⊓ W κ.1 κ.2 ≤ F ι.1 := inf_le_left.trans (hWF _ _)
    have hOb : W ι.1 ι.2 ⊓ W κ.1 κ.2 ≤ F κ.1 := inf_le_right.trans (hWF _ _)
    apply eq_of_smul_eq_of_isFrameOn (hs ι.1 ι.2) hOa inf_le_left
    have f1 := congrArg
      (𝓜.presheaf.map (homOfLE (inf_le_left : W ι.1 ι.2 ⊓ W κ.1 κ.2 ≤ W ι.1 ι.2)).op) (hTeq ι μ)
    have f2 := congrArg
      (𝓜.presheaf.map (homOfLE (inf_le_left : W ι.1 ι.2 ⊓ W κ.1 κ.2 ≤ W ι.1 ι.2)).op) (hTeq ι κ)
    have f3 := congrArg
      (𝓜.presheaf.map (homOfLE (inf_le_right : W ι.1 ι.2 ⊓ W κ.1 κ.2 ≤ W κ.1 κ.2)).op) (hTeq κ μ)
    have f4 := congrArg (𝓜.presheaf.map (homOfLE (le_inf hOa hOb)).op) (hτc κ ι.1 κ.1)
    have f5 := congrArg (𝓜.presheaf.map (homOfLE (le_inf hOa hOb)).op) (hτc μ ι.1 κ.1)
    have f6 := congrArg (X.presheaf.map (homOfLE (le_inf hOa hOb)).op) (hv2 ι.1 κ.1 μ.1)
    simp only [Scheme.Modules.map_smul, map_pow, map_mul, modules_map_homOfLE_map_homOfLE,
      presheaf_map_homOfLE_map_homOfLE, hτs] at f1 f2 f3 f4 f5 f6
    exact smul_eq_mul_smul_of_frame_relations f1 f2 f3 f4 f5 f6
  have hpow : ∀ (U : X.Opens) (f : Γ(X, U)), X.basicOpen (f ^ (K + 1)) = X.basicOpen f :=
    fun U f => Scheme.basicOpen_pow X f (Nat.succ_pos K)
  have P3 : ∀ ι κ : (Σ b : Fin r, Fin (q b)), X.basicOpen (T ι κ) = W ι.1 ι.2 ⊓ W κ.1 κ.2 := by
    intro ι κ
    have key : ∀ (j : Fin (q κ.1)) (x : X), x ∈ W ι.1 ι.2 → x ∈ W κ.1 j →
        (x ∈ X.basicOpen (T ι κ) ↔ x ∈ W κ.1 κ.2) := by
      intro j x hxι hxj
      obtain ⟨O, hOdef⟩ : ∃ O, O = W ι.1 ι.2 ⊓ W κ.1 j := ⟨_, rfl⟩
      have hOi : O ≤ W ι.1 ι.2 := hOdef.le.trans inf_le_left
      have hOj : O ≤ W κ.1 j := hOdef.le.trans inf_le_right
      have hOa : O ≤ F ι.1 := hOi.trans (hWF _ _)
      have hOb : O ≤ F κ.1 := hOj.trans (hWF _ _)
      have hxO : x ∈ O := by
        rw [hOdef]
        exact TopologicalSpace.Opens.mem_inf.2 ⟨hxι, hxj⟩
      obtain ⟨ρ, hρ, -⟩ :=
        (hs ι.1 ι.2).existsUnique hOa hOi (𝓜.presheaf.map (homOfLE hOb).op (s κ.1 j))
      obtain ⟨ρ', hρ', -⟩ :=
        (hs κ.1 j).existsUnique hOb hOj (𝓜.presheaf.map (homOfLE hOa).op (s ι.1 ι.2))
      have hunit : IsUnit ρ := by
        refine IsUnit.of_mul_eq_one_right ρ' (eq_of_smul_eq_of_isFrameOn (hs ι.1 ι.2) hOa hOi ?_)
        rw [mul_smul, hρ, hρ', one_smul]
      have h1 := congrArg (𝓜.presheaf.map (homOfLE hOi).op) (hTeq ι κ)
      have h2 := congrArg (𝓜.presheaf.map (homOfLE (le_inf hOa hOb)).op) (hτc κ ι.1 κ.1)
      have h3 := congrArg (𝓜.presheaf.map (homOfLE hOj).op) (hsw κ.1 j κ.2)
      simp only [Scheme.Modules.map_smul, map_pow, modules_map_homOfLE_map_homOfLE,
        presheaf_map_homOfLE_map_homOfLE, hτs] at h1 h2 h3
      have hTO : X.presheaf.map (homOfLE hOi).op (T ι κ) =
          X.presheaf.map (homOfLE hOa).op (v ι.1 κ.1) ^ (K + 1) *
            X.presheaf.map (homOfLE hOj).op (w κ.1 j κ.2) * ρ :=
        eq_of_smul_eq_of_isFrameOn (hs ι.1 ι.2) hOa hOi (smul_eq_coord_smul_of_frame_relations h1 h2 h3 hρ)
      have hD := congrArg (fun f : Γ(X, O) => x ∈ X.basicOpen f) hTO
      simp only [Scheme.basicOpen_res, Scheme.basicOpen_mul, hpow, Scheme.basicOpen_of_isUnit X hunit, hv3, hw3,
        TopologicalSpace.Opens.mem_inf, eq_iff_iff] at hD
      have hxa : x ∈ F ι.1 := hWF _ _ hxι
      have hxb : x ∈ F κ.1 := hWF _ _ hxj
      tauto
    have hTv : X.basicOpen (T ι κ) ≤ F κ.1 := by
      obtain ⟨cc, hcc, -⟩ := (hs ι.1 ι.2).existsUnique (hWF ι.1 ι.2) le_rfl
        (𝓜.presheaf.map (homOfLE (hWF ι.1 ι.2)).op (τ κ ι.1))
      have hTcc : T ι κ = X.presheaf.map (homOfLE (hWF ι.1 ι.2)).op (v ι.1 κ.1) * cc := by
        apply eq_of_smul_eq_of_isFrameOn (hs ι.1 ι.2) (hWF ι.1 ι.2) le_rfl
        rw [hTeq, mul_smul, hcc, Scheme.Modules.map_smul]
      rw [hTcc, Scheme.basicOpen_mul, Scheme.basicOpen_res, hv3]
      exact inf_le_left.trans (inf_le_right.trans inf_le_right)
    apply le_antisymm
    · intro x hx
      have hxι : x ∈ W ι.1 ι.2 := X.basicOpen_le (T ι κ) hx
      have hxb : x ∈ F κ.1 := hTv hx
      rw [← hWcov κ.1] at hxb
      obtain ⟨j, hxj⟩ := TopologicalSpace.Opens.mem_iSup.1 hxb
      exact TopologicalSpace.Opens.mem_inf.2 ⟨hxι, (key j x hxι hxj).1 hx⟩
    · intro x hx
      obtain ⟨hxι, hxk⟩ := TopologicalSpace.Opens.mem_inf.1 hx
      exact (key κ.2 x hxι hxk).2 hxk
  let e := Fintype.equivFin (Σ b : Fin r, Fin (q b))
  refine ⟨Fintype.card (Σ b : Fin r, Fin (q b)), fun n => W (e.symm n).1 (e.symm n).2, fun n => hWaff _ _, ?_,
    fun n m => T (e.symm n) (e.symm m), fun n => P1 _, fun n m l => P2 _ _ _, fun n m => P3 _ _⟩
  apply le_antisymm le_top
  intro x _
  have hx : x ∈ (⨆ b, F b) := by
    rw [hFcov]
    exact trivial
  obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  rw [← hWcov b] at hb
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hb
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨e ⟨b, i⟩, ?_⟩
  show x ∈ W (e.symm (e ⟨b, i⟩)).1 (e.symm (e ⟨b, i⟩)).2
  rw [Equiv.symm_apply_apply]
  exact hi

end HodgeLean.Foundations.Library.Families.RelativeAmpleCocycle
