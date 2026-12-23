module

public import HodgeLean.Foundations.Library.Families.ForgetFrameCoverFLTWitness

/-! # The base of the theta cover is of finite type,
quasi-compact and separated

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150 (the moduli over `ℂ` is a quasi-projective variety);
checked against source. The base here is FLT's theta-adapted closed subscheme `Hθ` of FLT's framed fine moduli `H`,
not the paper's ℳ.
The witness drops them.

- `thetaCover_locallyOfFiniteType`, `thetaCover_quasiCompact`, `thetaCover_isSeparated` (instances): for a closed
  immersion `ι : Hθ ⟶ H` and `πH : H ⟶ S`, the structure map `(Over.mk (ι ≫ πH)).hom` is locally of finite type when
  `πH` is locally of finite presentation, quasi-compact when `πH` is, and separated when `πH` is. These are the
  hypotheses (`[LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom]`, `[QuasiCompact …]`, `[IsSeparated …]`) of
  `G34HModForgetFrameCarrier.g34HModFamilyFibreIso_forgetFrameCarrier` and of `forgetFrameCarrier`.
- `forgetFrameCover_baseInstances_at_flt_moduli_complex`: the joint witness
  `forgetFrameCover_hypotheses_at_flt_moduli_complex` with FLT's `IsSeparated πH`, `QuasiCompact πH`,
  `LocallyOfFinitePresentation πH` kept, and the three base hypotheses at its `ι ≫ πH`.

Scope: Mathlib's morphism properties and the ported FLT theorems only; this module imports no proof.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families

universe u

/-- **Binder 12: the theta cover's structure map is locally of finite type.** A closed immersion is locally of
finite type, locally of finite presentation implies locally of finite type, and the property is stable under
composition. Source: Hartshorne, *Algebraic Geometry* (1977), Ex. II.3.13(a), (c) (closed immersions are of
finite type; composition), citation not checked against the text; Mathlib
`AlgebraicGeometry.LocallyOfFiniteType` instances. -/
instance thetaCover_locallyOfFiniteType {S H Hθ : Scheme.{u}} {πH : H ⟶ S} (ι : Hθ ⟶ H)
    [LocallyOfFinitePresentation πH] [IsClosedImmersion ι] : LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom := by
  dsimp only [Over.mk_hom]
  infer_instance

/-- **Binder 13: the theta cover's structure map is quasi-compact.** A closed immersion is affine, hence
quasi-compact, and quasi-compactness is stable under composition. Source: Hartshorne, *Algebraic Geometry*
(1977), Ex. II.3.13(a) (a closed immersion is of finite type, so quasi-compact), citation not checked against
the text; Mathlib `AlgebraicGeometry.QuasiCompact` instances (`IsAffineHom`, composition). -/
instance thetaCover_quasiCompact {S H Hθ : Scheme.{u}} {πH : H ⟶ S} (ι : Hθ ⟶ H)
    [QuasiCompact πH] [IsClosedImmersion ι] : QuasiCompact (Over.mk (ι ≫ πH)).hom := by
  dsimp only [Over.mk_hom]
  infer_instance

/-- **Binder 14: the theta cover's structure map is separated.** A closed immersion is a monomorphism, hence
separated, and separatedness is stable under composition. Source: Hartshorne, *Algebraic Geometry* (1977),
Cor. II.4.6(a), (b) (closed immersions are separated; composition), citation not checked against the text;
Mathlib `AlgebraicGeometry.IsSeparated` instances (`isSeparated_of_mono`). -/
instance thetaCover_isSeparated {S H Hθ : Scheme.{u}} {πH : H ⟶ S} (ι : Hθ ⟶ H)
    [IsSeparated πH] [IsClosedImmersion ι] : IsSeparated (Over.mk (ι ≫ πH)).hom := by
  dsimp only [Over.mk_hom]
  infer_instance

/-- **FLT's moduli, the forget-frame map and the base hypotheses together.** The joint witness
`forgetFrameCover_hypotheses_at_flt_moduli_complex`, with FLT's separatedness, quasi-compactness and local finite
presentation of `πH` kept (they are dropped there), and the three base hypotheses at `ι ≫ πH`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 (checked against
source); FLT port at 6e837e75, `AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isFineModuli_quasiProjective`
and `AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isClosedImmersion_iff_isThetaAdapted` (statements
checked against source); `forgetFrame_classifyingMap`. -/
theorem forgetFrameCover_baseInstances_at_flt_moduli_complex {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (hδd : ∏ i, δ i = N + 1) (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i))) (hn : 3 ≤ n) :
    ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of ℂ))
      (ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
        FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH)
      (Hθ : Scheme.{0}) (ι : Hθ ⟶ H) (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of ℂ))
      (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
          SchemeHomOver s πM),
      FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH ∧ IsClosedImmersion ι ∧
      IsSeparated πH ∧ QuasiCompact πH ∧ LocallyOfFinitePresentation πH ∧
      LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom ∧ QuasiCompact (Over.mk (ι ≫ πH)).hom ∧
      IsSeparated (Over.mk (ι ≫ πH)).hom ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
        (X : FramedPolarisedAbelianScheme g N n S),
        X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1) ∧
      PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
        (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt ∧
      ∃ c : Over.mk (ι ≫ πH) ⟶ Over.mk πM,
        ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
          (X : FramedPolarisedAbelianScheme g N n S)
          (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
          (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
            y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1 := by
  have hN : N + 1 ≠ 0 := Nat.succ_ne_zero N
  have hprim := Complex.isPrimitiveRoot_exp (N + 1) hN
  have hn' : IsUnit ((n : ℕ) : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hd : IsUnit ((N + 1 : ℕ) : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hN)
  obtain ⟨ζ, hζ, hζu⟩ : ∃ ζ : ℂ, ζ ^ (N + 1) = 1 ∧ ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j) :=
    ⟨_, hprim.pow_eq_one, fun j hj0 hjN ↦
      isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt hj0.ne' hjN).symm)⟩
  obtain ⟨H, πH, ptH, hH, hsep, hqc, hfp, hAF, hQP⟩ :=
    FramedPolarisedAbelianScheme.exists_isFineModuli_quasiProjective g N n ℂ hn'
  obtain ⟨Hθ, ι, hιc, -, hιiff⟩ :=
    FramedPolarisedAbelianScheme.exists_isClosedImmersion_iff_isThetaAdapted g N n δ hδd e hn ℂ hn' hd
      ζ hζ hζu H πH ptH hH hsep hqc hfp hAF hQP
  obtain ⟨M, πM, pt, hM, -⟩ :=
    PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective g N n δ hδd hn
      ℂ hn' hd
  obtain ⟨c, hcw, hc⟩ := forgetFrame_classifyingMap δ hδd e ζ hζ hζu hH ι
    (fun S _ s X y hy ↦ (hιiff S s X).2 ⟨y, hy⟩) hM
  exact ⟨H, πH, ptH, Hθ, ι, M, πM, pt, hH, hιc, hsep, hqc, hfp, thetaCover_locallyOfFiniteType ι,
    thetaCover_quasiCompact ι, thetaCover_isSeparated ι, fun S _ s X ↦ hιiff S s X, hM,
    Over.homMk c hcw, fun S _ s X hX y hy ↦ hc S s X hX y hy⟩

end HodgeLean.Foundations.Library.Families

end
