module

public import HodgeLean.Foundations.Library.Families.ThetaFramedForget
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isFineModuli_quasiProjective
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isClosedImmersion_iff_isThetaAdapted
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_quasiProjective

/-! # HM-A2c-smcov: FLT's moduli satisfy the hypotheses of the smoothness inputs together

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.150 (ℳ with its universal abelian scheme, over `ℂ`).

`forgetFrameCover_hypotheses_at_flt_moduli_complex`: over `ℂ`, for every `3 ≤ n`, `δ` with `∏ δ = N + 1` and
frame-index equivalence `e`, FLT's framed fine moduli `H` (layer 50), its theta-adapted closed subscheme
`ι : Hθ ⟶ H` with the full point description (layer 50, both directions), FLT's theta-type fine moduli `M` (layer 52,
A1) and HM-A2c-2's forget-frame map `c : Over.mk (ι ≫ πH) ⟶ Over.mk πM` with its point identity
(`forgetFrame_classifyingMap`) exist together. These are exactly the hypotheses of `thetaTypeFineModuli_smooth`,
`forgetFrame_etale` and `forgetFrameCover_smooth` (`ForgetFrameCoverSmooth.lean`), so those statements are not
vacuous. This module imports only modules without proof.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families

/-- **FLT's moduli and the forget-frame map satisfy the smoothness inputs' hypotheses together.** Over `ℂ`, for
`3 ≤ n`, `∏ δ = N + 1` and a frame-index equivalence `e`, there are FLT's framed fine moduli `H`, a closed immersion
`ι : Hθ ⟶ H` whose affine points over `ptH S s X` exist exactly when `X` is theta-adapted, FLT's theta-type fine
moduli `M`, and a forget-frame map `c : Over.mk (ι ≫ πH) ⟶ Over.mk πM` with the point identity.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.2 subsec:moduli l.150 (checked against
source); FLT port at 6e837e75, `AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isFineModuli_quasiProjective`,
`AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isClosedImmersion_iff_isThetaAdapted` and
`AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective`
(statements checked against source); `forgetFrame_classifyingMap`. -/
theorem forgetFrameCover_hypotheses_at_flt_moduli_complex {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (hδd : ∏ i, δ i = N + 1) (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i))) (hn : 3 ≤ n) :
    ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of ℂ))
      (ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
        FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH)
      (Hθ : Scheme.{0}) (ι : Hθ ⟶ H) (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of ℂ))
      (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
          SchemeHomOver s πM),
      FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH ∧ IsClosedImmersion ι ∧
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
  exact ⟨H, πH, ptH, Hθ, ι, M, πM, pt, hH, hιc, fun S _ s X ↦ hιiff S s X, hM,
    Over.homMk c hcw, fun S _ s X hX y hy ↦ hc S s X hX y hy⟩

end HodgeLean.Foundations.Library.Families
