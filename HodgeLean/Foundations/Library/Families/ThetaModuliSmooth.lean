module

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothProofs
public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothLifts

/-! # G34 HMOD.4, S1: the open small-lift statements behind smoothness of theta-type fine moduli

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.150 ("`ℳ = Γ(ℓ)\ℋ` is a smooth connected quasi-projective variety"). The
paper states smoothness and gives no deformation argument; the statements here are bookkeeping for the library route
`thetaTypeFineModuli_smooth_of_targets` (`ThetaModuliSmoothLifts.lean`), which fills the proof
`thetaTypeFineModuli_smooth_aux` (HMOD.4 under HMOD.1, U4b: `Smooth M.πM`). The targets are those of
`ThetaModuliSmoothDefs`, unchanged.

- `polarisedAbelianScheme_lift_of_abelian_lift` (S1-D2p): a smooth proper lift of the abelian scheme with a lift of
  the line bundle gives a polarised abelian scheme over `T'` of which `X` is the pullback.
- `abelianScheme_smallLift`, `lineBundle_smallLift` (S1-A1, S1-A2), which give the C-chain output `abelianSmallLifts`
  through `abelianSmallLifts_of_targets`. The smooth-lift criterion is
  `ArtinianLiftingCriterionTargetChecks.formallySmooth_stalkMap_of_forall_small_lift_target_check`, and uniqueness of
  the fine moduli is `satisfying_isFineModuli_unique` (`ThetaModuliSmoothUnique.lean`). Claimed: the implications as
  stated. Not claimed: the degenerate case `∏ δ ≠ N + 1` of `thetaTypeFineModuli_smooth_aux`, or anything about the
  `O`-structure.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

/-- **S1-D2p.** Bookkeeping: paper silent (G34 v1.5 §2.2 subsec:moduli l.150 asserts smoothness only). A smooth
proper lift `Y` over `T'` of the abelian scheme of `X`, with an invertible lift of `X.pol`, gives a polarised abelian
scheme over `T'` of which `X` is the pullback. The target carries `[Nontrivial T]`.

Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Lemma 2.2.2.1, Cor. 2.2.2.2 and
Prop. 2.2.2.5 (citation not checked against the text); Sernesi, *Deformations of Algebraic Schemes* (2006), Thm. 4.2.5
(citation not checked against the text). -/
theorem polarisedAbelianScheme_lift_of_abelian_lift : polarisedAbelianScheme_lift_of_abelian_lift_target :=
  polarisedAbelianScheme_lift_of_abelian_lift_aux

/- An abelian lift with a lift of the line bundle gives a polarised abelian scheme over `T'`. -/
example {g d n : ℕ} (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
    [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (X : PolarisedAbelianScheme g d n T) (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T'))
    (gY : X.A ⟶ Y) (hpb : CategoryTheory.IsPullback gY X.f fY (Spec.map (CommRingCat.ofHom (π : T' →+* T))))
    (hsm : Smooth fY) (hpr : IsProper fY) (polY : Y.Modules) (hinv : Scheme.Modules.IsInvertible polY)
    (hpol : Nonempty ((Scheme.Modules.pullback gY).obj polY ≅ X.pol)) :
    ∃ X' : PolarisedAbelianScheme g d n T', PolarisedAbelianScheme.IsPullback (π : T' →+* T) X' X :=
  polarisedAbelianScheme_lift_of_abelian_lift T' T π hπ hsmall X Y fY gY hpb hsm hpr polY hinv hpol

/-- **S1-A1 ([Lan] Prop. 2.2.4.1).** Bookkeeping: paper silent (G34 v1.5 §2.2 subsec:moduli l.150 asserts
smoothness only). Along a small surjection `T' ⟶ T` of Artinian local `ℂ`-algebras with residue field `ℂ`, the
abelian scheme of every polarised abelian scheme over `T` has a smooth proper lift to `T'`.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.2.4.1 (checked against
source, as recorded on the main target). -/
theorem abelianScheme_smallLift (g d n : ℕ) : abelianScheme_smallLift_target g d n :=
  abelianScheme_smallLift_aux g d n

/- The abelian scheme of a polarised abelian scheme over `T` lifts to `T'`. -/
example {g d n : ℕ} (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
    [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥) (X : PolarisedAbelianScheme g d n T) :
    ∃ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T')) (gY : X.A ⟶ Y),
      CategoryTheory.IsPullback gY X.f fY (Spec.map (CommRingCat.ofHom (π : T' →+* T))) ∧
        Smooth fY ∧ IsProper fY :=
  abelianScheme_smallLift g d n T' T π hπ hres hsmall X

/-- **S1-A2 ([Lan] Prop. 2.2.4.4 and Cor. 2.2.4.5).** Bookkeeping: paper silent (G34 v1.5 §2.2 subsec:moduli
l.150 asserts smoothness only). Along the same small surjections, if the abelian scheme of `X` has a smooth proper
lift, then some smooth proper lift carries an invertible lift of `X.pol`.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.2.4.4 and Cor. 2.2.4.5
(checked against source, as recorded on the main target). -/
theorem lineBundle_smallLift (g d n : ℕ) : lineBundle_smallLift_target g d n :=
  lineBundle_smallLift_aux g d n

/- With S1-A1, some smooth proper lift carries a lift of the line bundle. -/
example {g d n : ℕ} (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
    [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥) (X : PolarisedAbelianScheme g d n T) :
    ∃ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T')) (gY : X.A ⟶ Y),
      CategoryTheory.IsPullback gY X.f fY (Spec.map (CommRingCat.ofHom (π : T' →+* T))) ∧
        Smooth fY ∧ IsProper fY ∧
        ∃ polY : Y.Modules, Scheme.Modules.IsInvertible polY ∧
          Nonempty ((Scheme.Modules.pullback gY).obj polY ≅ X.pol) :=
  lineBundle_smallLift g d n T' T π hπ hres hsmall X (abelianScheme_smallLift g d n T' T π hπ hres hsmall X)

/-- **The C-chain output at `O = ℤ` (S1-Z1 input `hGM`).** Bookkeeping: paper silent (G34 v1.5 §2.2 subsec:moduli
l.150 asserts smoothness only). Along every small surjection of Artinian local `ℂ`-algebras with residue field `ℂ`,
the abelian scheme of a polarised abelian scheme has a smooth proper lift carrying an invertible lift of the line
bundle; the body composes S1-A1 and S1-A2 through `abelianSmallLifts_of_targets`.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.1.2.2, Prop. 2.2.4.1, Prop.
2.2.4.4 and Cor. 2.2.4.5 (as recorded on the main definition `AbelianSmallLifts`). -/
theorem abelianSmallLifts (g d n : ℕ) : AbelianSmallLifts g d n :=
  abelianSmallLifts_of_targets (abelianScheme_smallLift g d n) (lineBundle_smallLift g d n)

/- With S1-D1 and S1-D2p, the C-chain output gives small lifts of theta-type objects. -/
example {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hD1 : thetaTypeLocally_of_small_lift_target) :
    SatisfyingHasSmallLifts g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) :=
  satisfying_hasSmallLifts_thetaType δ hD1
    polarisedAbelianScheme_lift_of_abelian_lift (abelianSmallLifts g (N + 1) n)

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
