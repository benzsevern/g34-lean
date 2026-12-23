module

public import HodgeLean.Foundations.Library.Families.WeilModuliU4Proofs

/-! # U4 (W2b): Weil structures extend over a DVR, and a scheme representing them is universally closed

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150 (ℳ = Γ(ℓ)\ℋₙ, a fine moduli space of Weil-type polarized
abelian varieties with level structure); checked against source, not re-read here.

- `weilStructure_exists_isPullback_algebraMap_of_isDiscreteValuationRing`: over a discrete valuation ring `𝒪` with
  fraction field `K`, a Weil structure on the base change `XK` of `X𝒪` to `K` is the base change of a Weil structure on
  `X𝒪`.
- `weilStructure_universallyClosed_of_represents`: if `ζ : Z ⟶ Spec R` with the point map `ptZ` represents Weil
  structures on base changes of `X` (`WeilStructure.Represents`), `R` is a finitely generated `ℤ`-algebra, and `ζ` is
  quasi-compact and locally of finite type, then `ζ` is universally closed.

The consumer is the W2 body.

Scope. Claimed: existence of the extension over a DVR (not its uniqueness, which holds by the uniqueness clause of the
Néron extension but is not needed by the consumer), and universal closedness of a representing scheme. Not claimed:
anything about the existence of a Weil structure or of a representing scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuli

/-- U4 / W2b.1: Weil structures extend over a discrete valuation ring from its fraction field.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm. `AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_isPullback_algebraMap_of_isDiscreteValuationRing.lean`
l.13; statement checked against source), adapted from `QMStructure` to W1's `WeilStructure`, with the action extended by
the adapted Thm. `CerednikDrinfeld.QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle` (l.12), the
trace condition by the adapted Thm. `CerednikDrinfeld.QM.trace_eq_of_smooth_of_isCommutative_of_forall_injective_trace_eq`
(l.11), and the Rosati and symmetry conditions by FLT's Thm.
`GoodReductionJacobian.RelativeGroupLaw.rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing` and Thm.
`AlgebraicGeometry.Polarisation.LocIsoOnBase.of_pullback_of_isPullback_of_injective` (ported). -/
theorem weilStructure_exists_isPullback_algebraMap_of_isDiscreteValuationRing (O : Type) [CommRing O]
    (star : O → O) (sig : ℕ) {g d n : ℕ} (hn : 3 ≤ n)
    (𝒪 : Type) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] (K : Type) [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (X𝒪 : PolarisedAbelianScheme g d n 𝒪) (XK : PolarisedAbelianScheme g d n K)
    (hbc : PolarisedAbelianScheme.IsPullback (algebraMap 𝒪 K) X𝒪 XK) (wK : WeilStructure O star sig XK) :
    ∃ w𝒪 : WeilStructure O star sig X𝒪, WeilStructure.IsPullback (algebraMap 𝒪 K) w𝒪 wK :=
  HodgeLean.Foundations.Library.Families.WeilModuliU4Proofs.weilStructure_exists_isPullback_algebraMap_of_isDiscreteValuationRing_aux
    O star sig hn 𝒪 K hn' X𝒪 XK hbc wK

/-- U4 / W2b: a representing scheme of finite type over a finitely generated `ℤ`-algebra is universally closed.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm. `AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.universallyClosed_of_represents_of_finiteType`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_universallyClosed_of_represents_of_finiteType.lean`
l.13; statement checked against source), adapted from `QMStructure` to W1's `WeilStructure`, with the three
representability clauses bundled as `WeilStructure.Represents` and without the quaternion data (`q`, `q'`, `hB`, `Λ`,
`μ`, `β`); the DVR criterion is FLT's Thm.
`AlgebraicGeometry.universallyClosed_of_forall_isDiscreteValuationRing_finite_residueField_hasLift` (ported). -/
theorem weilStructure_universallyClosed_of_represents (O : Type) [CommRing O] (star : O → O) (sig : ℕ)
    {g d n : ℕ} (hn : 3 ≤ n) (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] (hn' : IsUnit ((n : ℕ) : R))
    (X : PolarisedAbelianScheme g d n R) (Z : Scheme.{0}) (ζ : Z ⟶ Spec (CommRingCat.of R))
    (ptZ : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T),
      PolarisedAbelianScheme.IsPullback φ X X' → WeilStructure O star sig X' →
        SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ)
    (hrep : WeilStructure.Represents O star sig X ζ ptZ) (hqc : QuasiCompact ζ)
    (hlft : LocallyOfFiniteType ζ) : UniversallyClosed ζ :=
  HodgeLean.Foundations.Library.Families.WeilModuliU4Proofs.weilStructure_universallyClosed_of_represents_aux
    O star sig hn R hn' X Z ζ ptZ hrep hqc hlft

end HodgeLean.Foundations.Library.Families.WeilModuli

end
