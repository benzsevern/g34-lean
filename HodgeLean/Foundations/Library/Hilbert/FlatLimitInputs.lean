module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.FlatLimitInputsProofs
public import HodgeLean.Foundations.Library.Hilbert.ValuationRingImageFlat
public import HodgeLean.Foundations.Library.Hilbert.FlatBaseChangeImage
public import HodgeLean.Foundations.Library.Hilbert.SaturatedHomogenization
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.FiniteType
public import Mathlib.RingTheory.RingHom.Flat

/-! # Stacks 053E over a valuation ring, algebraic and scheme forms (H-hilb unit U5, body V1)

PAPER: weil-qsqrt3-v1.5.tex l.357 (relative Hilbert schemes, citing Voisin II §3.3.2 pp.90-94).
Paper silent; standard source Stacks Project Tag 053E (More on Algebra, Lemma 15.26.6: a
flat finite type algebra over a valuation ring is finitely presented), checked against source.

Stacks 053E is library-scale; it is split along the Stacks proof into two one-step statements:
* `homogenization_of_saturated` (filled, `SaturatedHomogenization`): a saturated ideal of
  `A[x₁, …, xₙ]` is the dehomogenization of a saturated homogeneous ideal of `A[x₀, …, xₙ]`;
* `homogeneous_ideal_fg_of_flat` (filled, body in `FlatLimitInputsProofs`): over a local ring, a
  homogeneous ideal with flat quotient is finitely generated (Stacks 053C).

Assembled here:
* `valuationRing_finitePresentation_of_flat` (filled from the two): Stacks 053E;
* `locallyOfFinitePresentation_of_flat_of_valuationRing` (filled): its scheme form.

With `ker_pullback_snd_of_flat` (`FlatBaseChangeImage`) and `flat_ker_subschemeι_of_valuationRing`
(`ValuationRingImageFlat`), both filled, these carry the U5 body V1
(`GrassmannianHilbertClosedProofs.valuationRing_flatLimit_aux`): the flat limit of a closed
subscheme of `ℙⁿ_K` is its scheme-theoretic image in `ℙⁿ_R`. No open input remains in this unit.
Not claimed: any statement over a non-valuation base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

universe u v

namespace HodgeLean.Foundations.Library.Hilbert

/-- Stacks 053C for a cyclic module: over a local ring `A`, a homogeneous ideal `H` of
`A[x₁, …, xₙ]` (standard grading) with `A`-flat quotient is finitely generated.
Source: Stacks Project (2026 online version), Tag 053C (More on Algebra, Lemma 15.26.3, applied to
the finite graded module `A[x]/H`; finite presentation of `A[x]/H` gives `H` finitely generated),
checked against source. -/
theorem homogeneous_ideal_fg_of_flat (A : Type u) [CommRing A] [IsLocalRing A] (n : ℕ)
    (H : Ideal (MvPolynomial (Fin n) A))
    (hH : ∀ p ∈ H, ∀ d, MvPolynomial.homogeneousComponent d p ∈ H)
    [Module.Flat A (MvPolynomial (Fin n) A ⧸ H)] : H.FG :=
  FlatLimitInputsProofs.homogeneous_ideal_fg_of_flat_aux A n H hH

/-- A flat algebra of finite type over a valuation ring is of finite presentation: write it as
`R[x]/I`; `I` is saturated (flat over a domain is torsion-free), so it is the dehomogenization of a
saturated homogeneous ideal `H` (`homogenization_of_saturated`); `R[x₀, x]/H` is torsion-free, hence
flat over the valuation ring `R`, so `H` is finitely generated (`homogeneous_ideal_fg_of_flat`), and
so is `I`.
Source: Stacks Project (2026 online version), Tag 053E (More on Algebra, Lemma 15.26.6), checked
against source, and Raynaud-Gruson, Critères de platitude et de projectivité, Invent. Math. 13
(1971), Part I, Cor. 3.4.7, citation not checked against the text. -/
theorem valuationRing_finitePresentation_of_flat (R : Type u) (B : Type v) [CommRing R]
    [IsDomain R] [ValuationRing R] [CommRing B] [Algebra R B] [Module.Flat R B]
    [Algebra.FiniteType R B] : Algebra.FinitePresentation R B := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  have hsat : ∀ a ∈ nonZeroDivisors R, ∀ p, C a * p ∈ RingHom.ker f.toRingHom →
      p ∈ RingHom.ker f.toRingHom := by
    intro a ha p hp
    rw [RingHom.mem_ker] at hp ⊢
    have h1 : a • f p = a • 0 := by
      rw [smul_zero, Algebra.smul_def, ← f.commutes, ← map_mul, MvPolynomial.algebraMap_eq]
      exact hp
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors ha h1
  obtain ⟨H, hHhom, hHsat, hHmap⟩ := homogenization_of_saturated R n _ hsat
  haveI : Module.Flat R (MvPolynomial (Fin (n + 1)) R ⧸ H) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot, Module.isTorsionFree_iff_smul_eq_zero]
    intro a q hq
    by_cases ha : a = 0
    · exact Or.inl ha
    refine Or.inr ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.algebraMap_eq] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hHsat a (mem_nonZeroDivisors_of_ne_zero ha) p hq
  have hHfg := homogeneous_ideal_fg_of_flat R (n + 1) H hHhom
  have hIfg : (RingHom.ker f.toRingHom).FG := hHmap ▸ hHfg.map _
  exact ⟨n, f, hf, hIfg⟩

/-- A flat morphism locally of finite type to the spectrum of a valuation ring is locally of finite
presentation. Source: Stacks Project (2026 online version), Tag 053E, scheme form, citation not
checked against the text. -/
theorem locallyOfFinitePresentation_of_flat_of_valuationRing (R : Type u) [CommRing R]
    [IsDomain R] [ValuationRing R] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of R))
    [Flat p] [LocallyOfFiniteType p] : LocallyOfFinitePresentation p := by
  refine HasRingHomProperty.of_source_openCover (P := @LocallyOfFinitePresentation)
    X.affineCover fun i => ?_
  have hfl : ((X.affineCover.f i ≫ p).appTop).hom.Flat :=
    HasRingHomProperty.appTop @Flat _ inferInstance
  have hft : ((X.affineCover.f i ≫ p).appTop).hom.FiniteType :=
    HasRingHomProperty.appTop @LocallyOfFiniteType _ inferInstance
  rw [← RingHom.RespectsIso.cancel_left_isIso RingHom.finitePresentation_respectsIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv]
  rw [← RingHom.RespectsIso.cancel_left_isIso RingHom.Flat.respectsIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv] at hfl
  rw [← RingHom.RespectsIso.cancel_left_isIso RingHom.finiteType_respectsIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv] at hft
  set φ := ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (X.affineCover.f i ≫ p).appTop).hom
  letI := φ.toAlgebra
  have : Module.Flat R Γ(X.affineCover.X i, ⊤) := hfl
  have : Algebra.FiniteType R Γ(X.affineCover.X i, ⊤) := hft
  exact valuationRing_finitePresentation_of_flat R Γ(X.affineCover.X i, ⊤)

#print axioms homogeneous_ideal_fg_of_flat
#print axioms valuationRing_finitePresentation_of_flat
#print axioms locallyOfFinitePresentation_of_flat_of_valuationRing

end HodgeLean.Foundations.Library.Hilbert
