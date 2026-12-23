module

public import HodgeLean.Foundations.Program.G34Native.PrymCohomologyDefs
public import HodgeLean.Foundations.Program.G34Native.CurveSingularDeckNaturality
public import HodgeLean.Foundations.Program.G34Native.FactorProjectorAdjoint
public import HodgeLean.Foundations.Program.G34Native.PrintedPrimitiveElement
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromy

@[expose] public section

/-!
# The Prym quotient is the quotient by `ker N`

PAPER: weil-qsqrt3-v1.5.tex §4, def:pt l.187-190 and the proof of lem:weiltype l.202
(`H_1(A_σ, ℚ) = Kv ⊗_K M ≅ M`, `e` a rank-one idempotent fixed by the Rosati involution).

* R-e-1: `curveDeckHom b g` is the deck map `x ↦ g • x` of the compact curve `C_b`, and
  `curveH1Action b x = Σ_g x_g (g⁻¹)^*` is the action of `x ∈ ℚ[G]` on `H¹(C_b; ℚ)`. With `g⁻¹` it is
  multiplicative: `curveH1Action_mul`.
* R-e-2: the kernel of `prymCohomologyMk` at `b` is the kernel of the primitive numerator
  `N = printedPrimitiveElement` (unit R-c) acting on `H¹(C_b; ℚ)` (`prymCohomologyMk_eq_zero_iff`, at
  the actual family; its body `prymCohomologyMk_eq_zero_iff_of_coeff` takes any `n ∈ ℚ[G]` with the
  coefficients of `printedPrimitiveCoefficient`). The route: a class `α`
  dies in the quotient iff `μ_b α` vanishes on the saturation of `N H₁`, iff on `N H₁` (the target
  `ℚ` is torsion-free), iff `μ_b (Σ_g N(g) g^* α) = 0` (deck naturality of the period mark), and
  `Σ_g N(g) g^* = Σ_g N(g) (g⁻¹)^*` because `N(g⁻¹) = N(g)`.
-/

noncomputable section

open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.PrymCohomologyKernel

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBasePeriods)
open MarkedFullBasePrymTransport (numerator periods saturationMark)
open MarkedFullBasePrymDualRestriction (prymInclusion)
open PrymCohomology (geoCohomology geoDualMark prymCohomologyMk)

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

/-! ## R-e-1: the deck action on `H¹(C_b; ℚ)` -/

/-- The deck map `x ↦ g • x` of the compact curve `C_b` of the full-base family. Source: Farkas–Kra,
*Riemann Surfaces*, 2nd ed. (GTM 71, 1992), Ch. III (automorphisms of a compact Riemann surface act by
homeomorphisms; citation not checked against the text); `GaloisCurveCover.holomorphic_action`. -/
def curveDeckHom (b : boundary_punctured 17) (g : PrintedReflectionGroup) :
    TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C ⟶
      TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C :=
  TopCat.ofHom ⟨fun x ↦ g • x, ((MarkedFullBaseGlobalSheet.centreCover b).holomorphic_action g).continuous⟩

/-- The deck map of the identity is the identity. Source: Mathlib `one_smul`; Farkas–Kra, *Riemann
Surfaces*, 2nd ed. (1992), Ch. III (citation not checked against the text). -/
theorem curveDeckHom_one (b : boundary_punctured 17) : curveDeckHom b 1 = 𝟙 _ := by
  ext x
  exact one_smul PrintedReflectionGroup x

/-- Deck maps compose as the group acts: first `g`, then `h`, is `h * g`. Source: Mathlib `mul_smul`;
Farkas–Kra, *Riemann Surfaces*, 2nd ed. (1992), Ch. III (citation not checked against the text). -/
theorem curveDeckHom_comp (b : boundary_punctured 17) (g h : PrintedReflectionGroup) :
    curveDeckHom b g ≫ curveDeckHom b h = curveDeckHom b (h * g) := by
  ext x
  exact (mul_smul h g x).symm

/-- `g ↦ (g⁻¹)^*`, the left action of the deck group on `H¹(C_b; ℚ)` by pullback. Source: Hatcher,
*Algebraic Topology* (2002), §3.1 (functoriality of singular cohomology, citation not checked
against the text); `cohomologyMap_comp`, `cohomologyMap_id`. -/
def curveH1Rep (b : boundary_punctured 17) :
    PrintedReflectionGroup →* Module.End ℚ
      (Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1) where
  toFun g := cohomologyMap ℚ 1 (curveDeckHom b g⁻¹)
  map_one' := by
    show cohomologyMap ℚ 1 (curveDeckHom b 1⁻¹) = LinearMap.id
    rw [inv_one, curveDeckHom_one, cohomologyMap_id]
  map_mul' g h := by
    show cohomologyMap ℚ 1 (curveDeckHom b (g * h)⁻¹) =
      cohomologyMap ℚ 1 (curveDeckHom b g⁻¹) ∘ₗ cohomologyMap ℚ 1 (curveDeckHom b h⁻¹)
    rw [← cohomologyMap_comp, curveDeckHom_comp, mul_inv_rev]

/-- The action of `x = Σ_g x_g g ∈ ℚ[G]` on `H¹(C_b; ℚ)`: `Σ_g x_g (g⁻¹)^*`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (Grundlehren 302, 2004), §12.1
(the group algebra acting on a curve, citation not checked against the text). -/
def curveH1Action (b : boundary_punctured 17) (x : MonoidAlgebra ℚ PrintedReflectionGroup) :
    AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1 →ₗ[ℚ]
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1 :=
  ∑ g, x.coeff g • AlgebraicTopology.Singular.cohomologyMap ℚ 1 (curveDeckHom b g⁻¹)

/-- `curveH1Action b` is the algebra map `ℚ[G] → End(H¹(C_b; ℚ))` lifting `curveH1Rep b`.
Source: Mathlib `MonoidAlgebra.lift_apply`, `Finsupp.sum_fintype`. -/
theorem curveH1Action_eq_lift (b : boundary_punctured 17)
    (x : MonoidAlgebra ℚ PrintedReflectionGroup) :
    curveH1Action b x =
      MonoidAlgebra.lift ℚ (Module.End ℚ
        (Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1))
        PrintedReflectionGroup (curveH1Rep b) x := by
  rw [MonoidAlgebra.lift_apply]
  refine (Finsupp.sum_fintype x.coeff (fun a (c : ℚ) ↦ c • curveH1Rep b a) ?_).symm
  intro i
  exact zero_smul ℚ _

/-- **R-e-1.** The action of `ℚ[G]` on `H¹(C_b; ℚ)` is multiplicative. Source: Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), §12.1 (citation not checked against the text); Mathlib
`MonoidAlgebra.lift` (an algebra map). -/
theorem curveH1Action_mul (b : boundary_punctured 17) (x y : MonoidAlgebra ℚ PrintedReflectionGroup) :
    curveH1Action b (x * y) = curveH1Action b x ∘ₗ curveH1Action b y := by
  simp only [curveH1Action_eq_lift, map_mul, Module.End.mul_eq_comp]

/-! ## R-e-2: the kernel of the Prym projection -/

/-- A functional into a torsion-free module vanishes on the saturation of `range f` iff it vanishes
on `range f`. Source: Bourbaki, *Algebra*, Ch. VII (1981 ed.), §1 (torsion submodules, citation not
checked against the text); `b63l_saturation`. -/
theorem forall_saturation_range_eq_zero_iff {R M Q : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    (htf : ∀ (r : R) (q : Q), r ≠ 0 → r • q = 0 → q = 0)
    (f : M →ₗ[R] M) (φ : M →ₗ[R] Q) :
    (∀ y ∈ b63l_saturation (LinearMap.range f), φ y = 0) ↔ ∀ x, φ (f x) = 0 := by
  constructor
  · intro h x
    exact h (f x) ⟨1, one_ne_zero, by rw [one_smul]; exact LinearMap.mem_range_self f x⟩
  · intro h y hy
    obtain ⟨n, hn, hmem⟩ := hy
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hmem
    exact htf n (φ y) hn (by rw [← map_smul, ← hx, h x])

/-- `ℚ` is torsion-free as a `ℤ`-module.
Source: Mathlib `zsmul_eq_mul`, `Int.cast_ne_zero`. -/
theorem rat_eq_zero_of_int_smul_eq_zero (r : ℤ) (q : ℚ) (hr : r ≠ 0) (h : r • q = 0) : q = 0 :=
  (mul_eq_zero.mp ((zsmul_eq_mul _ _).symm.trans h)).resolve_left (Int.cast_ne_zero.mpr hr)

/-- A functional on the compact-curve periods kills every Prym period iff it kills the saturation
of the numerator image.
Source: `prymInclusion` (the saturation mark followed by the inclusion of the saturated sublattice). -/
theorem forall_prymInclusion_eq_zero_iff
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (φ : b2b_dual ((fullBasePeriods hcover hmono walks).fiber b)) :
    (∀ h, φ (prymInclusion hcover hmono walks b h) = 0) ↔
      ∀ y ∈ b63l_saturation (LinearMap.range (numerator hcover hmono walks b)), φ y = 0 := by
  constructor
  · intro H y hy
    have hy' : prymInclusion hcover hmono walks b ((saturationMark hcover hmono walks b).symm ⟨y, hy⟩) =
        y :=
      congrArg Subtype.val ((saturationMark hcover hmono walks b).apply_symm_apply ⟨y, hy⟩)
    rw [← hy']
    exact H _
  · intro H h
    exact H _ (saturationMark hcover hmono walks b h).2

/-- Step (i) of R-e-2: a class dies in the Prym quotient iff its period functional kills the
numerator image.
Source: `d1_LocalSystem.quotientMk_ker`, `forall_prymInclusion_eq_zero_iff`,
`forall_saturation_range_eq_zero_iff`. -/
theorem prymCohomologyMk_eq_zero_iff_numerator
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (α : (geoCohomology hcover hmono walks).fiber b) :
    prymCohomologyMk hcover hmono walks b α = 0 ↔
      ∀ x, geoDualMark hcover hmono walks b α (numerator hcover hmono walks b x) = 0 := by
  have hmem : prymCohomologyMk hcover hmono walks b α = 0 ↔
      α ∈ LinearMap.ker (dualRestrictionComp (fullBasePeriods hcover hmono walks)
        (periods hcover hmono walks) (prymInclusion hcover hmono walks)
        (geoCohomology hcover hmono walks) (geoDualMark hcover hmono walks) b) :=
    Submodule.Quotient.mk_eq_zero (LinearMap.ker (dualRestrictionComp
      (fullBasePeriods hcover hmono walks) (periods hcover hmono walks)
      (prymInclusion hcover hmono walks) (geoCohomology hcover hmono walks)
      (geoDualMark hcover hmono walks) b))
  exact hmem.trans (LinearMap.mem_ker.trans (LinearMap.ext_iff.trans
    ((forall_prymInclusion_eq_zero_iff hcover hmono walks b
        (geoDualMark hcover hmono walks b α)).trans
      (forall_saturation_range_eq_zero_iff rat_eq_zero_of_int_smul_eq_zero
        (numerator hcover hmono walks b) (geoDualMark hcover hmono walks b α)))))

/-- The period functional of the full-base family is the singular period marking of the curve.
Source: `h1DualMark_apply`, `singularH1Characters_coefficient` (both normalizations have
coefficient one). -/
theorem geoDualMark_apply_eq_curveSingularPeriods
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17)
    (α : Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1)
    (x : b3_periodLattice ℂ (MarkedFullBaseGlobalSheet.centreCover b).C) :
    geoDualMark hcover hmono walks b α x = curveSingularPeriods (MarkedFullBaseGlobalSheet.centreCover b) α x :=
  (HodgeLean.Foundations.Library.Topology.h1DualMark_apply _ α
    ((CommonPrymVariation.periodMark (MarkedFullBaseGlobalSheet.centreCover b)).symm x)).trans
    (singularH1Characters_coefficient _ α
      ((CommonPrymVariation.periodMark (MarkedFullBaseGlobalSheet.centreCover b)).symm x)).symm

/-- The singular period marking turns the group-ring endomorphism `Σ_g a_g g_*` of the periods
into `Σ_g a_g g^*` on `H¹`.
Source: `curveSingularPeriods_deck`; Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed.
(2004), §12.1 (citation not checked against the text). -/
theorem curveSingularPeriods_groupEnd {G : Type} [Group G] [Fintype G] {r : ℕ}
    (D : GaloisCurveCover G r) (a : G → ℤ) (α : Cohomology ℚ (TopCat.of D.C) 1)
    (x : b3_periodLattice ℂ D.C) :
    curveSingularPeriods D α (b4_groupEnd ℂ a x) =
      curveSingularPeriods D (∑ g, (a g : ℚ) • cohomologyMap ℚ 1
        (TopCat.ofHom ⟨fun c : D.C ↦ g • c, (D.holomorphic_action g).continuous⟩) α) x := by
  have hL : ∀ g, curveSingularPeriods D α (b4_latticeAct ℂ g x) =
      curveSingularPeriods D (cohomologyMap ℚ 1
        (TopCat.ofHom ⟨fun c : D.C ↦ g • c, (D.holomorphic_action g).continuous⟩) α) x :=
    fun g ↦ (curveSingularPeriods_deck D g α x).symm
  simp [b4_groupEnd, hL, zsmul_eq_mul]

/-- The numerator of the full-base family is `Σ_g N(g) g_*` on the periods of `C_b`.
Source: `MarkedFullBasePrymTransport.numerator`, `printedCurveFactor` (its `coefficient` field is
`printedPrimitiveCoefficient`). -/
theorem numerator_apply
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (x : (fullBasePeriods hcover hmono walks).fiber b) :
    numerator hcover hmono walks b x =
      b4_groupEnd ℂ (C := (MarkedFullBaseGlobalSheet.centreCover b).C) printedPrimitiveCoefficient x :=
  rfl

/-- Step (ii) of R-e-2: the period functional of `α` composed with the numerator is the period
functional of `Σ_g N(g) g^* α`.
Source: `curveSingularPeriods_groupEnd`, `geoDualMark_apply_eq_curveSingularPeriods`,
`numerator_apply`. -/
theorem geoDualMark_numerator
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17)
    (α : Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1)
    (x : (fullBasePeriods hcover hmono walks).fiber b) :
    geoDualMark hcover hmono walks b α (numerator hcover hmono walks b x) =
      geoDualMark hcover hmono walks b
        (∑ g, (printedPrimitiveCoefficient g : ℚ) • cohomologyMap ℚ 1 (curveDeckHom b g) α) x :=
  (geoDualMark_apply_eq_curveSingularPeriods hcover hmono walks b α
      (numerator hcover hmono walks b x)).trans
    ((curveSingularPeriods_groupEnd (MarkedFullBaseGlobalSheet.centreCover b)
        printedPrimitiveCoefficient α x).trans
      (geoDualMark_apply_eq_curveSingularPeriods hcover hmono walks b _ x).symm)

/-- For `n` with the coefficients of the primitive numerator, `curveH1Action b n` is
`Σ_g N(g) g^*`: reindex `g ↦ g⁻¹` and use `N(g⁻¹) = N(g)`.
Source: `printedPrimitiveCoefficient_inverse`; Mathlib `Equiv.sum_comp`. -/
theorem curveH1Action_apply_of_coeff (b : boundary_punctured 17)
    (n : MonoidAlgebra ℚ PrintedReflectionGroup)
    (hn : ∀ g, n.coeff g = (printedPrimitiveCoefficient g : ℚ))
    (α : Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1) :
    curveH1Action b n α =
      ∑ g, (printedPrimitiveCoefficient g : ℚ) • cohomologyMap ℚ 1 (curveDeckHom b g) α := by
  have h1 : curveH1Action b n α =
      ∑ g, (printedPrimitiveCoefficient g⁻¹ : ℚ) • cohomologyMap ℚ 1 (curveDeckHom b g⁻¹) α := by
    simp only [curveH1Action, LinearMap.sum_apply, LinearMap.smul_apply, hn,
      printedPrimitiveCoefficient_inverse]
  rw [h1]
  exact Equiv.sum_comp (Equiv.inv PrintedReflectionGroup)
    (fun g ↦ (printedPrimitiveCoefficient g : ℚ) • cohomologyMap ℚ 1 (curveDeckHom b g) α)

/-- **R-e-2 (for any `n` with the primitive numerator's coefficients).** A class of
`H¹(C_b; ℚ)` dies in the Prym quotient `prymCohomology` iff the primitive numerator kills it: the
Prym quotient is the quotient by `ker N`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §4, Definition `def:pt`
l.187–190 and the proof of Lemma `lem:weiltype` l.202 (`H_1(A_σ, ℚ) ≅ Hom_{K[G]}(V_σ, H_1)`, with
`e` fixed by the Rosati involution; checked against source). -/
theorem prymCohomologyMk_eq_zero_iff_of_coeff
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (n : MonoidAlgebra ℚ PrintedReflectionGroup)
    (hn : ∀ g, n.coeff g = (printedPrimitiveCoefficient g : ℚ))
    (α : (geoCohomology hcover hmono walks).fiber b) :
    prymCohomologyMk hcover hmono walks b α = 0 ↔ curveH1Action b n α = 0 := by
  have hβ := curveH1Action_apply_of_coeff b n hn α
  have hN : ∀ x, geoDualMark hcover hmono walks b α (numerator hcover hmono walks b x) =
      geoDualMark hcover hmono walks b (curveH1Action b n α) x := fun x ↦
    (geoDualMark_numerator hcover hmono walks b α x).trans
      (congrArg (fun β ↦ geoDualMark hcover hmono walks b β x) hβ.symm)
  refine (prymCohomologyMk_eq_zero_iff_numerator hcover hmono walks b α).trans ?_
  constructor
  · intro h
    exact (geoDualMark hcover hmono walks b).map_eq_zero_iff.mp
      (LinearMap.ext fun x ↦ (hN x).symm.trans (h x))
  · intro h x
    exact (hN x).trans
      (LinearMap.congr_fun ((geoDualMark hcover hmono walks b).map_eq_zero_iff.mpr h) x)

/-- **R-e-2.** At the actual family, a class of `H¹(C_b; ℚ)` dies in the Prym quotient
`prymCohomology` iff the primitive numerator `printedPrimitiveElement` (unit R-c) kills it: the Prym
quotient is the quotient by `ker N`. Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §4, Definition
`def:pt` l.187–190 and the proof of Lemma `lem:weiltype` l.202 (checked against source);
`prymCohomologyMk_eq_zero_iff_of_coeff`, `printedPrimitiveElement_coeff`. -/
theorem prymCohomologyMk_eq_zero_iff (walks : HasWalks (compactDeck (F))) (b : boundary_punctured 17)
    (α : (PrymCohomology.geoCohomology actualCover actualMonodromy walks).fiber b) :
    PrymCohomology.prymCohomologyMk actualCover actualMonodromy walks b α = 0 ↔
      curveH1Action b printedPrimitiveElement α = 0 :=
  prymCohomologyMk_eq_zero_iff_of_coeff actualCover actualMonodromy walks b printedPrimitiveElement
    printedPrimitiveElement_coeff α

end HodgeLean.Foundations.Program.G34Native.PrymCohomologyKernel

#print axioms HodgeLean.Foundations.Program.G34Native.PrymCohomologyKernel.curveDeckHom_comp
#print axioms HodgeLean.Foundations.Program.G34Native.PrymCohomologyKernel.curveH1Action_mul
#print axioms HodgeLean.Foundations.Program.G34Native.PrymCohomologyKernel.prymCohomologyMk_eq_zero_iff_of_coeff
#print axioms HodgeLean.Foundations.Program.G34Native.PrymCohomologyKernel.prymCohomologyMk_eq_zero_iff
