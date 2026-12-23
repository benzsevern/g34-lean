module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSpecializationProofs

/-! # G34 C1.3(a), A7 — specialization of the kept cubic fibres

Implication from the detecting marked coefficients and evaluated degree ideal
to a projective flat shrink and the marked embedded fibre isomorphisms.
The relative group law and factorization of ambient sections enter in assembly.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "N(" b ")" => GraphCubeFrameData.n (graphCubeFrameAt b)
local notation "X(" b ")" => degreeProjectiveSpace (GraphCubeFrameData.n (graphCubeFrameAt b))
local notation "loc(" s ")" => IsScalarTower.toAlgHom ℂ _ (Localization.Away s)
local notation "spec(" a ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))

/-- Restrict the flat tautological ideal and the seventeen ambient sections
to a single detecting principal neighborhood of the centre.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
and §6 (thm:transfer), TeX lines 368–371, checked against source. -/
theorem retainedCubic_exists_flatChart
    {b : wtr_Domain 4} {d k : ℕ} (hd : 0 < d)
    {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀] [Algebra.FiniteType ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    (A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀) (i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k)
    (hcont : ∀ r, Continuous (fun w : W₀ ↦ q₀ w r))
    (hI : ∀ w, grassmannianLocusDegreeIdeal (coefficientSpecMap (q₀ w) ≫ i) = retainedCubicIdeal (b := b) w.val)
    (hpoly : ∀ w, HasGeometricHilbertPolynomial (X(b)) (coefficientSpec ℂ) (projectiveDegreeTwist (N(b)))
      retainedCubicPolynomial (grassmannianLocusDegreeIdeal (coefficientSpecMap (q₀ w) ≫ i))) :
    Nonempty (RetainedCubicFlatChart A₃ i) :=
  G34RetainedCubicSpecializationProofs.retainedCubic_exists_flatChart_aux hd A₃ i hcont hI hpoly

/-- Use the same evaluated ideal to compare the prescribed framed fibre over
its base point, in the retained embedding and at all seventeen ordered marks.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
and §6 (thm:transfer), TeX lines 368–371, checked against source. -/
theorem retainedCubic_exists_markedEmbeddedFibres
    {b : wtr_Domain 4} {d k n : ℕ} {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀} {i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k}
    (A : RetainedCubicFlatChart A₃ i) (F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ)
    (δ : ∀ w, Over.mk (F w).f ≅ (boundary_g34_universalFamily.univ w.val.val).X)
    (hlabel : ∀ w j, orderedMark (F w) j ≫ (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val =
      retainedCubicMarkImage (b := b) n w.val j)
    (hp : ∀ w j, A₃.p w j = retainedCubicMarkImage (b := b) n w.val j) :
    let f := A.J.subschemeι ≫ pullback.snd (X(b)).hom (coefficientSpec (Localization.Away A.s)).hom
    ∃ e : ∀ w : {w : W₀ // q₀ w A.s ≠ 0}, (F w.val).A ≅ pullback f (spec(A.q' w)),
      (∀ w : {w : W₀ // q₀ w A.s ≠ 0}, (e w).hom ≫ pullback.snd f (spec(A.q' w)) = (F w.val).f) ∧
      (∀ w : {w : W₀ // q₀ w A.s ≠ 0}, (e w).hom ≫ pullback.fst f (spec(A.q' w)) ≫ A.J.subschemeι ≫
        pullback.fst (X(b)).hom (coefficientSpec (Localization.Away A.s)).hom =
        (δ w.val).hom.left ≫ retainedCubicImmersion (b := b) w.val.val) ∧
      ∀ (w : {w : W₀ // q₀ w A.s ≠ 0}) j, orderedMark (F w.val) j ≫ (e w).hom ≫ pullback.fst f (spec(A.q' w)) ≫
        A.J.subschemeι = spec(A.q' w) ≫ A.η j :=
  G34RetainedCubicSpecializationProofs.retainedCubic_exists_markedEmbeddedFibres_aux A F δ hlabel hp

example (b : wtr_Domain 4) : (degreeProjectiveSpace (N(b))).left = (X(b)).left := rfl

#print axioms retainedCubic_exists_flatChart
#print axioms retainedCubic_exists_markedEmbeddedFibres

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
