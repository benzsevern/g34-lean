module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSpecializationDefs

/-! # The pointed principal restriction of the A7 chart -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open HodgeLean.Papers
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap (A3MarkedPivots orderedMark)
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)
open scoped Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "N(" b ")" => GraphCubeFrameData.n (graphCubeFrameAt b)
local notation "X(" b ")" => degreeProjectiveSpace (N(b))
local notation "loc(" R ", " s ")" => IsScalarTower.toAlgHom ℂ R (Localization.Away s)
local notation "spec(" a ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))
local notation "Model" => (Fin (4 ^ 2) → ℂ)
local notation "p(" b ", " S ")" => pullback.snd (Over.hom (X(b))) (Over.hom (coefficientSpec S))
local notation "f₀(" b ", " A ")" =>
  (Scheme.IdealSheafData.subschemeι (RetainedCubicFlatChart.J A) ≫
    p(b, Localization.Away (RetainedCubicFlatChart.s A)))
local notation "projection(" b ", " J ", " S ")" => (Scheme.IdealSheafData.subschemeι J ≫ p(b, S))
local notation "Tests(" q ", " s ")" => {w : _ // q w s ≠ 0}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The four conditions of FLT's pointed locus at a geometric affine test.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
and §6 (thm:transfer), TeX line 369, checked against source. -/
def PointedGeometricFibre {S K : Type} [CommRing S] [Field K]
    {Y : Scheme} (f : Y ⟶ Spec ↧S) (x : S →+* K) : Prop :=
  let t := Spec.map (CommRingCat.ofHom x)
  Smooth (pullback.snd f t) ∧ IrreducibleSpace ↥(pullback f t) ∧
    topologicalKrullDim ↥(pullback f t) = 8 ∧ Nonempty (RelativeGroupLaw K (pullback.snd f t))

/-- The same A7 model, ambient marks and fibre maps on a second principal open.
The coefficient ring uses a single denominator over the original chart.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
and §6 (thm:transfer), TeX line 369, checked against source. -/
structure PointedGoodChart
    {b : wtr_Domain 4} {d k n : ℕ}
    {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀}
    {i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k}
    (A : RetainedCubicFlatChart A₃ i)
    (F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ)
    (e₀ : ∀ w : Tests(q₀, A.s), (F w.val).A ≅ pullback (f₀(b, A)) (spec(A.q' w)))
    (r : Localization.Away A.s) where
  numerator : R₀
  numerator_eq : loc(R₀, A.s) numerator = r
  localize : Localization.Away A.s →ₐ[ℂ] Localization.Away (A.s * numerator)
  localize_comp : localize.comp (loc(R₀, A.s)) = loc(R₀, A.s * numerator)
  U : TopologicalSpace.Opens W₀
  U_eq : (U : Set W₀) = {w | q₀ w (A.s * numerator) ≠ 0}
  centre_mem : w₀ ∈ U
  forget : U → Tests(q₀, A.s)
  forget_val : ∀ w, (forget w).val = w.val
  eval : U → Localization.Away (A.s * numerator) →ₐ[ℂ] ℂ
  holomorphic : ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : U ↦ eval w x)
  J : (Product (X(b)) (coefficientSpec (Localization.Away (A.s * numerator)))).IdealSheafData
  J_eq : J = A.J.comap (productMap (X(b)) (coefficientSpecMap localize))
  toRaw : J.subscheme ⟶ A.J.subscheme
  familyPullback : IsPullback toRaw (J.subschemeι ≫ p(b, Localization.Away (A.s * numerator)))
    (f₀(b, A)) (spec(localize))
  flat : Flat (J.subschemeι ≫ p(b, Localization.Away (A.s * numerator)))
  finitePresentation : LocallyOfFinitePresentation (J.subschemeι ≫
    p(b, Localization.Away (A.s * numerator)))
  toRaw_embedded : toRaw ≫ A.J.subschemeι =
    J.subschemeι ≫ productMap (X(b)) (coefficientSpecMap localize)
  embedding : J.subscheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N(b) + 1))
    (Localization.Away (A.s * numerator)))
  embedding_closed : IsClosedImmersion embedding
  embedding_over : embedding ≫ ProjSpace.π (Localization.Away (A.s * numerator)) (N(b)) =
    J.subschemeι ≫ p(b, Localization.Away (A.s * numerator))
  embedding_toAmbient : embedding ≫ ProjSpace.map ℂ (Localization.Away (A.s * numerator)) (N(b)) =
    J.subschemeι ≫ pullback.fst (X(b)).hom (coefficientSpec (Localization.Away (A.s * numerator))).hom
  η : Fin 17 → (Spec ↧(Localization.Away (A.s * numerator)) ⟶
    Product (X(b)) (coefficientSpec (Localization.Away (A.s * numerator))))
  η_section : ∀ j, η j ≫ p(b, Localization.Away (A.s * numerator)) = 𝟙 _
  η_restricted : ∀ j,
    η j ≫ productMap (X(b)) (coefficientSpecMap localize) = spec(localize) ≫ A.η j
  zero : SchemeHomOver (𝟙 (Spec ↧(Localization.Away (A.s * numerator))))
    (J.subschemeι ≫ p(b, Localization.Away (A.s * numerator)))
  e : ∀ w, (F (forget w).val).A ≅ pullback (J.subschemeι ≫
    p(b, Localization.Away (A.s * numerator))) (spec(eval w))
  e_over : ∀ w, (e w).hom ≫
    pullback.snd (projection(b, J, Localization.Away (A.s * numerator))) (spec(eval w)) =
      (F (forget w).val).f
  e_restricted : ∀ w, (e w).hom ≫
    pullback.fst (projection(b, J, Localization.Away (A.s * numerator))) (spec(eval w)) ≫ toRaw =
    (e₀ (forget w)).hom ≫ pullback.fst (f₀(b, A)) (spec(A.q' (forget w)))
  e_marks : ∀ w j, orderedMark (F (forget w).val) j ≫ (e w).hom ≫
    pullback.fst (projection(b, J, Localization.Away (A.s * numerator))) (spec(eval w)) ≫
      J.subschemeι = spec(eval w) ≫ η j

namespace PointedGoodChart

variable {b : wtr_Domain 4} {d k n : ℕ}
    {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀}
    {i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k}
    {A : RetainedCubicFlatChart A₃ i}
    {F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ}
    {e₀ : ∀ w : Tests(q₀, A.s), (F w.val).A ≅ pullback (f₀(b, A)) (spec(A.q' w))}
    {r : Localization.Away A.s} (G : PointedGoodChart A F e₀ r)

/-- The coefficient ring with the two restrictions combined in one denominator.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
and §6 (thm:transfer), TeX line 369, checked against source. -/
abbrev ring := Localization.Away (A.s * G.numerator)

/-- The localized embedding.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
and §6 (thm:transfer), TeX line 369, checked against source. -/
abbrev ι := G.J.subschemeι

/-- The localized structural map.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
and §6 (thm:transfer), TeX line 369, checked against source. -/
abbrev f := G.ι ≫ p(b, G.ring)

/-- The affine test at a retained period.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
and §6 (thm:transfer), TeX line 369, checked against source. -/
abbrev t (w : G.U) := spec(G.eval w)

/-- The same A7 fibre inclusion into the localized family.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
and §6 (thm:transfer), TeX line 369, checked against source. -/
abbrev j (w : G.U) := (G.e w).hom ≫ pullback.fst G.f (G.t w)

end PointedGoodChart

#print axioms PointedGeometricFibre
#print axioms PointedGoodChart


end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
