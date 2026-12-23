module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicPointedRestrictionProofs

/-! # Restrict the pointed A7 chart

Implication from the existing closed-incidence section and a prescribed
centre-retaining denominator to the marked restriction.
-/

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
local notation "Tests(" q ", " s ")" => {w : _ // q w s ≠ 0}

/-- Transport the marked A7 family and its unit along one principal restriction.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
and §6 (thm:transfer), TeX line 369, checked against source. -/
theorem retainedCubic_restrictPointedChart
    {b : wtr_Domain 4} {d k n : ℕ}
    {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀}
    {i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k}
    (A : RetainedCubicFlatChart A₃ i) (F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ)
    (e₀ : ∀ w : Tests(q₀, A.s), (F w.val).A ≅ pullback (f₀(b, A)) (spec(A.q' w)))
    (hhol : ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W₀ ↦ q₀ w x))
    (he₀ : ∀ w, (e₀ w).hom ≫ pullback.snd (f₀(b, A)) (spec(A.q' w)) = (F w.val).f)
    (hmarks : ∀ w j, orderedMark (F w.val) j ≫ (e₀ w).hom ≫
      pullback.fst (f₀(b, A)) (spec(A.q' w)) ≫ A.J.subschemeι = spec(A.q' w) ≫ A.η j)
    (num : R₀) (hnum : q₀ w₀ num ≠ 0)
    (z : SchemeHomOver (𝟙 _) (f₀(b, A))) (hz : z.1 ≫ A.J.subschemeι = A.η 0)
    [LocallyOfFinitePresentation (f₀(b, A))] :
    ∃ G : PointedGoodChart A F e₀ (loc(R₀, A.s) num), G.numerator = num ∧
      (∀ (w : G.U) (x : R₀), G.eval w (algebraMap R₀ G.ring x) = q₀ w.val x) ∧
      G.zero.1 ≫ G.ι = G.η 0 :=
  G34RetainedCubicPointedRestrictionProofs.retainedCubic_restrictPointedChart_aux
    A F e₀ hhol he₀ hmarks num hnum z hz

example (s : ℂ) : (algebraMap ℂ (Localization.Away s)) 1 = 1 := map_one _

#print axioms retainedCubic_restrictPointedChart

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
