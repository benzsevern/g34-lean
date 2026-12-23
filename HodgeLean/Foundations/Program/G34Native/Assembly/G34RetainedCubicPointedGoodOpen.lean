module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicPointedGoodOpenProofs

/-! # C1.3 B1 — Zero and pointed good open

Implication from the marked A7 comparisons and the holomorphic coefficient
evaluations to the pointed principal localization of the same cubic.
Ordered level installation and comparison of the relative laws belong to
subsequent units.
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
local notation "loc(" s ")" => IsScalarTower.toAlgHom ℂ _ (Localization.Away s)
local notation "spec(" a ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))
local notation "Model" => (Fin (4 ^ 2) → ℂ)
local notation "p(" b ", " S ")" => pullback.snd (Over.hom (X(b))) (Over.hom (coefficientSpec S))
local notation "f₀(" b ", " A ")" =>
  (Scheme.IdealSheafData.subschemeι (RetainedCubicFlatChart.J A) ≫
    p(b, Localization.Away (RetainedCubicFlatChart.s A)))
local notation "Tests(" q ", " s ")" => {w : _ // q w s ≠ 0}

/-- Factor the unit mark through the retained cubic on a pointed good open.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
and §6 (thm:transfer), TeX line 369, checked against source. -/
theorem retainedCubic_pointedGoodOpen
    {b : wtr_Domain 4} {d k n : ℕ}
    {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀}
    {i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k}
    (A : RetainedCubicFlatChart A₃ i)
    (F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ)
    (e₀ : ∀ w : Tests(q₀, A.s), (F w.val).A ≅ pullback (f₀(b, A)) (spec(A.q' w)))
    (hhol : ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W₀ ↦ q₀ w x))
    (he₀ : ∀ w, (e₀ w).hom ≫ pullback.snd (f₀(b, A)) (spec(A.q' w)) = (F w.val).f)
    (hmarks : ∀ w j, orderedMark (F w.val) j ≫ (e₀ w).hom ≫
      pullback.fst (f₀(b, A)) (spec(A.q' w)) ≫ A.J.subschemeι = spec(A.q' w) ≫ A.η j)
    [Algebra.FiniteType ℂ R₀] :
    ∃ (r : Localization.Away A.s) (_ : A.q' ⟨w₀, A.centre⟩ r ≠ 0)
      (G : PointedGoodChart A F e₀ r),
      EvaluationsOver G.localize (fun w ↦ A.q' (G.forget w)) G.eval ∧
      (∀ x, (∀ w, G.eval w x = 0) → x = 0) ∧
      Smooth G.f ∧ IsProper G.f ∧ AbelianSchemePropertyBundle G.ring G.f ∧
      (∀ s, topologicalKrullDim ↥(G.f.base ⁻¹' {s}) = 8) ∧
      (∀ (K : Type) [Field K] [IsAlgClosed K] (x : G.ring →+* K), PointedGeometricFibre G.f x) ∧
      (G.zero.1 ≫ G.ι = G.η 0) ∧
      ∀ w, orderedMark (F (G.forget w).val) 0 ≫ G.j w = G.t w ≫ G.zero.1 :=
  G34RetainedCubicPointedGoodOpenProofs.retainedCubic_pointedGoodOpen_aux A F e₀ hhol he₀ hmarks

example : (AlgHom.id ℂ ℂ) (1 : ℂ) = 1 := rfl

#print axioms retainedCubic_pointedGoodOpen

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
