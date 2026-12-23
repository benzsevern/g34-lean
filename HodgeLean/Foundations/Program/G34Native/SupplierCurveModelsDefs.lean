module

public import HodgeLean.Foundations.Program.G34Native.GaloisCurveCover
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.RiemannSurfaceQuotientDefs
public import HodgeLean.Adapters.CupProductOf
public import HodgeLean.Adapters.AbelianHomPullbackDefs

@[expose] public section

/-! # Algebraic curve models of a supplier's cyclic quotient tower on a Galois cover

For a Galois curve cover `C → ℙ¹` with group `G` and a supplier chart `S` (a subgroup
`S.H ≤ G` with a surjective character `S.χ : S.H → ℤ/m`), the record below stores smooth
projective algebraic curves `C₀`, `Y`, `Z` over `ℂ` whose complex points are the analytic
curves `C`, `C/ker χ`, `C/H`, the algebraic quotient maps `C₀ → Y → Z`, the residual cyclic
action of `H/ker χ` on `Y`, and the two degree-one pullback facts for `C₀ → Y`.

This is the curve-model part of G32's `s0_supplier_model_maps`, stated on a
`GaloisCurveCover` instead of the G32 family fibre. The Jacobian map and the deck
compatibility of that G32 statement are not part of this record.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Algebraic models of the cover, its quotient by `ker χ` and its quotient by `H`, with the
algebraic quotient maps, the residual cyclic action and the degree-one pullback facts of `C₀ → Y`.
The field names agree with the curve-model fields of `SupplierCyclicChartTower`. Source: G34 v1.5
(weil-qsqrt3-v1.5.tex), §4.1, TeX lines 228 and 251 (the curves `C' = C/ker χ` and `C/H'`; checked
against source); Schoen, Compositio Math. 65 (1988), §1; Miranda, Algebraic Curves and Riemann
Surfaces (1995), Ch. III, Theorem 3.4 and Ch. VII (Riemann surfaces are algebraic) (citation not
checked against the text). -/
structure SupplierCurveModels {G : Type} [Group G] {n : ℕ}
    (cover : G34Native.GaloisCurveCover G n) (S : SupplierChartData G) where
  [chartY : ChartedSpace ℂ (rsq_Quot S.χ.ker cover.C)]
  [manifoldY : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker cover.C)]
  [chartZ : ChartedSpace ℂ (rsq_Quot S.H cover.C)]
  [manifoldZ : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.H cover.C)]
  C₀ : Over (Spec ↧ℂ)
  Y : Over (Spec ↧ℂ)
  Z : Over (Spec ↧ℂ)
  [integralC : IsIntegral C₀.left]
  [smoothC : Smooth C₀.hom]
  [projectiveC : IsProjective C₀.hom]
  [integralY : IsIntegral Y.left]
  [smoothY : Smooth Y.hom]
  [projectiveY : IsProjective Y.hom]
  [integralZ : IsIntegral Z.left]
  [smoothZ : Smooth Z.hom]
  [projectiveZ : IsProjective Z.hom]
  dimC : TopologicalSpace.dim C₀.left = 1
  dimY : TopologicalSpace.dim Y.left = 1
  dimZ : TopologicalSpace.dim Z.left = 1
  eC : cover.C ≃ₜ ComplexPoint C₀
  eY : rsq_Quot S.χ.ker cover.C ≃ₜ ComplexPoint Y
  eZ : rsq_Quot S.H cover.C ≃ₜ ComplexPoint Z
  eC_holomorphic : ContMDiff 𝓘(ℂ, ℂ)
    𝓘(ℂ, Fin (TopologicalSpace.dim C₀.left) → ℂ) ω eC
  eC_inv_holomorphic : ContMDiff 𝓘(ℂ, Fin (TopologicalSpace.dim C₀.left) → ℂ)
    𝓘(ℂ, ℂ) ω eC.symm
  eY_holomorphic : ContMDiff 𝓘(ℂ, ℂ)
    𝓘(ℂ, Fin (TopologicalSpace.dim Y.left) → ℂ) ω eY
  eY_inv_holomorphic : ContMDiff 𝓘(ℂ, Fin (TopologicalSpace.dim Y.left) → ℂ)
    𝓘(ℂ, ℂ) ω eY.symm
  eZ_holomorphic : ContMDiff 𝓘(ℂ, ℂ)
    𝓘(ℂ, Fin (TopologicalSpace.dim Z.left) → ℂ) ω eZ
  eZ_inv_holomorphic : ContMDiff 𝓘(ℂ, Fin (TopologicalSpace.dim Z.left) → ℂ)
    𝓘(ℂ, ℂ) ω eZ.symm
  qC : C₀ ⟶ Y
  [finiteCurveQuotient : IsFinite qC.left]
  q_square : ∀ x, Point.map qC (eC x) = eY (rsq_proj S.χ.ker cover.C x)
  a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y)
  a_one : a 1 = 𝟙 Y
  a_mul : ∀ u v, a (u * v) = a v ≫ a u
  a_injective : Function.Injective a
  point_action : ∀ u y, Point.map (a u) (eY y) = eY (u • y)
  p₀ : Y ⟶ Z
  [finiteP : IsFinite p₀.left]
  a_over : ∀ u, a u ≫ p₀ = p₀
  p_square : ∀ y, Point.map p₀ (eY y) = eZ (rsq_coarsen S.χ.ker y)
  /-- Pullback along the algebraic quotient `C₀ → Y` is injective in degree one. -/
  q_pullback_injective : Function.Injective (homPullback qC 1)
  /-- Its image is the part of `H¹(C₀)` fixed by the deck action of `ker χ` on `C`. -/
  q_pullback_range : ∀ x : HQ C₀ 1, x ∈ LinearMap.range (homPullback qC 1) ↔
    ∀ h : S.χ.ker,
      AlgebraicTopology.Singular.cohomologyMap ℚ 1
        (TopCat.ofHom ⟨fun y : cover.C ↦ h • y, (cover.holomorphic_action h).continuous⟩)
        (AlgebraicTopology.Singular.cohomologyMap ℚ 1 (TopCat.ofHom ⟨eC, eC.continuous⟩)
          (cupComparison C₀ 1 x)) =
      AlgebraicTopology.Singular.cohomologyMap ℚ 1 (TopCat.ofHom ⟨eC, eC.continuous⟩)
        (cupComparison C₀ 1 x)

example {G : Type} [Group G] {n : ℕ} {cover : G34Native.GaloisCurveCover G n}
    {S : SupplierChartData G} (M : SupplierCurveModels cover S) : M.C₀ ⟶ M.Y := M.qC

end HodgeLean.Foundations.Program
