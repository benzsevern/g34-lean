module

public import HodgeLean.Adapters.NormalConeB4aGysinBridgeProofs

@[expose] public section

/-! # Local analytic identification of the comparison base change -/

noncomputable section
namespace HodgeLean.Adapters
open AlgebraicGeometry ComplexAlgHom
open scoped TensorProduct

/-- Over a fixed étale parameter chart, source projection identifies the
comparison points homeomorphically with the source points over its target.
Source: Stacks Project, Tag 01JT (base change of a fibre product of schemes) and Tag 02GT (étale
morphisms are local isomorphisms on complex points); Serre, GAGA, §2;
`a3b4a_gysin_exists_unique_chart_comparison_point` and
`a3b4a_gysin_exists_continuous_baseChange_lift`. -/
theorem a3b4a_gysin_exists_baseChange_chart_homeomorph
    {n : ℕ} (T S : Type) [CommRing T] [CommRing S] [Algebra ℂ T] [Algebra ℂ S]
    [Algebra (complexPolynomialRing n) T] [Algebra (complexPolynomialRing n) S]
    [IsScalarTower ℂ (complexPolynomialRing n) T] [IsScalarTower ℂ (complexPolynomialRing n) S]
    [Algebra.Etale (complexPolynomialRing n) T] (u : T →ₐ[ℂ] ℂ) :
    let L := (Algebra.TensorProduct.includeLeft :
      T →ₐ[complexPolynomialRing n] TensorProduct (complexPolynomialRing n) T S).restrictScalars ℂ
    let E := etaleAlgHomProjectionChart (n := n) T u
    ∃ e : {g : TensorProduct (complexPolynomialRing n) T S →ₐ[ℂ] ℂ // g.comp L ∈ E.source} ≃ₜ
      {w : S →ₐ[ℂ] ℂ // mvPolynomialAlgHomHomeomorph n (etaleBaseAlgHom S w) ∈ E.target},
      ∀ g, ∀ s : S, (e g).val s = g.val (1 ⊗ₜ[complexPolynomialRing n] s) :=
  a3b4a_gysin_exists_baseChange_chart_homeomorph_aux T S u

end HodgeLean.Adapters
