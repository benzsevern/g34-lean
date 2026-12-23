module

public import HodgeLean.RealDefs.Port.AlgebraicTopology.LocalHomology.ChartFundamentalClassGenerator
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.LocalHomologyVanishing

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicTopology.Singular

theorem a3b5_chart_homology_bijective
    {M : Type} [TopologicalSpace M] [T1Space M]
    (d : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ))
    (x : M) (hx : x ∈ e.source) (n : ℕ) :
    Function.Bijective (relativeHomologyMap ℚ n (chartModelEmbeddingPair d e x hx)) := by
  have htarget : Function.Bijective
      (relativeHomologyMap ℚ n (standardComplexChartTargetPairIso d e x hx).hom) :=
    (ConcreteCategory.isIso_iff_bijective ((relativeHomologyFunctor ℚ n).map
      (standardComplexChartTargetPairIso d e x hx).hom)).mp inferInstance
  have hexcision := neighborhoodPointComplement_relativeHomologyMap_bijective
    (chartModelEmbedding d e x hx).target x (chartModelEmbedding d e x hx).open_target
    (chartModelEmbedding_mem_target d e x hx) n
  rw [← standardComplexChartTargetPairIso_hom_comp_neighborhoodMap d e x hx,
    relativeHomologyMap_comp]
  exact hexcision.comp htarget

theorem a3b5_chart_dimension_eq
    {M : Type} [TopologicalSpace M] [T1Space M]
    (d d' : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ))
    (e' : OpenPartialHomeomorph M (Fin d' → ℂ))
    (x : M) (hx : x ∈ e.source) (hx' : x ∈ e'.source) : d = d' := by
  by_contra hne
  have hdeg : 2 * d ≠ 2 * d' := by omega
  have hz := ModuleCat.isZero_iff_subsingleton.mp
    (standardComplexLocalHomology_isZero_of_ne d' (2 * d) hdeg)
  obtain ⟨v, hv⟩ := (a3b5_chart_homology_bijective d' e' x hx' (2 * d)).2
    (localClassOfChart d e x hx)
  have hv0 : v = 0 := hz.elim _ _
  apply localClassOfChart_ne_zero d e x hx
  rw [← hv, hv0, map_zero]

theorem a3b5_split_chart_dimension_eq
    {M : Type} [TopologicalSpace M] [T1Space M]
    (r r' c : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (e' : OpenPartialHomeomorph M ((Fin r' → ℂ) × (Fin c → ℂ)))
    (x : M) (hx : x ∈ e.source) (hx' : x ∈ e'.source) : r = r' := by
  have hd := a3b5_chart_dimension_eq (r + c) (r' + c)
    (e.trans (Fin.appendHomeomorph r c).toOpenPartialHomeomorph)
    (e'.trans (Fin.appendHomeomorph r' c).toOpenPartialHomeomorph) x
    (by simpa using hx) (by simpa using hx')
  omega

#print axioms a3b5_split_chart_dimension_eq
#print axioms a3b5_chart_homology_bijective
#print axioms a3b5_chart_dimension_eq
end HodgeLean.Adapters
