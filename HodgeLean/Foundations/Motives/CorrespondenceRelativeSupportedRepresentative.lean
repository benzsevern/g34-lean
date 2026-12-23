module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularCapProduct
public import HodgeConjecture.Lemmas.Algebra.Homology.LinearDualNaturality

@[expose] public section

/-! # Vanishing representatives of actual relative cohomology classes
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every actual relative class has an absolute cocycle representative that
vanishes literally on its specified subspace chains.
Source: Hatcher, Algebraic Topology, §3.1, relative cochains and the quotient chain complex. -/
theorem relative_class_supported_representative (P : TopPair.{0}) (p : ℕ)
    (β : RelativeCohomology ℚ P p) :
    ∃ φ : Cocycle ℚ (TopCat.toSSet.obj P.fst) p,
      cochainMap ℚ (TopCat.toSSet.map P.map) p φ.1 = 0 ∧
      Singular.cohomologyClass P.fst p φ = relativeCohomologyToAbsolute ℚ P p β := by
  let L := (relativeChainFunctor ℚ).obj P
  let K := SingularChainComplex ℚ P.fst
  let E := HomologicalComplex.linearDualCochainComplexScIso L p
  obtain ⟨ψ, hψ⟩ := (L.sc p).linearDual.moduleCatHomologyClass_surjective
    ((ShortComplex.homologyMap E.hom) β)
  let f := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) p).map
    (relativeChainProjection ℚ P)
  let F := ShortComplex.linearDualMap f
  let θ := ShortComplex.moduleCatCycleMap F ψ
  let φ := cohomologyCycleToCocycle ℚ p θ
  refine ⟨φ, ?_, ?_⟩
  · change cochainMap ℚ (TopCat.toSSet.map P.map) p
      (relativeCochainToAbsolute ℚ P p ψ.1) = 0
    exact cochainMap_relativeCochainToAbsolute_eq_zero ℚ P p ψ.1
  · have hn := congrArg (ShortComplex.homologyFunctor (ModuleCat ℚ)).map
      (HomologicalComplex.linearDualCochainComplexScIso_naturality
        (relativeChainProjection ℚ P) p)
    rw [Functor.map_comp, Functor.map_comp] at hn
    have hb := ConcreteCategory.congr_hom hn β
    change (ShortComplex.homologyMap
      (HomologicalComplex.linearDualCochainComplexScIso K p).hom)
        (relativeCohomologyToAbsolute ℚ P p β) =
      (ShortComplex.homologyMap F) ((ShortComplex.homologyMap E.hom) β) at hb
    have hθ := ShortComplex.moduleCatHomologyClass_naturality F ψ
    rw [hψ] at hθ
    have hclass : Singular.cohomologyClass P.fst p φ =
        cochainCohomologyEquiv ℚ P.fst p ((K.sc p).linearDual.moduleCatHomologyClass θ) := rfl
    rw [hclass, ← hθ]
    change (cochainCohomologyEquiv ℚ P.fst p)
      ((ShortComplex.homologyMap F) ((ShortComplex.homologyMap E.hom) β)) = _
    rw [← hb]
    exact (cochainCohomologyEquiv ℚ P.fst p).apply_symm_apply _

#print axioms relative_class_supported_representative
end HodgeLean.Foundations.Motives
