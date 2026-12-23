module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProjectionCupCochain
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductDualCycle

@[expose] public section

/-! # Actual relative projection-cup cycles -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The scalar tensor cocycle on the original relative tensor quotient. -/
def rightRelativeTensorScalarCycle (X : TopCat.{0}) (P : TopPair.{0}) (p q : ℕ)
    (φ : LinearMap.ker ((rationalChains X).sc p).f.hom.dualMap)
    (ψ : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc q).f.hom.dualMap) :
    LinearMap.ker ((rightRelativeTensorChains X P).sc (p + q)).f.hom.dualMap :=
  ⟨rightRelativeTensorScalarCochain X P p q φ.1 ψ.1, by
    change (rightRelativeTensorScalarCochain X P p q φ.1 ψ.1).comp
      ((rightRelativeTensorChains X P).d ((ComplexShape.down ℕ).prev (p + q)) (p + q)).hom = 0
    rw [ChainComplex.prev]
    apply rightRelativeTensorScalarCochain_cocycle
    · have h := φ.2
      change φ.1.comp ((rationalChains X).d ((ComplexShape.down ℕ).prev p) p).hom = 0 at h
      rw [ChainComplex.prev] at h
      exact h
    · have h := ψ.2
      change ψ.1.comp (((relativeChainFunctor ℚ).obj P).d ((ComplexShape.down ℕ).prev q) q).hom = 0 at h
      rw [ChainComplex.prev] at h
      exact h⟩

/-- The original scalar tensor cycle pulled back through relative Alexander--Whitney. -/
def rightRelativeProjectionCupCycle (X : TopCat.{0}) (P : TopPair.{0}) (p q : ℕ)
    (φ : LinearMap.ker ((rationalChains X).sc p).f.hom.dualMap)
    (ψ : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc q).f.hom.dualMap) :
    LinearMap.ker
      ((((relativeChainFunctor ℚ).obj (rightProductPair X P)).sc (p + q))).f.hom.dualMap :=
  ShortComplex.moduleCatCycleMap
    (ShortComplex.linearDualMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) (p + q)).map
        (rightRelativeAlexanderWhitney X P))) (rightRelativeTensorScalarCycle X P p q φ ψ)

/-- The actual projection-cup cycle has the original ambient cup as its absolute cochain. -/
theorem rightRelativeProjectionCupCycle_absolute (X : TopCat.{0}) (P : TopPair.{0}) (p q : ℕ)
    (φ : LinearMap.ker ((rationalChains X).sc p).f.hom.dualMap)
    (ψ : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc q).f.hom.dualMap) :
    relativeCochainToAbsolute ℚ (rightProductPair X P) (p + q)
      (rightRelativeProjectionCupCycle X P p q φ ψ).1 =
    cupCochain (TopCat.of (X × P.fst)) p q
      (cochainMap ℚ (TopCat.toSSet.map (productFirst X P.fst)) p φ.1)
      (cochainMap ℚ (TopCat.toSSet.map (productSecond X P.fst)) q
        (relativeCochainToAbsolute ℚ P q ψ.1)) := by
  exact rightRelativeTensorScalarCochain_AW_projection X P p q φ.1 ψ.1

end HodgeLean.Foundations.Motives
