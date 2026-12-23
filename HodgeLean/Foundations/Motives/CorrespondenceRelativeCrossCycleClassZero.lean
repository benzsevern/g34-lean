module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorBoundaryZero
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossHomologyZero

@[expose] public section

/-! # Original relative zero-input crosses represented by actual tensor cycles
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original tensor bidegree of a positive-degree cycle and a relative
zero-cycle is an actual cycle of the original relative tensor quotient.
Source: Hatcher, Algebraic Topology, §3.2. -/
def fixedLeftRelativeTensorCycleZero (X : TopCat.{0}) (P : TopPair.{0}) (p : ℕ)
    (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (v : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc 0).g.hom) :
    LinearMap.ker ((rightRelativeTensorChains X P).sc ((p + 1) + 0)).g.hom :=
  ⟨(rightRelativeTensorFixedLeft X P (p + 1) 0 c).hom v.1, by
    change ((rightRelativeTensorChains X P).d ((p + 1) + 0)
      ((ComplexShape.down ℕ).next ((p + 1) + 0))).hom _ = 0
    have hn : (ComplexShape.down ℕ).next ((p + 1) + 0) = p := by
      simp only [Nat.add_zero, ChainComplex.next_nat_succ]
    rw [hn]
    exact rightRelativeTensorFixedLeft_boundary_zero X P p c hc v.1⟩

/-- The original zero-input relative cross homology is the actual original
comparison image of its specified relative tensor cycle.
Source: Hatcher, Algebraic Topology, §3.2. -/
theorem rightRelativeCrossHomologyZero_cycle (X : TopCat.{0}) (P : TopPair.{0}) (p : ℕ)
    (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (v : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc 0).g.hom) :
    rightRelativeCrossHomologyZero X P p hd c hc
        ((((relativeChainFunctor ℚ).obj P).sc 0).moduleCatHomologyClass v) =
      (HomologicalComplex.homologyMap (rightRelativeProductComparison X P) ((p + 1) + 0)).hom
        (((rightRelativeTensorChains X P).sc ((p + 1) + 0)).moduleCatHomologyClass
          (fixedLeftRelativeTensorCycleZero X P p c hc v)) := by
  let A := rightRelativeCrossShortComplexZero X P p hd c hc
  let F := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) ((p + 1) + 0)).map (rightRelativeProductComparison X P)
  have hA := ShortComplex.moduleCatHomologyClass_naturality A v
  have hF := ShortComplex.moduleCatHomologyClass_naturality F
    (fixedLeftRelativeTensorCycleZero X P p c hc v)
  have hmid : ShortComplex.moduleCatCycleMap A v =
      ShortComplex.moduleCatCycleMap F (fixedLeftRelativeTensorCycleZero X P p c hc v) := by
    apply Subtype.ext
    change A.τ₂.hom v.1 = F.τ₂.hom (fixedLeftRelativeTensorCycleZero X P p c hc v).1
    dsimp only [A]
    rw [rightRelativeCrossShortComplexZero_τ₂]
    rfl
  exact hA.trans ((congrArg
    ((((relativeChainFunctor ℚ).obj (rightProductPair X P)).sc ((p + 1) + 0)).moduleCatHomologyClass)
    hmid).trans hF.symm)

example (X : TopCat.{0}) (P : TopPair.{0}) (p : ℕ)
    (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (v : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc 0).g.hom) :
    (fixedLeftRelativeTensorCycleZero X P p c hc v).1 =
      (rightRelativeTensorFixedLeft X P (p + 1) 0 c).hom v.1 := rfl

example := @rightRelativeCrossHomologyZero_cycle

end HodgeLean.Foundations.Motives
