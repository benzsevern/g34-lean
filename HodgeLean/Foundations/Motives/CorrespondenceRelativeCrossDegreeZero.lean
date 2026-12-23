module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossHomologyZeroNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeSlantDegreeZero
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProjectionCupEvaluationZero

@[expose] public section

/-! # Original relative zero-input crosses in a retained positive degree
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- The original relative zero-input cross indexed by the specified positive
first-factor degree, retaining its original chain and original boundary proof.
Source: Hatcher, Algebraic Topology, §3.2. -/
def rightRelativeCrossHomologyDegreeZero (X : TopCat.{0}) (P : TopPair.{0})
    (d : ℕ) (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    RelativeHomology ℚ P 0 →ₗ[ℚ] RelativeHomology ℚ (rightProductPair X P) (d + 0) := by
  cases d with
  | zero => omega
  | succ p => exact rightRelativeCrossHomologyZero X P p hd c (by simpa using hc)

/-- Original zero-input cross products retain the specified map of pairs at
an arbitrary positive first-factor degree.
Source: Hatcher, Algebraic Topology, §3.2. -/
theorem rightRelativeCrossHomologyDegreeZero_naturality (X : TopCat.{0}) {P Q : TopPair.{0}}
    (f : P ⟶ Q) (d : ℕ) (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) (v : RelativeHomology ℚ P 0) :
    relativeHomologyMap ℚ (d + 0) (rightProductPairMap X f)
      (rightRelativeCrossHomologyDegreeZero X P d hd hpos c hc v) =
      rightRelativeCrossHomologyDegreeZero X Q d hd hpos c hc (relativeHomologyMap ℚ 0 f v) := by
  cases d with
  | zero => omega
  | succ p => exact rightRelativeCrossHomologyZero_naturality X f p hd c (by simpa using hc) v

example (X : TopCat.{0}) (P : TopPair.{0}) (d : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    rightRelativeCrossHomologyDegreeZero X P d hd hpos c hc 0 = 0 := map_zero _

example := @rightRelativeCrossHomologyDegreeZero_naturality

/-- The original projection cup reads the two original factor coefficients
on the indexed zero-input cross.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2. -/
theorem rightRelativeProjectionCupCycle_cross_degree_zero_evaluation
    (X : TopCat.{0}) (P : TopPair.{0}) (d : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (φ : LinearMap.ker ((rationalChains X).sc d).f.hom.dualMap)
    (ψ : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc 0).f.hom.dualMap)
    (v : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc 0).g.hom) :
    relativeCohomologyEquivDualHomology ℚ (rightProductPair X P) (d + 0)
      (relativeCupDualClass ((relativeChainFunctor ℚ).obj (rightProductPair X P)) (d + 0)
        (rightRelativeProjectionCupCycle X P d 0 φ ψ))
      (rightRelativeCrossHomologyDegreeZero X P d hd hpos c hc
        ((((relativeChainFunctor ℚ).obj P).sc 0).moduleCatHomologyClass v)) =
      φ.1 c * ψ.1 v.1 := by
  cases d with
  | zero => omega
  | succ p =>
    exact rightRelativeProjectionCupCycle_cross_zero_evaluation X P p hd c (by simpa using hc) φ ψ v

example := @rightRelativeProjectionCupCycle_cross_degree_zero_evaluation

/-- Evaluation of the original terminal slant is evaluation on its original
indexed zero-input cross, with both chain representatives retained.
Source: Hatcher, Algebraic Topology, §3.2. -/
theorem rightRelativeSlantDegreeZero_evaluation (X : TopCat.{0}) (P : TopPair.{0})
    (d : ℕ) (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (β : RelativeCohomology ℚ (rightProductPair X P) (d + 0))
    (v : RelativeHomology ℚ P 0) :
    relativeCohomologyEquivDualHomology ℚ P 0
      (rightRelativeSlantDegreeZero X P d hd hpos c hc β) v =
      relativeCohomologyEquivDualHomology ℚ (rightProductPair X P) (d + 0) β
        (rightRelativeCrossHomologyDegreeZero X P d hd hpos c hc v) := by
  cases d with
  | zero => omega
  | succ p =>
    exact rightRelativeSlantZero_evaluation X P p hd c (by simpa using hc) β v

example := @rightRelativeSlantDegreeZero_evaluation

end HodgeLean.Foundations.Motives
