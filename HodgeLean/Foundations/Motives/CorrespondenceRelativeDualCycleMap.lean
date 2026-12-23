module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCupSmallEvaluation
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance

@[expose] public section

/-! # Actual relative dual cycles under maps of pairs -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Pull back the actual dual short-complex cycle along the original map of pairs. -/
def relativeDualCycleMap {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ)
    (u : LinearMap.ker (((relativeChainFunctor ℚ).obj Q).sc n).f.hom.dualMap) :
    LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc n).f.hom.dualMap :=
  ShortComplex.moduleCatCycleMap
    (ShortComplex.linearDualMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n).map
        ((relativeChainFunctor ℚ).map f))) u

/-- Passing to absolute cochains preserves the original pullback formula. -/
theorem relativeDualCycleMap_absolute {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ)
    (u : LinearMap.ker (((relativeChainFunctor ℚ).obj Q).sc n).f.hom.dualMap) :
    relativeCochainToAbsolute ℚ P n (relativeDualCycleMap f n u).1 =
      cochainMap ℚ (TopCat.toSSet.map (TopPair.Hom.fst f)) n
        (relativeCochainToAbsolute ℚ Q n u.1) := by
  ext c
  have h := congrArg (fun a => (a.f n).hom c)
    (TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ) f)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact congrArg u.1 h

/-- The represented dual class pulls back by the actual relative cohomology map. -/
theorem relativeDualCycleMap_class {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ)
    (u : LinearMap.ker (((relativeChainFunctor ℚ).obj Q).sc n).f.hom.dualMap) :
    relativeCohomologyMap ℚ n f (relativeCupDualClass ((relativeChainFunctor ℚ).obj Q) n u) =
      relativeCupDualClass ((relativeChainFunctor ℚ).obj P) n (relativeDualCycleMap f n u) := by
  let K := (relativeChainFunctor ℚ).obj P
  let L := (relativeChainFunctor ℚ).obj Q
  let F := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n).map
    ((relativeChainFunctor ℚ).map f)
  apply (relativeCohomologyEquivDualHomology ℚ P n).injective
  apply LinearMap.ext
  intro z
  obtain ⟨z', rfl⟩ := (K.sc n).moduleCatHomologyClass_surjective z
  have hn := relativeCohomologyEquivDualHomology_relativeCohomologyMap ℚ n f
    (relativeCupDualClass L n u) ((K.sc n).moduleCatHomologyClass z')
  have hc := ShortComplex.moduleCatHomologyClass_naturality F z'
  have hv := relativeCupDualClass_evaluation L n u (ShortComplex.moduleCatCycleMap F z')
  have hr := relativeCupDualClass_evaluation K n (relativeDualCycleMap f n u) z'
  have he : u.1 (ShortComplex.moduleCatCycleMap F z').1 =
      (relativeDualCycleMap f n u).1 z'.1 := rfl
  exact hn.trans ((congrArg
    (relativeCohomologyEquivDualHomology ℚ Q n (relativeCupDualClass L n u)) hc).trans
      (hv.trans (he.trans hr.symm)))

end HodgeLean.Foundations.Motives
