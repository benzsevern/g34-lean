module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedCapHomology
public import HodgeLean.Foundations.Motives.CorrespondenceSupportedCupRepresentatives
public import HodgeLean.Foundations.Motives.CorrespondenceSmallRelativeCupCapHomology

@[expose] public section

/-! # Cup-cap evaluation on the retained intersection-supported relative groups
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original intersection-supported cup evaluates on actual relative
homology by the actual cap transported through the original excision map.
Source: Hatcher, Algebraic Topology, §3.3, cup-cap evaluation. -/
theorem supported_cup_cap_evaluation_on_representatives
    (X : TopCat.{0}) (S T : Closeds X) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual X S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual X T q).g.hom)
    (w : RelativeHomology ℚ (TopPair.ofSubset (X := X) ((S ⊓ T : Closeds X) : Set X)ᶜ) (p + q)) :
    let u' := relativeCohomologyCycleToCocycle ℚ (TopPair.ofSubset (X := X) (S : Set X)ᶜ) p u
    relativeCohomologyEquivDualHomology ℚ
      (TopPair.ofSubset (X := X) ((S ⊓ T : Closeds X) : Set X)ᶜ) (p + q)
      (ccm15_relativeCup X S T p q
        (relativeCochainCohomologyEquiv ℚ (TopPair.ofSubset (X := X) (S : Set X)ᶜ) p
          ((ccm15_relativeDual X S p).moduleCatHomologyClass u))
        (relativeCochainCohomologyEquiv ℚ (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q
          ((ccm15_relativeDual X T q).moduleCatHomologyClass v))) w =
      relativeCohomologyEquivDualHomology ℚ (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q
        (relativeCochainCohomologyEquiv ℚ (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q
          ((ccm15_relativeDual X T q).moduleCatHomologyClass v))
        (supportedCapHomologyMap X S T S.isClosed T.isClosed p q u'.1 u'.2 w) := by
  dsimp only
  rw [supportedCup_on_representatives]
  refine (smallRelative_dualTransport_evaluation X (S : Set X) (T : Set X)
    S.isClosed T.isClosed (p + q) _ w).trans ?_
  let L := (relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := X) (T : Set X)ᶜ)
  let E := (ShortComplex.homologyMapIso
    (HomologicalComplex.linearDualCochainComplexScIso L q)).toLinearEquiv
  let u' := relativeCohomologyCycleToCocycle ℚ (TopPair.ofSubset (X := X) (S : Set X)ᶜ) p u
  let z := supportedCapHomologyMap X S T S.isClosed T.isClosed p q u'.1 u'.2 w
  have he : relativeCohomologyEquivDualHomology ℚ
      (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q
      (relativeCochainCohomologyEquiv ℚ (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q
        ((ccm15_relativeDual X T q).moduleCatHomologyClass v)) z =
      (L.sc q).linearDualHomologyEquiv ((L.sc q).linearDual.moduleCatHomologyClass v) z := by
    change (L.sc q).linearDualHomologyEquiv
      (E (E.symm ((L.sc q).linearDual.moduleCatHomologyClass v))) z = _
    rw [LinearEquiv.apply_symm_apply]
  exact (small_relative_cup_cap_homology_evaluation X S T p q u v
    ((smallRelativeHomologyExcision X S T S.isClosed T.isClosed (p + q)).symm w)).trans he.symm

#print axioms supported_cup_cap_evaluation_on_representatives
end HodgeLean.Foundations.Motives
