module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCupSupportEvaluation

@[expose] public section

/-! # Supported cup restriction identified by its actual ambient cochain -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An actual cocycle on the second-support pair with the original cup lift
as its ambient cochain represents the literal restricted supported cup. -/
theorem relativeCup_supportIntersection_eq_of_absolute_cochain
    (Y : TopCat.{0}) (S T : Closeds Y) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual Y S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual Y T q).g.hom)
    (w : LinearMap.ker
      (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)).sc (p + q)).f.hom.dualMap)
    (hw : relativeCochainToAbsolute ℚ (TopPair.ofSubset (T : Set Y)ᶜ) (p + q) w.1 =
      ccm13_relativeCupLift Y S T p q u.1 v.1) :
    relativeCohomologyMap ℚ (p + q) (supportIntersectionPairMap Y S T)
      (ccm15_relativeCup Y S T p q
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) p u)
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) q v)) =
      relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) (p + q) w := by
  let K := (relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)
  let γ := ccm15_relativeCup Y S T p q
    (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) p u)
    (relativeCupDualClass K q v)
  apply (relativeCohomologyEquivDualHomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) (p + q)).injective
  apply LinearMap.ext
  intro z
  obtain ⟨z', rfl⟩ := (K.sc (p + q)).moduleCatHomologyClass_surjective z
  let π := (relativeChainProjection ℚ (TopPair.ofSubset (T : Set Y)ᶜ)).f (p + q)
  letI : Epi π := Cofork.IsColimit.epi
    (relativeChainProjectionComponentIsCokernelForCap ℚ (TopPair.ofSubset (T : Set Y)ᶜ) (p + q))
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective π).mp inferInstance z'.1
  have hq := congrArg (fun f => (f.f (p + q)).hom a)
    (relativeSupportSmallLift_quotient Y S T)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hq
  have hlift : ((relativeSupportSmallLift Y S T).f (p + q)).hom z'.1 =
      ((ccm14_smallProjection Y S T).f (p + q)).hom a :=
    (congrArg ((relativeSupportSmallLift Y S T).f (p + q)).hom ha).symm.trans hq
  have hc := LinearMap.congr_fun (ccm15_smallCup_projection Y S T p q u.1 v.1) a
  have hs := relativeCup_evaluation_secondSupportCycle Y S T p q u v z'
  have he := relativeCohomologyEquivDualHomology_relativeCohomologyMap ℚ (p + q)
    (supportIntersectionPairMap Y S T) γ ((K.sc (p + q)).moduleCatHomologyClass z')
  have hwc : w.1 z'.1 = ccm13_relativeCupLift Y S T p q u.1 v.1 a :=
    (congrArg w.1 ha).symm.trans (LinearMap.congr_fun hw a)
  exact he.trans (hs.trans ((congrArg (ccm14_smallRelativeCup Y S T p q u.1 v.1) hlift).trans
    (hc.trans (hwc.symm.trans (relativeCupDualClass_evaluation K (p + q) w z').symm))))

end HodgeLean.Foundations.Motives
