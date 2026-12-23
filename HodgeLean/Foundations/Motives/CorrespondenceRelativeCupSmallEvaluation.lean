module

public import HodgeLean.Adapters.CycleClassDivisorProduct3Construction
public import HodgeConjecture.Lemmas.Algebra.Homology.LinearDualNaturality

@[expose] public section

/-! # Supported relative cup evaluation on actual small relative cycles -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CorrespondenceRelativeCupSmallEvaluation

def relativeCupDualEquiv (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ) :=
  (ShortComplex.homologyMapIso
    (HomologicalComplex.linearDualCochainComplexScIso K n)).toLinearEquiv.symm

end CorrespondenceRelativeCupSmallEvaluation
open CorrespondenceRelativeCupSmallEvaluation

/-- The cohomology class of an actual reversed-dual short-complex cocycle. -/
def relativeCupDualClass (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ) :=
  (relativeCupDualEquiv K n).toLinearMap.comp (K.sc n).linearDual.moduleCatHomologyClass

/-- Every dual cohomology class has an actual short-complex cocycle representative. -/
theorem relativeCupDualClass_surjective (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ) :
    Function.Surjective (relativeCupDualClass K n) :=
  (relativeCupDualEquiv K n).surjective.comp (K.sc n).linearDual.moduleCatHomologyClass_surjective

/-- Actual represented dual classes commute with arbitrary chain maps. -/
theorem relativeCupDualClass_naturality
    {K L : ChainComplex (ModuleCat ℚ) ℕ} (f : K ⟶ L) (n : ℕ)
    (u : LinearMap.ker (L.sc n).linearDual.g.hom) :
    HomologicalComplex.homologyMap (HomologicalComplex.linearDualMap f) n
        (relativeCupDualClass L n u) =
      relativeCupDualClass K n (ShortComplex.moduleCatCycleMap
        (ShortComplex.linearDualMap
          ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) n).map f)) u) := by
  apply (relativeCupDualEquiv K n).symm.injective
  have h := congrArg (ShortComplex.homologyFunctor (ModuleCat ℚ)).map
    (HomologicalComplex.linearDualCochainComplexScIso_naturality f n)
  rw [Functor.map_comp, Functor.map_comp] at h
  have hh := ConcreteCategory.congr_hom h (relativeCupDualClass L n u)
  change (relativeCupDualEquiv K n).symm
      (HomologicalComplex.homologyMap (HomologicalComplex.linearDualMap f) n
        (relativeCupDualClass L n u)) =
    (ShortComplex.homologyMap (ShortComplex.linearDualMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) n).map f))).hom
      ((relativeCupDualEquiv L n).symm
      (relativeCupDualClass L n u)) at hh
  rw [hh]
  simp only [relativeCupDualClass, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  exact ShortComplex.moduleCatHomologyClass_naturality _ u

namespace CorrespondenceRelativeCupSmallEvaluation

theorem relativeCup_class (Y : TopCat.{0}) (S T : Closeds Y) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual Y S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual Y T q).g.hom) :
    ccm15_relativeCup Y S T p q
      (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) p u)
      (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) q v) =
    ccm15_dualTransport Y S T S.isClosed T.isClosed (p + q)
      ((ccm15_smallDual Y S T (p + q)).moduleCatHomologyClass
        (ccm15_cycleCup Y S T p q u v)) := by
  change ccm15_dualTransport Y S T S.isClosed T.isClosed (p + q)
    ((ccm15_smallDual Y S T (p + q)).moduleCatHomologyIso.inv.hom
      (ccm15_quotientCup Y S T p q
        ((ccm15_relativeDual Y S p).moduleCatHomologyIso.hom.hom
          ((relativeCupDualEquiv _ p).symm (relativeCupDualClass _ p u)))
        ((ccm15_relativeDual Y T q).moduleCatHomologyIso.hom.hom
          ((relativeCupDualEquiv _ q).symm (relativeCupDualClass _ q v))))) = _
  simp only [relativeCupDualClass, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  have hu := ConcreteCategory.congr_hom
    (ccm15_relativeDual Y S p).moduleCatHomologyIso.inv_hom_id (Submodule.Quotient.mk u)
  have hv := ConcreteCategory.congr_hom
    (ccm15_relativeDual Y T q).moduleCatHomologyIso.inv_hom_id (Submodule.Quotient.mk v)
  change (ccm15_relativeDual Y S p).moduleCatHomologyIso.hom.hom
    ((ccm15_relativeDual Y S p).moduleCatHomologyClass u) = Submodule.Quotient.mk u at hu
  change (ccm15_relativeDual Y T q).moduleCatHomologyIso.hom.hom
    ((ccm15_relativeDual Y T q).moduleCatHomologyClass v) = Submodule.Quotient.mk v at hv
  rw [hu, hv]
  rfl

end CorrespondenceRelativeCupSmallEvaluation
open CorrespondenceRelativeCupSmallEvaluation

namespace CorrespondenceRelativeCupSmallEvaluation

theorem relativeCup_comparison_transport (Y : TopCat.{0}) (S T : Closeds Y)
    (n : ℕ) (w : (ccm15_smallDual Y S T n).homology) :
    HomologicalComplex.homologyMap
      (HomologicalComplex.linearDualMap (ccm14_relativeComparison Y S T)) n
      (ccm15_dualTransport Y S T S.isClosed T.isClosed n w) =
    relativeCupDualEquiv (ccm14_smallRelativeComplex Y S T) n w := by
  have := ccm15_dualComparison_quasiIso_aux Y S T S.isClosed T.isClosed
  exact (asIso (HomologicalComplex.homologyMap
    (HomologicalComplex.linearDualMap (ccm14_relativeComparison Y S T)) n)).toLinearEquiv.apply_symm_apply _

end CorrespondenceRelativeCupSmallEvaluation
open CorrespondenceRelativeCupSmallEvaluation

/-- The represented dual cohomology class evaluates by its actual cocycle. -/
theorem relativeCupDualClass_evaluation
    (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ)
    (u : LinearMap.ker (K.sc n).f.hom.dualMap)
    (z : LinearMap.ker (K.sc n).g.hom) :
    K.linearDualHomologyEquiv n (relativeCupDualClass K n u)
      ((K.sc n).moduleCatHomologyClass z) = (u.1 : Module.Dual ℚ (K.X n)) z.1 := by
  change (K.sc n).linearDualHomologyEquiv
    ((relativeCupDualEquiv K n).symm (relativeCupDualClass K n u)) _ = _
  simp only [relativeCupDualClass, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  exact ShortComplex.linearDualHomologyEquiv_class_apply_class (K.sc n) u z

/-- A supported cup evaluates on the image of a small relative cycle by its
actual small-relative cup cochain. -/
theorem relativeCup_evaluation_smallCycle (Y : TopCat.{0})
    (S T : Closeds Y) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual Y S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual Y T q).g.hom)
    (z : LinearMap.ker ((ccm14_smallRelativeComplex Y S T).sc (p + q)).g.hom) :
    relativeCohomologyEquivDualHomology ℚ
      (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ) (p + q)
      (ccm15_relativeCup Y S T p q
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) p u)
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) q v))
      (HomologicalComplex.homologyMap (ccm14_relativeComparison Y S T) (p + q)
        (((ccm14_smallRelativeComplex Y S T).sc (p + q)).moduleCatHomologyClass z)) =
      ccm14_smallRelativeCup Y S T p q u.1 v.1 z.1 := by
  rw [relativeCup_class]
  change ((relativeChainFunctor ℚ).obj _).linearDualHomologyEquiv (p + q) _ _ = _
  refine (HomologicalComplex.linearDualHomologyEquiv_naturality
    (ccm14_relativeComparison Y S T) (p + q) _ _).symm.trans ?_
  rw [relativeCup_comparison_transport]
  exact relativeCupDualClass_evaluation _ _ (ccm15_cycleCup Y S T p q u v) z

/-- A specified ambient-chain lift computes the same supported-cup evaluation
by the original relative cup lift, with the quotient square retained. -/
theorem relativeCup_evaluation_smallCycle_lift (Y : TopCat.{0})
    (S T : Closeds Y) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual Y S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual Y T q).g.hom)
    (z : LinearMap.ker ((ccm14_smallRelativeComplex Y S T).sc (p + q)).g.hom)
    (c : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X (p + q))
    (hc : ((ccm14_smallProjection Y S T).f (p + q)).hom c = z.1) :
    relativeCohomologyEquivDualHomology ℚ
      (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ) (p + q)
      (ccm15_relativeCup Y S T p q
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) p u)
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) q v))
      (HomologicalComplex.homologyMap (ccm14_relativeComparison Y S T) (p + q)
        (((ccm14_smallRelativeComplex Y S T).sc (p + q)).moduleCatHomologyClass z)) =
      ccm13_relativeCupLift Y S T p q u.1 v.1 c := by
  rw [relativeCup_evaluation_smallCycle, ← hc]
  exact LinearMap.congr_fun (ccm15_smallCup_projection Y S T p q u.1 v.1) c

end HodgeLean.Foundations.Motives
