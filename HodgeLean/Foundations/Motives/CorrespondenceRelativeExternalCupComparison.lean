module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeExternalCup
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeDualAbsoluteCycle
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProjectionCupCycle

@[expose] public section

/-! # Literal supported external cups and original relative projection-cup cycles -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Adapters HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original supported external cup pulls back to the actual relative
projection-cup cycle through the original product-support comparison. -/
theorem relativeExternalCup_support_pullback_cycle
    (X Y : TopCat.{0}) (S : Closeds X) (T : Closeds Y) (p q : ℕ)
    (α : LinearMap.ker (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set X)ᶜ)).sc p).f.hom.dualMap)
    (β : LinearMap.ker (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)).sc q).f.hom.dualMap) :
    relativeCohomologyMap ℚ (p + q) (relativeExternalSupportPair X Y S T)
      (relativeExternalCup X Y S T p q
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set X)ᶜ)) p α)
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) q β)) =
    relativeCupDualClass ((relativeChainFunctor ℚ).obj
      (rightProductPair X (TopPair.ofSubset (T : Set Y)ᶜ))) (p + q)
      (rightRelativeProjectionCupCycle X (TopPair.ofSubset (T : Set Y)ᶜ) p q
        (relativeDualCycleToAbsolute (TopPair.ofSubset (S : Set X)ᶜ) p α) β) := by
  let Z := TopCat.of (X × Y)
  let A : Closeds Z := S.preimage (continuous_fst : Continuous (Prod.fst : X × Y → X))
  let B : Closeds Z := T.preimage (continuous_snd : Continuous (Prod.snd : X × Y → Y))
  let P := TopPair.ofSubset (T : Set Y)ᶜ
  let e := rightProductPairSubsetIso X Y (T : Set Y)ᶜ
  let φ := relativeDualCycleToAbsolute (TopPair.ofSubset (S : Set X)ᶜ) p α
  let ξ := rightRelativeProjectionCupCycle X P p q φ β
  let u := relativeDualCycleMap (productSupportFirstPair X Y S) p α
  let v := relativeDualCycleMap (productSupportSecondPair X Y T) q β
  let w := relativeDualCycleMap e.inv (p + q) ξ
  have hu : relativeCochainToAbsolute ℚ (TopPair.ofSubset (A : Set Z)ᶜ) p u.1 =
      cochainMap ℚ (TopCat.toSSet.map (productFirst X Y)) p φ.1 :=
    relativeDualCycleMap_absolute (productSupportFirstPair X Y S) p α
  have hv : relativeCochainToAbsolute ℚ (TopPair.ofSubset (B : Set Z)ᶜ) q v.1 =
      cochainMap ℚ (TopCat.toSSet.map (productSecond X Y)) q
        (relativeCochainToAbsolute ℚ P q β.1) :=
    relativeDualCycleMap_absolute (productSupportSecondPair X Y T) q β
  have hforget : relativeCochainToAbsolute ℚ (TopPair.ofSubset (B : Set Z)ᶜ) (p + q) w.1 =
      relativeCochainToAbsolute ℚ (rightProductPair X P) (p + q) ξ.1 := by
    have h := relativeDualCycleMap_absolute e.inv (p + q) ξ
    change relativeCochainToAbsolute ℚ (TopPair.ofSubset (B : Set Z)ᶜ) (p + q) w.1 =
      cochainMap ℚ (TopCat.toSSet.map (𝟙 Z)) (p + q)
        (relativeCochainToAbsolute ℚ (rightProductPair X P) (p + q) ξ.1) at h
    simpa only [cochainMap, SSet.chainComplexMap, CategoryTheory.Functor.map_id,
      NatTrans.id_app, HomologicalComplex.id_f, ModuleCat.hom_id,
      LinearMap.dualMap_id, LinearMap.id_apply] using h
  have hw : relativeCochainToAbsolute ℚ (TopPair.ofSubset (B : Set Z)ᶜ) (p + q) w.1 =
      ccm13_relativeCupLift Z A B p q u.1 v.1 := by
    exact hforget.trans ((rightRelativeProjectionCupCycle_absolute X P p q φ β).trans
      (congrArg₂ (fun (a : Cochain ℚ (TopCat.toSSet.obj Z) p)
        (b : Cochain ℚ (TopCat.toSSet.obj Z) q) => cupCochain Z p q a b) hu.symm hv.symm))
  let γ := ccm15_relativeCup Z A B p q
    (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (A : Set Z)ᶜ)) p u)
    (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (B : Set Z)ᶜ)) q v)
  have hγ : relativeExternalCup X Y S T p q
      (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set X)ᶜ)) p α)
      (relativeCupDualClass ((relativeChainFunctor ℚ).obj P) q β) = γ := by
    exact congrArg₂
      (fun (a : RelativeCohomology ℚ (TopPair.ofSubset (A : Set Z)ᶜ) p)
        (b : RelativeCohomology ℚ (TopPair.ofSubset (B : Set Z)ᶜ) q) =>
          ccm15_relativeCup Z A B p q a b)
      (relativeDualCycleMap_class (productSupportFirstPair X Y S) p α)
      (relativeDualCycleMap_class (productSupportSecondPair X Y T) q β)
  have hid := relativeCup_supportIntersection_eq_of_absolute_cochain Z A B p q u v w hw
  have hcomp := LinearMap.congr_fun
    (relativeCohomologyMap_comp ℚ (p + q) e.hom (supportIntersectionPairMap Z A B))
    (relativeExternalCup X Y S T p q
      (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set X)ᶜ)) p α)
      (relativeCupDualClass ((relativeChainFunctor ℚ).obj P) q β))
  have hclass := relativeDualCycleMap_class e.inv (p + q) ξ
  have hinv := LinearMap.congr_fun (relativeCohomologyMap_comp ℚ (p + q) e.hom e.inv)
    (relativeCupDualClass ((relativeChainFunctor ℚ).obj (rightProductPair X P)) (p + q) ξ)
  rw [e.hom_inv_id, relativeCohomologyMap_id, LinearMap.id_apply] at hinv
  exact hcomp.trans ((congrArg (fun a => relativeCohomologyMap ℚ (p + q) e.hom
      (relativeCohomologyMap ℚ (p + q) (supportIntersectionPairMap Z A B) a)) hγ).trans
    ((congrArg (relativeCohomologyMap ℚ (p + q) e.hom) hid).trans
      ((congrArg (relativeCohomologyMap ℚ (p + q) e.hom) hclass).symm.trans hinv.symm)))

end HodgeLean.Foundations.Motives
