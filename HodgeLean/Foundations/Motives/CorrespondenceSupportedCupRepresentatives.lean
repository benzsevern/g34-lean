module

public import HodgeLean.Adapters.CycleClassDivisorProduct3Construction

@[expose] public section

/-! # Original supported cup on actual relative cocycle representatives
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained intersection-supported cup is the actual product of relative
cocycles, followed by its original quotient and inverse-excision comparison.
Source: Hatcher, Algebraic Topology, §3.2, relative cup products. -/
theorem supportedCup_on_representatives (X : TopCat.{0}) (S T : Closeds X) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual X S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual X T q).g.hom) :
    ccm15_relativeCup X S T p q
      (relativeCochainCohomologyEquiv ℚ (TopPair.ofSubset (X := X) (S : Set X)ᶜ) p
        ((ccm15_relativeDual X S p).moduleCatHomologyClass u))
      (relativeCochainCohomologyEquiv ℚ (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q
        ((ccm15_relativeDual X T q).moduleCatHomologyClass v)) =
      ccm15_dualTransport X S T S.isClosed T.isClosed (p + q)
        ((ccm15_smallDual X S T (p + q)).moduleCatHomologyClass
          (ccm15_cycleCup X S T p q u v)) := by
  let eS := relativeCochainCohomologyEquiv ℚ (TopPair.ofSubset (X := X) (S : Set X)ᶜ) p
  let eT := relativeCochainCohomologyEquiv ℚ (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q
  change ccm15_dualTransport X S T S.isClosed T.isClosed (p + q)
    ((ccm15_smallDual X S T (p + q)).moduleCatHomologyIso.inv.hom
      (ccm15_quotientCup X S T p q
        ((ccm15_relativeDual X S p).moduleCatHomologyIso.hom.hom
          (eS.symm (eS ((ccm15_relativeDual X S p).moduleCatHomologyClass u))))
        ((ccm15_relativeDual X T q).moduleCatHomologyIso.hom.hom
          (eT.symm (eT ((ccm15_relativeDual X T q).moduleCatHomologyClass v)))))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have hu := ConcreteCategory.congr_hom
    (ccm15_relativeDual X S p).moduleCatHomologyIso.inv_hom_id (Submodule.Quotient.mk u)
  have hv := ConcreteCategory.congr_hom
    (ccm15_relativeDual X T q).moduleCatHomologyIso.inv_hom_id (Submodule.Quotient.mk v)
  change (ccm15_relativeDual X S p).moduleCatHomologyIso.hom.hom
    ((ccm15_relativeDual X S p).moduleCatHomologyClass u) = Submodule.Quotient.mk u at hu
  change (ccm15_relativeDual X T q).moduleCatHomologyIso.hom.hom
    ((ccm15_relativeDual X T q).moduleCatHomologyClass v) = Submodule.Quotient.mk v at hv
  rw [hu, hv]
  rfl

#print axioms supportedCup_on_representatives
end HodgeLean.Foundations.Motives
