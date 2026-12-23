module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorBidegree

@[expose] public section

/-! # Original fixed-left cross chains under actual second-factor maps
-/
noncomputable section
open CategoryTheory
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original absolute cross-chain construction retains its specified
second-factor map while retaining its actual first-factor chain.
Source: Hatcher, Algebraic Topology, §3.2, naturality of cross products. -/
theorem fixedLeftCrossChain_right_naturality (X : TopCat.{0}) {Y Y' : TopCat.{0}}
    (f : Y ⟶ Y') (p q : ℕ) (c : (rationalChains X).X p) (v : (rationalChains Y).X q) :
    ((rationalChainMap (topologicalProductMap (𝟙 X) f)).f (p + q)).hom
        (((tensorProductComparison X Y).f (p + q)).hom
          (tensorChainFixedLeft X Y p q c v)) =
      ((tensorProductComparison X Y').f (p + q)).hom
        (tensorChainFixedLeft X Y' p q c (((rationalChainMap f).f q).hom v)) := by
  have h := congrArg (fun k => (k.f (p + q)).hom (tensorChainFixedLeft X Y p q c v))
    (tensorProductComparison_naturality (𝟙 X) f)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [tensorChainFixedLeft_right_naturality] at h
  exact h.symm

end HodgeLean.Foundations.Motives
