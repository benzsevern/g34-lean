module

public import HodgeLean.Foundations.Motives.CorrespondenceSmallRelativeCapHomology
public import HodgeLean.Foundations.Motives.CorrespondenceSmallRelativeCupCapEvaluation
public import HodgeLean.Adapters.CycleClassDivisorProduct3Construction

@[expose] public section

/-! # Actual supported cup-cap evaluation on small-relative homology
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Evaluation of the original supported cup class on the original quotient
homology is evaluation of its right factor on actual descended cap.
Source: Hatcher, Algebraic Topology, §3.3, cup-cap evaluation. -/
theorem small_relative_cup_cap_homology_evaluation (X : TopCat.{0}) (S T : Set X) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual X S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual X T q).g.hom)
    (w : (ccm14_smallRelativeComplex X S T).homology (p + q)) :
    let u' := relativeCohomologyCycleToCocycle ℚ (TopPair.ofSubset (X := X) Sᶜ) p u
    ((ccm14_smallRelativeComplex X S T).sc (p + q)).linearDualHomologyEquiv
      (((ccm14_smallRelativeComplex X S T).sc (p + q)).linearDual.moduleCatHomologyClass
        (ccm15_cycleCup X S T p q u v)) w =
      ((((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := X) Tᶜ)).sc q).linearDualHomologyEquiv
        ((((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := X) Tᶜ)).sc q).linearDual.moduleCatHomologyClass v))
        (smallRelativeCapHomologyMap X S T p q u'.1 u'.2 w) := by
  let K := ccm14_smallRelativeComplex X S T
  let L := (relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := X) Tᶜ)
  let u' := relativeCohomologyCycleToCocycle ℚ (TopPair.ofSubset (X := X) Sᶜ) p u
  let F := smallRelativeCapShortComplexHom X S T p q u'.1 u'.2
  let κ := ccm15_cycleCup X S T p q u v
  let κ₀ : Module.Dual ℚ (K.X (p + q)) := κ.val
  let v₀ : RelativeCochain ℚ (TopPair.ofSubset (X := X) Tᶜ) q := v.val
  obtain ⟨z, rfl⟩ := (K.sc (p + q)).moduleCatHomologyClass_surjective w
  have hc := smallRelativeCapHomologyMap_on_class X S T p q u'.1 u'.2 z
  have he := ShortComplex.linearDualHomologyEquiv_class_apply_class
    (L.sc q) v (ShortComplex.moduleCatCycleMap F z)
  calc
    (K.sc (p + q)).linearDualHomologyEquiv
        ((K.sc (p + q)).linearDual.moduleCatHomologyClass κ)
        ((K.sc (p + q)).moduleCatHomologyClass z) = κ₀ z.val :=
      ShortComplex.linearDualHomologyEquiv_class_apply_class _ κ z
    _ = v₀ (smallRelativeCap X S T p q u.val z.val) :=
      small_relative_cup_cap_evaluation X S T p q u.val v.val z.val
    _ = v₀ (ShortComplex.moduleCatCycleMap F z).val := by
      change _ = v₀ (F.τ₂.hom z.val)
      rw [smallRelativeCapShortComplexHom_middle]
      rfl
    _ = (L.sc q).linearDualHomologyEquiv
        ((L.sc q).linearDual.moduleCatHomologyClass v)
        ((L.sc q).moduleCatHomologyClass (ShortComplex.moduleCatCycleMap F z)) := he.symm
    _ = _ := congrArg ((L.sc q).linearDualHomologyEquiv
      ((L.sc q).linearDual.moduleCatHomologyClass v)) hc.symm

#print axioms small_relative_cup_cap_homology_evaluation
end HodgeLean.Foundations.Motives
