module

public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

@[expose] public section

/-! # Transport of actual homology support along a deformation
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A homology class lifted to a deformation neighbourhood lifts further to
the specified subspace itself.
Source: Hatcher, Algebraic Topology, §2.1, homotopy invariance. -/
theorem deformation_homology_lift (P : TopPair.{0}) (U : TopCat.{0})
    (j : P.snd ⟶ U) (k : U ⟶ P.fst) (q : U ⟶ P.snd)
    (hfactor : j ≫ k = P.map) (H : TopCat.Homotopy (𝟙 U) (q ≫ j))
    (n : ℕ) (w : Homology ℚ P.fst n)
    (y : Homology ℚ U n) (hy : homologyMap ℚ n k y = w) :
    ∃ z : Homology ℚ P.snd n, homologyMap ℚ n P.map z = w := by
  refine ⟨homologyMap ℚ n q y, ?_⟩
  have he : homologyMap ℚ n (𝟙 U) = homologyMap ℚ n (q ≫ j) := by
    exact congrArg ModuleCat.Hom.hom
      ((H.singularChainComplexFunctorObjMap (ModuleCat.of ℚ ℚ)).homologyMap_eq n)
  rw [homologyMap_id, homologyMap_comp] at he
  calc
    homologyMap ℚ n P.map (homologyMap ℚ n q y) =
        homologyMap ℚ n k (homologyMap ℚ n j (homologyMap ℚ n q y)) := by
      rw [← hfactor, homologyMap_comp]
      rfl
    _ = homologyMap ℚ n k y := by
      exact congrArg (homologyMap ℚ n k) (congrArg (fun F => F y) he).symm
    _ = w := hy

#print axioms deformation_homology_lift
end HodgeLean.Foundations.Motives
