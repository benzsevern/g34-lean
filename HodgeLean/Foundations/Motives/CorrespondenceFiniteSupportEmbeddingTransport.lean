module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteSupportEmbedding

@[expose] public section

/-! # Finite-support embeddings with a specified source support
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual embedding pair with its specified inverse-image support.
Source: Hatcher, Algebraic Topology, §2.1. -/
def specifiedSupportPairMap {X Y : TopCat.{0}} (f : X ⟶ Y)
    (A : Set X) (B : Set Y) (hAB : f ⁻¹' B = A) :
    TopPair.ofSubset (X := X) Aᶜ ⟶ TopPair.ofSubset (X := Y) Bᶜ :=
  TopPair.ofSubsetHom f (fun x hx h => hx (hAB ▸ h))

/-- The contribution naturality formula retains the specified source support
and the original point instead of transporting their types.
Source: Hatcher, Algebraic Topology, §2.2, excision. -/
theorem finiteSupportContribution_embedding_transport
    {X Y : TopCat.{0}} [T1Space X] [T1Space Y]
    (f : X ⟶ Y) (hf : Function.Injective f)
    (A : Set X) (B : Set Y) (hAB : f ⁻¹' B = A)
    (hA : A.Finite) (hB : B.Finite) (n : ℕ) (x : A)
    (α : RelativeHomology ℚ (pointComplementPair x.val) n) :
    relativeHomologyMap ℚ n (specifiedSupportPairMap f A B hAB)
      (finiteSupportContribution X A hA n x α) =
    finiteSupportContribution Y B hB n ⟨f x.val, hAB.symm ▸ x.property⟩
      (relativeHomologyMap ℚ n (injectivePointPairMap f hf x.val) α) := by
  subst A
  exact finiteSupportContribution_embedding f hf B hB hA n x α

end HodgeLean.Foundations.Motives
