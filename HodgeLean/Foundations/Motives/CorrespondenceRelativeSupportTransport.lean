module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeExternalCupNaturality

@[expose] public section

/-! # Exact transport of original supported external cups along support equalities -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original identity comparison between equal complement supports. -/
def equalSupportPairMap (Y : TopCat.{0}) (A B : Closeds Y) (h : A = B) :
    TopPair.ofSubset (B : Set Y)ᶜ ⟶ TopPair.ofSubset (A : Set Y)ᶜ :=
  TopPair.ofSubsetHom (𝟙 Y) (by intro y hy; exact h.symm ▸ hy)

/-- Support transport is the original cohomology pullback of the identity comparison. -/
theorem supportTransport_relativeCohomologyMap (Y : TopCat.{0}) (A B : Closeds Y)
    (h : A = B) (n : ℕ) (β : RelativeCohomology ℚ (TopPair.ofSubset (A : Set Y)ᶜ) n) :
    hc9kc_transport h rfl β = relativeCohomologyMap ℚ n (equalSupportPairMap Y A B h) β := by
  subst B
  change β = relativeCohomologyMap ℚ n (𝟙 (TopPair.ofSubset (A : Set Y)ᶜ)) β
  rw [relativeCohomologyMap_id, LinearMap.id_apply]

/-- Transporting both factor supports transports the original supported
external cup through the induced equality of its product support. -/
theorem relativeExternalCup_transport_supports
    (X Y : TopCat.{0}) (S S' : Closeds X) (T T' : Closeds Y)
    (hS : S = S') (hT : T = T') (p q : ℕ)
    (α : RelativeCohomology ℚ (TopPair.ofSubset (S : Set X)ᶜ) p)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) q) :
    hc9kc_transport (Y := TopCat.of (X × Y))
      (congrArg₂ (fun (U : Closeds X) (V : Closeds Y) =>
        U.preimage (continuous_fst : Continuous (Prod.fst : X × Y → X)) ⊓
          V.preimage (continuous_snd : Continuous (Prod.snd : X × Y → Y))) hS hT)
      rfl (relativeExternalCup X Y S T p q α β) =
    relativeExternalCup X Y S' T' p q
      (hc9kc_transport (Y := X) hS rfl α) (hc9kc_transport (Y := Y) hT rfl β) := by
  subst S'
  subst T'
  rfl

end HodgeLean.Foundations.Motives
