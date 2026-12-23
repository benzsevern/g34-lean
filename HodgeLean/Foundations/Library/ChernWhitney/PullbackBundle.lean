module

public import HodgeLean.Foundations.Library.ChernWhitney.ChartTransport

@[expose] public section

/-! # The actual topological pullback of a complex bundle -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicTopology.Singular Bundle
open HodgeLean.Foundations.BundleThom HodgeLean.Foundations.BundleResolution
namespace HodgeLean.Foundations.Library.ChernWhitney

variable {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
variable {k : ℕ} (F : I1ComplexBundle C k) (g : C(B, C))

/-- The pullback bundle, with the induced total-space topology.
Source: Milnor–Stasheff, Characteristic Classes, §3, induced bundles. -/
def pullbackBundle : I1ComplexBundle B k where
  fibre := (g : B → C) *ᵖ F.fibre
  addGroup := fun b => inferInstanceAs (AddCommGroup (F.fibre (g b)))
  module := inferInstance
  fibreTopology := inferInstance
  totalTopology := inferInstance
  fiberBundle := inferInstance
  vectorBundle := inferInstance

/-- The canonical pullback total-space map preserves the complement of zero.
Source: Milnor–Stasheff, Characteristic Classes, §3, induced bundles. -/
def pullbackPairMap :
    TopPair.ofSubset (X := i1_totalSpace k (pullbackBundle F g).fibre)
      (i1_zeroSupport k (pullbackBundle F g).fibre)ᶜ ⟶
    TopPair.ofSubset (X := i1_totalSpace k F.fibre) (i1_zeroSupport k F.fibre)ᶜ :=
  TopPair.ofSubsetHom (TopCat.ofHom
    ⟨Pullback.lift (g : B → C), Pullback.continuous_lift (Fin k → ℂ) F.fibre g⟩)
      (fun _ h => h)

end HodgeLean.Foundations.Library.ChernWhitney
