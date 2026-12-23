module

public import Mathlib.Topology.FiberBundle.Trivialization
public import HodgeLean.Foundations.Library.Families.BundleTriviality

@[expose] public section

/-! # A trivialization over an open set from a homeomorphism over it

For a continuous `proj : Z → B`, an open `U ⊆ B` with a point `b ∈ U`, a nonempty `F` and
a homeomorphism `Φ : proj ⁻¹' U ≃ₜ U × F` over `U`, `exists_trivialization_of_preimageHomeomorph`
gives a Mathlib `Bundle.Trivialization F proj` with base set exactly `U`.

The global case `U = univ` is `BundleTriviality.ofHomeomorph`. Here `ofHomeomorph` is applied to the
restricted projection `proj ⁻¹' U → U`, and the result is extended along Mathlib's
`Trivialization.codExtend` (base `U → B`, needs `b ∈ U`) and `Trivialization.domExtend` (total space
`proj ⁻¹' U → Z`, needs `Nonempty F`), as in `BundleTriviality.pullback_locallyTrivial`.
Consumer: the body of `ehresmann_locallyTrivial_aux`. -/

noncomputable section

open Set Topology Bundle

namespace HodgeLean.Foundations.Library.Families.EhresmannFlow

/-- **Trivialization over an open set (unit E0).** A homeomorphism `Φ : proj ⁻¹' U ≃ₜ U × F` over an
open set `U ∋ b` of the base of a continuous map `proj : Z → B` with nonempty fibre type `F` comes
from a Mathlib trivialization of `proj` with base set `U`.
Source: `BundleTriviality.ofHomeomorph` with Mathlib `Bundle.Trivialization.codExtend` and
`Bundle.Trivialization.domExtend` (`Mathlib/Topology/FiberBundle/Trivialization.lean`). -/
theorem exists_trivialization_of_preimageHomeomorph {Z B F : Type*} [TopologicalSpace Z]
    [TopologicalSpace B] [TopologicalSpace F] (proj : Z → B) (hproj : Continuous proj)
    {U : Set B} (hU : IsOpen U) (Φ : proj ⁻¹' U ≃ₜ U × F) (hΦ : ∀ z, ((Φ z).1 : B) = proj z)
    {b : B} (hb : b ∈ U) [Nonempty F] :
    ∃ e : Trivialization F proj, e.baseSet = U := by
  let e₁ : Trivialization F (fun z : proj ⁻¹' U ↦ (⟨proj z, z.2⟩ : U)) :=
    BundleTriviality.ofHomeomorph _ Φ (fun z ↦ Subtype.ext (hΦ z))
  let e₂ : Trivialization F (fun z : proj ⁻¹' U ↦ proj z) := e₁.codExtend hU ⟨b, hb⟩
  have : Nonempty (Z → F) := ⟨fun _ ↦ Classical.arbitrary F⟩
  refine ⟨Trivialization.domExtend (hU.preimage hproj) e₂,
    Set.ext fun x ↦ ⟨?_, fun hx ↦ ⟨⟨x, hx⟩, mem_univ _, rfl⟩⟩⟩
  rintro ⟨u, -, rfl⟩
  exact u.2

end HodgeLean.Foundations.Library.Families.EhresmannFlow
