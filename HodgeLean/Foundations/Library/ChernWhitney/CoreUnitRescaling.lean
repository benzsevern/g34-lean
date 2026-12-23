module

public import HodgeLean.Foundations.Library.ChernWhitney.CoreUnitRescalingProofs

/-! # Unit rescalings between nearby rank-one cores

For a family of rank-one complex bundle cores over a compact Hausdorff base, with jointly open
base sets and jointly continuous coordinate changes, every member near a given parameter is
isomorphic to the member at that parameter by a fibrewise unit rescaling. The rescaling and its
inverse are continuous on the total spaces. The module uses Mathlib only. It makes no claim
about continuity of the rescaling on the base, about noncompact bases or about higher rank.
-/

public section

namespace HodgeLean.Foundations.Library.ChernWhitney

/-- Near each parameter, a continuous family of rank-one cores over a compact Hausdorff base is
isomorphic to its member at that parameter by a fibrewise unit rescaling. Source: Atiyah, *K-Theory*
(1967), §1.4, Lemma 1.4.3 (citation not checked against the text), extension of an isomorphism to a
neighbourhood; the method is adapted to an arbitrary parameter space. -/
theorem eventually_exists_unitRescaling_of_continuousCores
    {B T I : Type} [TopologicalSpace B] [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (core : B → VectorBundleCore ℂ T (Fin 1 → ℂ) I)
    (hbase : ∀ i, IsOpen {p : B × T | p.2 ∈ (core p.1).baseSet i})
    (hcoord : ∀ i j, ContinuousOn (fun p : B × T ↦ (core p.1).coordChange i j p.2)
      {p : B × T | p.2 ∈ (core p.1).baseSet i ∩ (core p.1).baseSet j}) (b₀ : B) :
    ∀ᶠ b in nhds b₀, ∃ u : T → ℂˣ,
      @Continuous (core b₀).TotalSpace (core b).TotalSpace
        (core b₀).toTopologicalSpace (core b).toTopologicalSpace
        (fun z ↦ ⟨z.proj, (u z.proj : ℂ) • (z.2 : Fin 1 → ℂ)⟩) ∧
      @Continuous (core b).TotalSpace (core b₀).TotalSpace
        (core b).toTopologicalSpace (core b₀).toTopologicalSpace
        (fun z ↦ ⟨z.proj, ((u z.proj)⁻¹ : ℂˣ) • (z.2 : Fin 1 → ℂ)⟩) :=
  eventually_exists_unitRescaling_of_continuousCores_aux core hbase hcoord b₀

#print axioms eventually_exists_unitRescaling_of_continuousCores

end HodgeLean.Foundations.Library.ChernWhitney
