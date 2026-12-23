module

public import HodgeLean.Foundations.Library.ChernWhitney.LineChernFibrewiseEquivProofs

/-! # The first Chern class under a fibrewise linear isomorphism

Two complex line bundles over the same compact Hausdorff base have the same rational first
Chern class when a fibrewise complex-linear isomorphism and its inverse are continuous on the
total spaces. The statement is for rank one and for isomorphisms over the identity of the base.
-/

public section

open HodgeLean.Foundations.BundleResolution

namespace HodgeLean.Foundations.Library.ChernWhitney

/-- Isomorphic complex line bundles over a compact Hausdorff base have the same rational first Chern
class. Source: Milnor–Stasheff, *Characteristic Classes* (1974), §9, naturality of the Euler class
under bundle maps, and §14, the top Chern class as the Euler class (citation not checked against the
text); `bundleThom_pullback_of_chart_squares` for the chart transport. -/
theorem lineFirstChern_eq_of_fibrewiseLinearEquiv
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (E F : I1ComplexBundle T 1) (φ : ∀ t, E.fibre t ≃ₗ[ℂ] F.fibre t)
    (hφ : Continuous (fun z : Bundle.TotalSpace (Fin 1 → ℂ) E.fibre ↦
      (⟨z.proj, φ z.proj z.2⟩ : Bundle.TotalSpace (Fin 1 → ℂ) F.fibre)))
    (hφsymm : Continuous (fun z : Bundle.TotalSpace (Fin 1 → ℂ) F.fibre ↦
      (⟨z.proj, (φ z.proj).symm z.2⟩ : Bundle.TotalSpace (Fin 1 → ℂ) E.fibre))) :
    lineFirstChern E = lineFirstChern F :=
  lineFirstChern_eq_of_fibrewiseLinearEquiv_aux E F φ hφ hφsymm

#print axioms lineFirstChern_eq_of_fibrewiseLinearEquiv

end HodgeLean.Foundations.Library.ChernWhitney
