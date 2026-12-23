module

public import HodgeLean.Papers.G34SupplyDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedRetainedSmoothingDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedGeometricPrymFamily

/-!
# The Proposition 4.6 endpoint in the form of Theorem A's `hCor47` binder

Adapter from the direct Proposition 4.6 premise `g34s_Prop46` at the printed Prym family to the
`hCor47` binder of `g34_actual_theoremA_of_premises`: for every germ of the base, Weil-class
algebraicity at the printed fibre over every point of the retained slit patch inside the germ.
The proof is definitional (evaluation of the premise at the selected printed cover index); the
content is that the endpoint's conclusion is exactly the binder at the actual objects.
Implication from `g34s_Prop46`; it is not evidence that the premise holds.
-/

noncomputable section

open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

/-- Proposition 4.6 and Corollary 4.7 at every printed fibre give the `hCor47` binder of
`g34_actual_theoremA_of_premises` on the retained slit patch inside any germ.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6 (`prop:supply`) and
Corollary 4.7 (`cor:everymember`), restricted to the retained smoothing slit of §8.2, Lemma 8.3
(checked against source). -/
public theorem g34_top_hCor47_of_Prop46
    (h : g34s_Prop46 markedPrintedGeometricPrymFamily.toPrymFamily)
    (germ : TopologicalSpace.Opens (Fin 17 → ℂ)) :
    ∀ u (hu : u ∈ (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ)) ∩
      (germ : Set (Fin 17 → ℂ))),
      wtr_WeilAlg (markedPrintedGeometricPrymFamily.toPrymFamily.fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩)) :=
  fun _ _ ↦ h _

#print axioms g34_top_hCor47_of_Prop46

end HodgeLean.Foundations.Program.G34Native
