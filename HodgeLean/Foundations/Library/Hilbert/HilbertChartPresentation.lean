module

public import HodgeLean.Foundations.Library.Hilbert.HilbertChartPresentationProofs

/-! # The standard charts of a projective family over an affine open are affine (H-hilb U9)

For a projective morphism `p : A ⟶ S` with its chosen presentation `A ⊂ ℙᵈ_S`, a base change
`h : H ⟶ S`, a closed subscheme `Z ⊂ A ×_S H` and an affine open `U` of `H`, the chart
`W i = Z_U ∩ D₊(x_i)` (`chartOpen`) is a closed subscheme of `D₊(x_i) ×_S U`, the affine space
`Spec Γ(H, U)[x_k / x_i]`. So `W i` is affine, the chart map
`ψ i : Γ(H, U)[x₀, …, x_d] → Γ(Z, W i)` (`chartRingHom`) is surjective, and the charts are
compatible on overlaps (`chartOverlapCompatible`). This is the one input of the generation step
`chartKIdeal_highTwist_generate_of_charts` (module `HilbertHighTwistGenerate`); it is chart
geometry of `ℙᵈ` and closed immersions, with no cohomology.

Its proof is in `HilbertChartPresentationProofs` (modules `HilbertChartAffine`, `HilbertChartSurjective`,
`HilbertChartOverlap`).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

/-- The chart presentation of a closed subscheme of `ℙᵈ` over an affine open: every chart
`W i = Z_U ∩ D₊(x_i)` is affine, every chart map `ψ i` is surjective (`W i` is closed in
`Spec Γ(H, U)[x_k / x_i]`, with `ψ i` the induced map on sections), and the charts are compatible on
overlaps. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), §II.2, Prop. 2.5(b) (`D₊(x_i)` is
the spectrum of the degree-zero part of `S_{x_i}`), §II.7 (`ℙⁿ_S = ℙⁿ_ℤ ×_ℤ S`), Ex. II.3.11(b) (a
closed subscheme of an affine scheme is affine, cut out by an ideal of its coordinate ring) and
§II.5, Prop. 5.15 (the standard charts of a closed subscheme of `ℙⁿ_A`) (citation not checked
against the text). -/
theorem chartOpen_affinePresentation {S A H : Scheme.{0}} (p : A ⟶ S) [IsProjective p]
    (h : H ⟶ S) (Z : (pullback p h).IdealSheafData) (U : H.affineOpens) :
    (∀ i, IsAffineOpen (chartOpen p h Z U i)) ∧
      (∀ i, Function.Surjective (chartRingHom p h Z U i)) ∧ chartOverlapCompatible p h Z U :=
  HilbertChartPresentationProofs.chartOpen_affinePresentation_aux p h Z U

#print axioms chartOpen_affinePresentation

end HodgeLean.Foundations.Library.Hilbert
