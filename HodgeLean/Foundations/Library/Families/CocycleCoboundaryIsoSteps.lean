module

public import HodgeLean.Foundations.Library.Families.CocycleCoboundaryIsoStepsProofs

/-! # Cocycle coordinates related by a coboundary give isomorphic analytified lines

The converse of `ComplexRosatiCocycleTools.hasCocycleCoordinatesOfIso` combined with
`ComplexRosatiCocycleSteps.exists_ratio_of_hasCocycleCoordinates`: two invertible modules whose
cocycle coordinates differ by a holomorphic nowhere-zero coboundary have isomorphic analytifications.
Claimed: the implication for every smooth projective integral complex variety with a marked
uniformization. Not claimed: anything for a coboundary that vanishes somewhere. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace HodgeLean.Foundations.Library.Families.CocycleCoboundaryIsoSteps

/-- **Equivalent factors give isomorphic lines (S5).** If `M` has cocycle coordinates for the factor `e`
and `N` for `e'`, and a holomorphic nowhere-zero `f` on the cover satisfies
`f (z + λ_l) · e' l z = e l z · f z`, then the analytifications of `M` and `N` are isomorphic
(multiplication by `f` maps the `e'`-sections of `N` onto the `e`-sections of `M`, compatibly with
restriction and with the action of holomorphic functions). General library form: any smooth projective
integral complex variety with a marked uniformization. Used for
`WeilAnalyticGeneratorClassInputsProofs.nonempty_pullback_translateSnd_iso_of_productLineClass_eq_zero_aux`,
with `M` a class-zero line on `X ×_ℂ X` and `N` its translate by `(0, τ)`. Searched main:
`ComplexRosatiCocycleTools.hasCocycleCoordinatesOfIso` (the other direction),
`ComplexRosatiCocycleSteps.exists_ratio_of_hasCocycleCoordinates` (two coordinates of one module),
`TrivialCocycleProofs.analyticUnit_of_one_cocycle` (the factor `1` only),
`ThetaAmpleComparison.HasCocycleCoordinates.nonempty_twist` (twisting one coordinate system by a
coboundary) and the private `sameFactorAnalyticIso` of `FlatLineCoordinatesEvidenceProofs` (an iso from two
coordinate systems with one factor); the last two together give the iso (the route of the body), neither
alone does. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1 (factors of
automorphy that differ by a coboundary `f (z + λ) / f z` define isomorphic line bundles), citation not
checked against the text. -/
theorem nonempty_analytify_iso_of_cocycleCoordinates_coboundary {X : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X)
    {M N : X.left.Modules} (hM : Scheme.Modules.IsInvertible M)
    (hN : Scheme.Modules.IsInvertible N)
    {e e' : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (h : HasCocycleCoordinates X M u e) (h' : HasCocycleCoordinates X N u e')
    (f : b5_V (Fin u.rank → ℤ) u.filtration → ℂ) (hf : Differentiable ℂ f) (hf0 : ∀ z, f z ≠ 0)
    (hrel : ∀ l z, f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) * e' l z = e l z * f z) :
    Nonempty ((analytifyModules X).obj M ≅ (analytifyModules X).obj N) :=
  CocycleCoboundaryIsoStepsProofs.nonempty_analytify_iso_of_cocycleCoordinates_coboundary_aux u hM hN
    h h' f hf hf0 hrel

end HodgeLean.Foundations.Library.Families.CocycleCoboundaryIsoSteps

end

#print axioms HodgeLean.Foundations.Library.Families.CocycleCoboundaryIsoSteps.nonempty_analytify_iso_of_cocycleCoordinates_coboundary
