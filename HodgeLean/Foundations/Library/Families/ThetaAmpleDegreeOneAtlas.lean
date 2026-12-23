module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneAtlasProofs

/-! # The section atlas over a marked uniformization

For a projective presentation `𝔓` of a sheaf `M` by global sections whose map to projective space
is a closed immersion, the cover of a marked uniformization `u` carries a lattice-periodic
projective atlas (`bh8_ProjectiveAtlas` over `Λu = MarkedUniformization.lattice u`) whose lift in
the chart `i p` is the vector of coordinate ratios `σ k / σ (i p)` of `𝔓` read through `u.cover`
(`MarkedUniformization.IsSectionAtlas`). This is `bh8_projective_atlas` with the presentation as
a parameter, `u.cover` in place of the exponential and `Λu` in place of `abelianPeriodLattice`.
The atlas is assembled in `ThetaAmpleDegreeOneAtlasProofs` from the chart lifts
`MarkedUniformization.chartLift`; the immersion field rests on `chartLift_fderiv_injective`, which
rests on the steps `isOpenMap_cover` (I1), `exists_isHolFun_comp_cover_eq` (I2) and
`exists_analyticAt_comp_chartLift` (I3).
Claimed: an implication from the closed-immersion presentation. Not claimed: anything about the
curvature of the atlas (unit C2) or the factor of a global lift (unit C3).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Foundations.Program HodgeLean.Adapters
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace MarkedUniformization

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- **Section atlas (C1).** A closed-immersion presentation by sections gives a periodic projective
atlas of the cover whose local lifts are the coordinate ratios of the presentation. Source:
Griffiths–Harris, *Principles of Algebraic Geometry* (1978), Ch. 0 §§2 and 4 (citation not checked
against the text); Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §4.5 (citation not
checked against the text); `bh8_projective_atlas` for the exponential cover. -/
theorem exists_sectionAtlas (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) [IsClosedImmersion 𝔓.toProj] :
    ∃ (A : bh8_ProjectiveAtlas u.dim u.lattice)
      (i : b5_V (Fin u.rank → ℤ) u.filtration → Fin (N + 1)), u.IsSectionAtlas 𝔓 A i :=
  exists_sectionAtlas_aux u 𝔓

/-- **The cover is open (C1, step I1).** Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd
ed. (2004), §1.1 (citation not checked against the text); Bourbaki, *General Topology*, I §9.4
(citation not checked against the text). -/
theorem isOpenMap_cover (u : MarkedUniformization X) : IsOpenMap u.cover :=
  isOpenMap_cover_aux u

/-- **Local linear coordinates descend (C1, step I2).** If the cover is open, a complex-linear
functional on the cover agrees near any point with the pullback along `u.cover` of a holomorphic
function on `X`. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1
(citation not checked against the text). -/
theorem exists_isHolFun_comp_cover_eq (u : MarkedUniformization X) (hopen : IsOpenMap u.cover)
    (z : b5_V (Fin u.rank → ℤ) u.filtration)
    (φ : b5_V (Fin u.rank → ℤ) u.filtration →L[ℂ] ℂ) :
    ∃ (W : Opens (ComplexPoint X)) (g : ComplexPoint X → ℂ), u.cover z ∈ W ∧
      (HodgeLean.Foundations.Analytic.f4_analytification X).IsHolFun (fun x : W ↦ g x) ∧
      ∀ᶠ w in nhds z, g (u.cover w) = φ w :=
  exists_isHolFun_comp_cover_eq_aux u hopen z φ

/-- **Holomorphic functions factor through the chart lift (C1, step I3).** Near a point over the
chart `chartOpen 𝔓 i` of a closed immersion by sections, the pullback of a holomorphic function on
`X` is an analytic function of `chartLift 𝔓 i`. Source: Griffiths–Harris, *Principles of Algebraic
Geometry* (1978), Ch. 0 §2 (citation not checked against the text); Serre, GAGA (1956), §2 (citation
not checked against the text). -/
theorem exists_analyticAt_comp_chartLift (u : MarkedUniformization X) {M : X.left.Modules}
    {N : ℕ} (𝔓 : M.ProjPresentation X.hom N) [IsClosedImmersion 𝔓.toProj] (i : Fin (N + 1))
    (z : b5_V (Fin u.rank → ℤ) u.filtration) (hz : z ∈ u.chartDomain 𝔓 i)
    (W : Opens (ComplexPoint X)) (g : ComplexPoint X → ℂ) (hzW : u.cover z ∈ W)
    (hg : (HodgeLean.Foundations.Analytic.f4_analytification X).IsHolFun (fun x : W ↦ g x)) :
    ∃ G : (Fin (N + 1) → ℂ) → ℂ, AnalyticAt ℂ G (u.chartLift 𝔓 i z) ∧
      ∀ᶠ w in nhds z, g (u.cover w) = G (u.chartLift 𝔓 i w) :=
  exists_analyticAt_comp_chartLift_aux u 𝔓 i z hz W g hzW hg

/-- **Chart lifts are immersive (C1, immersion step).** The derivative of the affine chart
coordinates `chartLift 𝔓 i` of a closed immersion by sections is injective at every point of the
cover over the chart. Source: Griffiths–Harris, *Principles of Algebraic Geometry* (1978), Ch. 0 §2
(citation not checked against the text); Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed.
(2004), §1.1 (citation not checked against the text). -/
theorem chartLift_fderiv_injective (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) [IsClosedImmersion 𝔓.toProj] (i : Fin (N + 1))
    (z : b5_V (Fin u.rank → ℤ) u.filtration) (hz : z ∈ u.chartDomain 𝔓 i) :
    Function.Injective (fderiv ℂ (u.chartLift 𝔓 i) z) :=
  chartLift_fderiv_injective_aux u 𝔓 i z hz

example (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) [IsClosedImmersion 𝔓.toProj] :
    ∃ A : bh8_ProjectiveAtlas u.dim u.lattice, A.N = N := by
  obtain ⟨A, i, hA⟩ := exists_sectionAtlas u 𝔓
  exact ⟨A, hA.N_eq⟩

end MarkedUniformization

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
