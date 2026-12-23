module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveGradedSectionMapProofs

@[expose] public section

/-! # Kernel of the graded section map

Claimed: for an affine base `S` and a homogeneous ideal `I` presenting `J` on the coordinate
charts (`ProjectiveGradedPresents`), a degree-`d` form `p` maps to zero in the sections of
`O_Z(d)` exactly when every coordinate `X i` has a power taking `p` into `I`. The statement
holds in every degree and needs no Noetherian hypothesis. It is assembled from the chart
statement `projectiveGradedSectionMap_chart_eq_zero_iff` by gluing over the coordinate charts.
Not claimed here: surjectivity of
the map in high degree (unit U1b of the H-hilb split), nor the comparison with the graded
quotient (`projectiveFlattening_gradedComparison`), which reads this statement together with
`gradedSaturationEventually`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On the chart over `D₊(X i)`, the image of a form restricts to zero exactly when its ratio
`p / X i ^ d` lies in the ideal of the subscheme on that chart, read through an identification
of `ℙⁿ_S` with `Proj` of the polynomial ring over `Γ(S)`.
Source: Stacks Project (2026), Tag 01M3, §27.8 (checked against source); Hartshorne, Algebraic
Geometry (1977), Prop. II.5.12 (citation not checked against the text). -/
theorem projectiveGradedSectionMap_chart_eq_zero_iff (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (e : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤)) ≅
      Product (degreeProjectiveSpace n) S)
    (hfst : letI : Algebra ℂ Γ(S.left, ⊤) :=
        (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
      e.hom ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom =
        ProjSpace.map ℂ Γ(S.left, ⊤) n)
    (hsnd : e.hom ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom =
      ProjSpace.π Γ(S.left, ⊤) n ≫ S.left.isoSpec.inv)
    (d : ℕ) (p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d)
    (i : Fin (n + 1)) :
    let q := J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom
    let π := J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom
    let G := (Scheme.Modules.pullback q).obj (projectiveDegreeTwist n d)
    G.presheaf.map (homOfLE (show q ⁻¹ᵁ ProjSpace.standardOpen ℂ n i ≤ π ⁻¹ᵁ ⊤ from
        fun _ _ => Set.mem_univ _)).op
        (projectiveGradedSectionMap n J d p) = 0 ↔
      ProjSpace.homogeneousRatioSection Γ(S.left, ⊤) n d p i ∈
        (J.comap e.hom).ideal ⟨ProjSpace.standardOpen Γ(S.left, ⊤) n i,
          Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one Γ(S.left, ⊤) n i) Nat.one_pos⟩ :=
  ProjectiveGradedSectionMapProofs.projectiveGradedSectionMap_chart_eq_zero_iff_aux n J e hfst hsnd
    d p i

#print axioms projectiveGradedSectionMap_chart_eq_zero_iff

/-- A form maps to zero in the sections of `O_Z(d)` exactly when it lies in the chart saturation of
a presenting ideal. Source: Stacks Project (2026), Tag 01YR, §30.14 and Tag 01M3, §27.8 (checked
against source); Hartshorne, Algebraic Geometry (1977), Exercise II.5.10 and Prop. II.5.15 (citation
not checked against the text). -/
theorem projectiveGradedSectionMap_eq_zero_iff (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (I : Ideal (MvPolynomial (Fin (n + 1)) Γ(S.left, ⊤)))
    (hIJ : ProjectiveGradedPresents n I J) (d : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d) :
    projectiveGradedSectionMap n J d p = 0 ↔
      ∀ i : Fin (n + 1), ∃ k : ℕ, MvPolynomial.X i ^ k * p.val ∈ I :=
  ProjectiveGradedSectionMapProofs.projectiveGradedSectionMap_eq_zero_iff_aux n J I hIJ d p

example (n : ℕ) {S : Over (Spec ↧ℂ)} [IsAffine S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (I : Ideal (MvPolynomial (Fin (n + 1)) Γ(S.left, ⊤)))
    (hIJ : ProjectiveGradedPresents n I J) (d : ℕ) :
    projectiveGradedSectionMap n J d 0 = 0 ↔
      ∀ i : Fin (n + 1), ∃ k : ℕ,
        MvPolynomial.X i ^ k * (0 : MvPolynomial.homogeneousSubmodule (Fin (n + 1))
          Γ(S.left, ⊤) d).val ∈ I :=
  projectiveGradedSectionMap_eq_zero_iff n J I hIJ d 0

#print axioms projectiveGradedSectionMap_eq_zero_iff

end HodgeLean.Foundations.Library.Hilbert
