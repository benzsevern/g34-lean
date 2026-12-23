module

public import HodgeLean.Foundations.Library.Families.FramedPolarizedFamilyBaseChange
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianSchemeOfType

@[expose] public section

/-! # The polarization block of a relative abelian scheme over a scheme over `ℂ`

`RelativePolarizationBlock M A` bundles the four polarization fields of `AlgebraicModuliCarrier`
(`HodgeLean/Foundations/Program/G34Native/AlgebraicModuliCarrierDefs.lean`: `polarizationDim`,
`polarization`, `polarizationOverBase`, `projectiveEmbedding`) for a relative abelian scheme `A` over
`M`: a map `A ⟶ ℙᵈ_ℂ` over `ℂ` whose pairing with the structure map is a closed immersion into
`M ×_ℂ ℙᵈ_ℂ`. `RelativePolarizationBlock.baseChange` pulls a block back along `g : T ⟶ M`, with the
fields of `polarizationBlock_baseChange` (H-mod unit A2-1).

`SatisfyingPolarizedFamily Q πM pt` bundles a relative abelian scheme over a fine moduli `M` (over `ℂ`) of
`Satisfying` polarised abelian schemes, its identification with each object along the object's point
(A2u-2P's conclusion), and a polarization block: the paper's universal family `f : 𝒜 → ℳ` with the relatively
ample line bundle of lem:locus l.357.

Used by HM-A2c-2 round 2 (route (ii)): the carrier over the cover `Hθ` with family
`b1_baseChange 𝒜 c.left` takes `𝒜` and its block from such a family, the block base-changed along `c`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hilbert

namespace HodgeLean.Foundations.Library.Families

/-- **A polarization block** of a relative abelian scheme `A` over `M` (a scheme over `ℂ`): a dimension `d`, a map
`A ⟶ ℙᵈ_ℂ` over `ℂ`, and the closed immersion of `A` into `M ×_ℂ ℙᵈ_ℂ` it gives with the structure map.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.357 (the smooth projective
family `f : 𝒜 → ℳ` with a relatively ample line bundle; checked against source); Hartshorne, *Algebraic Geometry*
(1977), II.4.8 and II.7 (projective morphisms; citation not checked against the text). -/
structure RelativePolarizationBlock (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) where
  dim : ℕ
  pol : A.total.left ⟶ (degreeProjectiveSpace dim).left
  overBase : A.total.hom ≫ M.hom = pol ≫ (degreeProjectiveSpace dim).hom
  closedImmersion : IsClosedImmersion (pullback.lift A.total.hom pol overBase)

/-- **The base change of a polarization block** along `g : T ⟶ M`: the same dimension, the projection followed by
the polarization, and the closed immersion of `polarizationBlock_baseChange`.
Source: Mathlib `IsClosedImmersion.isStableUnderBaseChange`; Hartshorne, *Algebraic Geometry* (1977),
Ex. II.3.11(a) (citation not checked against the text); `polarizationBlock_baseChange`. -/
def RelativePolarizationBlock.baseChange {M T : Over (Spec ↧ℂ)} {A : RelativeAbelianScheme M.left}
    (P : RelativePolarizationBlock M A) (g : T ⟶ M) :
    RelativePolarizationBlock T (b1_baseChange A g.left) where
  dim := P.dim
  pol := pullback.fst A.total.hom g.left ≫ P.pol
  overBase := (polarizationBlock_baseChange A P.pol P.overBase P.closedImmersion g).fst
  closedImmersion := (polarizationBlock_baseChange A P.pol P.overBase P.closedImmersion g).snd

/-- The base-changed block keeps the dimension and is the projection followed by the polarization.
Source: `RelativePolarizationBlock.baseChange` (by definition). -/
theorem RelativePolarizationBlock.baseChange_pol {M T : Over (Spec ↧ℂ)} {A : RelativeAbelianScheme M.left}
    (P : RelativePolarizationBlock M A) (g : T ⟶ M) :
    (P.baseChange g).dim = P.dim ∧ (P.baseChange g).pol = pullback.fst A.total.hom g.left ≫ P.pol :=
  ⟨rfl, rfl⟩

/-- **A universal family with a polarization block** over a fine moduli `M` of `Satisfying` polarised abelian
schemes over `ℂ`: a relative abelian scheme `A` over `M`, an identification of its base change along the point of
each object with that object, and a polarization block of `A` over `Over.mk πM`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.150 ("a universal abelian
scheme") and §6 lem:locus l.357 ("the smooth projective family"; checked against source); FLT port of
anthropics/fermats-last-theorem at 6e837e75, `PolarisedAbelianScheme.Satisfying.IsFineModuli` (statement checked
against source). -/
structure SatisfyingPolarizedFamily {g d n : ℕ}
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop) {M : Scheme.{0}}
    (πM : M ⟶ Spec (CommRingCat.of ℂ))
    (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM) where
  A : RelativeAbelianScheme M
  pointIso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
    (X : PolarisedAbelianScheme.Satisfying g d n Q S),
    Nonempty ((b1_baseChange A (pt S s X).1).total ≅ Over.mk X.val.f)
  block : RelativePolarizationBlock (Over.mk πM) A

end HodgeLean.Foundations.Library.Families
