module
-- shake: keep-all

public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.ProperBaseChangeAbelian
import HodgeLean.Foundations.Library.HigherDirectImage.FiniteFibresProofs

/-! A step of `lem:gm` (G34 v1.5: "the finite map `p` has no higher direct images"), as a general
statement for abelian sheaves on topological spaces: for a proper separated continuous map with
finite fibres, `R^q f_* F = 0` for every abelian sheaf `F` and every `q > 0`, higher direct images
being the right derived functors of the direct image (`(pushforwardSheafFunctor f).rightDerived q`,
the ported Stacks layer F1). It is the ported
`TopologicalSpace.ProperBaseChange.isZero_rightDerived_pushforward_of_isZero_fiber` (proper base
change at a point) with the fibre hypothesis supplied by finiteness: a finite fibre of a separated
map is discrete, and higher cohomology on a discrete space vanishes. Implication from properness,
separatedness and finite fibres; the hypothesis form matches the `hF` binder of the ported
degenerate Leray `sheafHIsoOfIsZeroHigherDirectImage` and of unit C6. Not claimed: any statement in
degree `0`, any coefficient ring other than `ℤ` (abelian groups), the comparison
`p_* K = j_* p°_* K` (unit C4). -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Topology

universe u

namespace HodgeLean.Foundations.Library.HigherDirectImage

/-- **A finite map has no higher direct images.** Let `f : X ⟶ Y` be a proper, separated
continuous map of topological spaces whose fibres are finite. Then for every abelian sheaf `F` on
`X` and every `q > 0` the higher direct image `R^q f_* F` is zero.
Source: The Stacks Project, 2026 online edition, chapter Cohomology of Sheaves, §18, Lemma 18.1
(Tag 09V5, proper base change at a point; checked against source), applied through the ported `isZero_rightDerived_pushforward_of_isZero_fiber`
(AxiomMath_Weil commit 27cdb20, `ProperBaseChangeAbelian.lean`); weil-qsqrt3 v1.5, §8.1, proof of
Lemma `lem:gm`, TeX l. 472 ("the finite map `p` has no higher direct images"; checked against
source). PAPER: lem:gm proof l.472 (step S3, feeding the Leray step S4, `R¹a_*K = R¹π̄_*(p_*K)`). -/
theorem isZero_higherDirectImage_of_finite_fibres {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (hfin : ∀ y : Y, ((f.hom : X → Y) ⁻¹' {y}).Finite)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (q : ℕ) (hq : 0 < q) :
    IsZero (((pushforwardSheafFunctor f).rightDerived q).obj F) :=
  isZero_higherDirectImage_of_finite_fibres_aux f hf hsep hfin F q hq

/-- The vanishing in degree `1`, the degree the Leray step S4 of `lem:gm` reads. -/
example {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : IsProperMap (f.hom : X → Y))
    (hsep : IsSeparatedMap (f.hom : X → Y)) (hfin : ∀ y : Y, ((f.hom : X → Y) ⁻¹' {y}).Finite)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    IsZero (((pushforwardSheafFunctor f).rightDerived 1).obj F) :=
  isZero_higherDirectImage_of_finite_fibres f hf hsep hfin F 1 one_pos

end HodgeLean.Foundations.Library.HigherDirectImage
