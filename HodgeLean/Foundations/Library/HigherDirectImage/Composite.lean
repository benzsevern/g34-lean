module

public import HodgeLean.Foundations.Library.HigherDirectImage.CompositeProofs

/-!
# Higher direct images of a composite when the first map has no higher direct images
(unit C6 of the Leray chain C)

For continuous maps `f : X ⟶ Y`, `g : Y ⟶ Z` and an abelian sheaf `F` on `X` with
`R^q f_* F = 0` for all `q > 0`, `higherDirectImage_comp_iso_of_acyclic f g F hF q` is an
isomorphism `R^q(g ∘ f)_* F ≅ R^q g_*(f_* F)` in every degree `q`: the degenerate case of the
relative Leray (Grothendieck) spectral sequence. Higher direct images are the right derived
functors of `Stacks.Topology.pushforwardSheafFunctor` (the ported Stacks layer F1, R row 6), and
the comparison is the ported `Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso` (R row 7).

Used in `gm_sheaf_iso`, at `a = π̄ ∘ p` with `p` finite (finite fibres give the vanishing
hypothesis). Scope: general sheaf theory on topological spaces, abelian-group coefficients; no G34
term. Not claimed here: naturality in `F`, or compatibility with the long exact sequences.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.Topology

universe u

namespace HodgeLean.Foundations.Library.HigherDirectImage

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X Y Z : TopCat.{u}}

/-- **Leray for a composite with an acyclic first step.** If the higher direct images `R^q f_* F`,
`q > 0`, of an abelian sheaf `F` on `X` vanish, then for every `q`,
`R^q(g ∘ f)_* F ≅ R^q g_*(f_* F)`. Source: Stacks Project (online, 2026), Tag 015M (Lemma 13.22.2,
the Grothendieck spectral sequence, in its degenerate case; citation not checked against the text),
with Tag 01F4 (the Leray spectral sequence, relative form; citation not checked against the text);
ported `Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`. Paper: G34 v1.5, lem:gm ("Leray
for `a = π̄ ∘ p`"). -/
def higherDirectImage_comp_iso_of_acyclic (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hF : ∀ q : ℕ, 0 < q → IsZero (((pushforwardSheafFunctor f).rightDerived q).obj F))
    (q : ℕ) :
    ((pushforwardSheafFunctor (f ≫ g)).rightDerived q).obj F ≅
      ((pushforwardSheafFunctor g).rightDerived q).obj ((pushforwardSheafFunctor f).obj F) :=
  (Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso
      (pushforwardSheafFunctorCompIso f g) q).app F ≪≫
    Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso
      (pushforwardSheafFunctor f) (pushforwardSheafFunctor g)
      (fun I hI ↦ rightAcyclic_pushforward_of_injective f g I hI) F
      ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ F).2 hF) q

end HodgeLean.Foundations.Library.HigherDirectImage

end
