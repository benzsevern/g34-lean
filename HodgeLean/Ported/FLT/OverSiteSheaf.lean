/-
Sheaf condition on the small-site topology `Scheme.overGrothendieckTopology P S` from the sheaf condition on
the presieves `Scheme.Cover.toPresieveOver 𝒰` of covers `𝒰 : Cover.{u}` (lane g34-hmod-port-drift1, FLT port).

Mathlib change this file bridges (Mathlib v4.36.0, `Mathlib/AlgebraicGeometry/Sites/Small.lean`):
`Scheme.overPretopology P S` is now the abbreviation `((Scheme.precoverage P).over S).toPretopology`, whose
coverings of `X : Over S` are all presieves whose image under `Over.forget S` is a jointly surjective family of
`P`-morphisms. Before the change its coverings were exactly the presieves `𝒰.toPresieveOver` of covers
`𝒰 : Cover.{u} (precoverage P) X.left` with `[𝒰.Over S]`, and FLT proofs (anthropics/fermats-last-theorem at
6e837e75) checked sheaf conditions by `rw [overGrothendieckTopology_eq_toGrothendieck_overPretopology,
Presieve.isSheaf_pretopology]; rintro X _ ⟨𝒰, h𝒰, rfl⟩`. The lemma below restores that reduction: a presheaf
that is a sheaf for every `𝒰.toPresieveOver` is a sheaf for `Scheme.overGrothendieckTopology P S`. It uses
`Scheme.mem_overGrothendieckTopology` (every covering sieve contains some `𝒰.toPresieveOver`),
`Presieve.isSheafFor_of_factorsThru`, and `Scheme.Cover.pullbackCoverOver` for the separatedness on pullbacks.
Recorded in docs/notes/g34-assembly/g34-hmod-port-drift1.md.
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Small

@[expose] public section

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Ported.FLT.OverSiteSheaf

/-- A presheaf on `Over S` that is a sheaf for the presieve `𝒰.toPresieveOver` of every cover
`𝒰 : Cover.{u} (precoverage P) X.left` of an `S`-scheme `X` (with `[𝒰.Over S]`) is a sheaf for
`Scheme.overGrothendieckTopology P S`. Replaces the reduction through `Presieve.isSheaf_pretopology` on the
pre-v4.36 `Scheme.overPretopology P S`, whose coverings were exactly these presieves.
Source: Mathlib v4.36.0, `Mathlib/AlgebraicGeometry/Sites/Small.lean` (`Scheme.mem_overGrothendieckTopology`,
`Scheme.overPretopology`) and `Mathlib/CategoryTheory/Sites/Coverage.lean` (`Presieve.isSheafFor_of_factorsThru`). -/
theorem isSheaf_overGrothendieckTopology_of_isSheafFor_toPresieveOver
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type w)
    (h : ∀ (X : Over S) (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) X.left) [𝒰.Over S],
      Presieve.IsSheafFor F 𝒰.toPresieveOver) :
    Presieve.IsSheaf (Scheme.overGrothendieckTopology P S) F := by
  intro X R hR
  obtain ⟨𝒰, _, hle⟩ := (Scheme.mem_overGrothendieckTopology P X R).1 hR
  refine Presieve.isSheafFor_of_factorsThru F (S := 𝒰.toPresieveOver) ?_ (h X 𝒰) ?_
  · intro Z g hg
    exact ⟨Z, 𝟙 Z, g, hle _ _ hg, Category.id_comp g⟩
  · intro Y f _
    refine ⟨(𝒰.pullbackCoverOver S f.left).toPresieveOver, (h Y _).isSeparatedFor, ?_⟩
    rintro Z g ⟨j⟩
    let i : 𝒰.I₀ := j
    exact ⟨(𝒰.X i).asOver S, pullback.snd (f.left.asOver S) ((𝒰.f i).asOver S), (𝒰.f i).asOver S,
      ⟨i⟩, Over.OverMorphism.ext (congrArg CommaMorphism.left
        (pullback.condition (f := f.left.asOver S) (g := (𝒰.f i).asOver S))).symm⟩

end HodgeLean.Ported.FLT.OverSiteSheaf
