module

public import HodgeLean.Foundations.Library.SheafLocalSystem.OfLocallyConstantDefs

@[expose] public section

/-!
# Fibre identifications of a locally constant sheaf with a local system (unit C17, data)

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 (the σ-part of `R¹a_*K` is a local system on `B`
whose fibre at `b` is the σ-part of the cohomology of the curve `C_b`).
Paper silent on the comparison steps; standard sources: proper base change (Iversen,
Cohomology of Sheaves, VII.1) and sheaf ≅ singular cohomology on manifolds (Bredon, Sheaf Theory
III), citation not checked against the text.

Unit C17 of the Leray chain C. A `FibreIdentification F L` between a sheaf `F` of
`ℚ`-modules on `B` and a rational local system `L` on `B` is a family of `ℚ`-linear bijections
`e_b : F_b → L_b` from the stalks onto the fibres that sends the germs of every section of `F` over
an open `U` to a flat section of `L` over `U`. It is the datum that proper base change at `b`
(the stalk of `R¹a_*ℚ` is the cohomology of the fibre) produces, and from which flatness follows
(`fibreIdentification_transport` in `IsotypicPrym`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.SheafLocalSystem

/-- A fibre identification of a sheaf `F` of `ℚ`-modules on `B` with a rational local system `L` on
`B`: `ℚ`-linear bijections `e_b : F_b → L_b` from the stalks onto the fibres such that, for every open
`U` and every section `s ∈ F(U)`, the family `x ↦ e_x(s_x)` of the images of the germs is a flat
section of `L` over `U`. Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990),
§2.7 (a morphism of locally constant sheaves is determined by its stalk maps; citation not checked
against the text); Iversen, *Cohomology of Sheaves*, Universitext (1986), §VII.1 (proper base change
identifies the stalk of `R^q f_* F` at `b` with the cohomology of the fibre; citation not checked
against the text). PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.468 (the local system
`Hom_{K[G]}(V_σ, R¹a_*K)` on `B`). -/
structure FibreIdentification {B : Type} [TopologicalSpace B]
    (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B)) (L : d1_LocalSystem B) where
  /-- The stalk-to-fibre maps. -/
  e : ∀ b : B, ToType (F.presheaf.stalk b) →ₗ[ℚ] L.fiber b
  /-- Each stalk-to-fibre map is bijective. -/
  bijective : ∀ b : B, Function.Bijective (e b)
  /-- The images of the germs of a section form a flat section. -/
  flat : ∀ (U : Opens B) (s : ToType (F.presheaf.obj (op U))),
    L.IsFlatSection U (fun x ↦ e x (F.presheaf.germ U x x.2 s))

end HodgeLean.Foundations.Library.SheafLocalSystem
