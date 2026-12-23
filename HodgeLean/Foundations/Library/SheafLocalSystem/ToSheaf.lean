module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ToSheafProofs

@[expose] public section

/-!
# The sheaf of flat sections of a rational local system (unit C1 of the Leray chain C)

Statements about `d1_LocalSystem.toSheaf`, the sheaf of `ℚ`-modules of flat sections of a
rational local system `L` on a space `B`: evaluating a germ at its point
(`stalkToFiber_germ`) is a bijection from the stalk at `x` onto the fibre `L_x` when `B` is
locally path-connected and semilocally simply connected (`stalkToFiber_bijective`), so the stalk
is isomorphic to the fibre (`toSheaf_stalk`), and the isomorphism is evaluation of germs
(`toSheaf_stalk_hom_germ`).

Semilocal simple connectedness is spelled out as a binder: every point has a neighbourhood `U`
such that any two paths inside `U` with the same end points are homotopic in `B` (Hatcher,
*Algebraic Topology*, §1.3, p. 64; with local path-connectedness this is the usual condition).

Scope: general topology and linear algebra of local systems; no G34 term. Used where local systems
are read as sheaves of flat sections (G34 v1.5, lem:gm). The coefficients are `ℚ`, as in
`d1_LocalSystem`; a `K`-structure is not attached here. Not claimed: the converse (a locally
constant sheaf is the sheaf of a local system; unit C2), nor any statement on cohomology.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type} [TopologicalSpace B]

/-- The map from the stalk of the sheaf of flat sections to the fibre sends the germ of a flat
section `s` at `x` to its value `s x`. Source: Kashiwara–Schapira, *Sheaves on Manifolds*,
Grundlehren 292 (1990), §2.7 (citation not checked against the text); Mathlib
`TopCat.stalkToFiber_germ` (the same statement for sheaves of types). Paper silent (lem:gm treats
local systems as locally constant sheaves); standard source: Iversen, Cohomology of Sheaves, I.8 /
Kashiwara-Schapira, Sheaves on Manifolds §2.7 (here: Kashiwara–Schapira §2.7, citation not checked
against the text). -/
theorem stalkToFiber_germ (L : d1_LocalSystem B) (U : Opens B) (x : B) (hx : x ∈ U)
    (s : L.flatSections U) :
    (L.stalkToFiber x).hom (L.toSheaf.presheaf.germ U x hx s) = s.1 ⟨x, hx⟩ :=
  stalkToFiber_germ_aux L U x hx s

example (L : d1_LocalSystem B) (x : B) :
    (L.stalkToFiber x).hom (L.toSheaf.presheaf.germ ⊤ x trivial 0) = 0 :=
  stalkToFiber_germ L ⊤ x trivial 0

/-- On a locally path-connected, semilocally simply connected space, evaluation of germs is a
bijection from the stalk at `x` of the sheaf of flat sections onto the fibre `L_x`. Source:
Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (locally constant sheaves;
citation not checked against the text); Hatcher, *Algebraic Topology* (2002), §1.3, p. 64 (the
hypothesis on `B`; citation not checked against the text). Paper silent (lem:gm treats local systems
as locally constant sheaves); standard source: Iversen, Cohomology of Sheaves, I.8 /
Kashiwara-Schapira, Sheaves on Manifolds §2.7 (here: Kashiwara–Schapira §2.7, citation not checked
against the text). -/
theorem stalkToFiber_bijective (L : d1_LocalSystem B) [LocallyPathConnectedSpace B]
    (hsl : ∀ x : B, ∃ U ∈ nhds x, ∀ (y z : B) (γ γ' : Path y z),
      (∀ t, γ t ∈ U) → (∀ t, γ' t ∈ U) → γ.Homotopic γ')
    (x : B) :
    Function.Bijective (L.stalkToFiber x).hom :=
  stalkToFiber_bijective_aux L hsl x

example (L : d1_LocalSystem B) [LocallyPathConnectedSpace B] [SimplyConnectedSpace B] (x : B) :
    Function.Bijective (L.stalkToFiber x).hom :=
  stalkToFiber_bijective L
    (fun _ ↦ ⟨Set.univ, Filter.univ_mem, fun _ _ γ γ' _ _ ↦
      SimplyConnectedSpace.paths_homotopic γ γ'⟩) x

/-- The stalk at `x` of the sheaf of flat sections is isomorphic to the fibre `L_x`, by evaluation
of germs. Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (citation
not checked against the text). Paper silent (lem:gm treats local systems as locally constant
sheaves); standard source: Iversen, Cohomology of Sheaves, I.8 / Kashiwara-Schapira, Sheaves on
Manifolds §2.7 (here: Kashiwara–Schapira §2.7, citation not checked against the text). -/
def toSheaf_stalk (L : d1_LocalSystem B) [LocallyPathConnectedSpace B]
    (hsl : ∀ x : B, ∃ U ∈ nhds x, ∀ (y z : B) (γ γ' : Path y z),
      (∀ t, γ t ∈ U) → (∀ t, γ' t ∈ U) → γ.Homotopic γ')
    (x : B) :
    L.toSheaf.presheaf.stalk x ≅ ModuleCat.of ℚ (L.fiber x) :=
  (LinearEquiv.ofBijective (L.stalkToFiber x).hom (L.stalkToFiber_bijective hsl x)).toModuleIso

/-- The isomorphism `toSheaf_stalk` sends the germ of a flat section to its value. Source:
Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (citation not checked
against the text). Paper silent (lem:gm treats local systems as locally constant sheaves); standard
source: Iversen, Cohomology of Sheaves, I.8 / Kashiwara-Schapira, Sheaves on Manifolds §2.7 (here:
Kashiwara–Schapira §2.7, citation not checked against the text). -/
theorem toSheaf_stalk_hom_germ (L : d1_LocalSystem B) [LocallyPathConnectedSpace B]
    (hsl : ∀ x : B, ∃ U ∈ nhds x, ∀ (y z : B) (γ γ' : Path y z),
      (∀ t, γ t ∈ U) → (∀ t, γ' t ∈ U) → γ.Homotopic γ')
    (U : Opens B) (x : B) (hx : x ∈ U) (s : L.flatSections U) :
    (L.toSheaf_stalk hsl x).hom.hom (L.toSheaf.presheaf.germ U x hx s) = s.1 ⟨x, hx⟩ :=
  stalkToFiber_germ L U x hx s

end d1_LocalSystem

end HodgeLean.Foundations.Program
