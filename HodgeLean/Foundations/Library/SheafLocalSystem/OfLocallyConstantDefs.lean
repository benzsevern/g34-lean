module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ToSheaf
public import Mathlib.Topology.Sheaves.EtaleSpace
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# The local system of a locally constant sheaf: definitions

Unit C2 of the Leray chain C. A sheaf `F` of `ℚ`-modules is *locally constant*
(`IsLocallyConstantSheaf`) when every point has an open neighbourhood `U` on which every germ
map `F(U) → F_y` is bijective, and every stalk is finite over `ℚ`.

For such `F` the projection of the étalé space of `F` to the base is a covering map (Mathlib
`TopCat.Presheaf.EtaleSpace.isCoveringMap_base`), and the monodromy of that covering
(`IsCoveringMap.monodromy`, which depends only on the homotopy class of the path) moves germs
along paths: `transportFun F hF γ v` is the end germ of the lift of `γ` starting at `v`.
The linear structure of the transport and the local system `d1_LocalSystem.ofLocallyConstant`
are assembled in `HodgeLean.Foundations.Library.SheafLocalSystem.OfLocallyConstant`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type} [TopologicalSpace B]

/-- A sheaf of `ℚ`-modules on `B` is locally constant with finite stalks: every point has an open
neighbourhood `U` such that for every `y ∈ U` the germ map `F(U) → F_y` is bijective (so `F|_U` is
the constant sheaf with value `F(U)`), and every stalk is a finite `ℚ`-module. Source:
Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (locally constant sheaves;
citation not checked against the text); Mathlib `TopCat.Presheaf.EtaleSpace.isCoveringMap_base` (the
same neighbourhood condition). Paper silent (lem:gm treats local systems as locally constant
sheaves); standard source: Iversen, Cohomology of Sheaves, I.8 / Kashiwara-Schapira, Sheaves on
Manifolds §2.7 (here: Kashiwara–Schapira §2.7, the definition of a locally constant sheaf, citation
not checked against the text). -/
structure IsLocallyConstantSheaf (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B)) : Prop where
  /-- Every point has a neighbourhood on which all germ maps are bijective. -/
  germ_bijective : ∀ x : B, ∃ U : Opens B, x ∈ U ∧
    ∀ (y : B) (hy : y ∈ U), Function.Bijective (F.presheaf.germ U y hy)
  /-- Every stalk is a finite `ℚ`-module. -/
  finite : ∀ x : B, Module.Finite ℚ (F.presheaf.stalk x)

/-- The projection of the étalé space of a locally constant sheaf is a covering map.
Source: Mathlib `TopCat.Presheaf.EtaleSpace.isCoveringMap_base`. -/
theorem IsLocallyConstantSheaf.isCoveringMap {F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B)}
    (hF : IsLocallyConstantSheaf F) :
    IsCoveringMap (TopCat.Presheaf.EtaleSpace.base (F := F.presheaf)) :=
  TopCat.Presheaf.EtaleSpace.isCoveringMap_base hF.germ_bijective

/-- A point of the étalé space over `y`, read as an element of the stalk at `y`.
Source: Mathlib `TopCat.Presheaf.EtaleSpace` (a point is a base point with a germ there). -/
def fiberGerm (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B)) {y : B}
    (e : TopCat.Presheaf.EtaleSpace.base (F := F.presheaf) ⁻¹' {y}) :
    ToType (F.presheaf.stalk y) :=
  cast (congrArg (fun b : B ↦ ToType (F.presheaf.stalk b)) (e.2 : e.1.base = y)) e.1.germ

example (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B)) (y : B)
    (v : ToType (F.presheaf.stalk y)) :
    fiberGerm F (y := y) ⟨⟨y, v⟩, rfl⟩ = v := rfl

/-- Transport of germs of a locally constant sheaf along a homotopy class of paths: the end germ of
the lift, to the étalé space, of a path starting at the germ `v`. Source: Mathlib
`IsCoveringMap.monodromy`; Hatcher, *Algebraic Topology* (2002), §1.3, Prop. 1.30 (homotopy lifting
for covering spaces; citation not checked against the text); Kashiwara–Schapira, *Sheaves on
Manifolds* (1990), §2.7 (citation not checked against the text). -/
def transportFun (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) {x y : B} (γ : Path.Homotopic.Quotient x y)
    (v : ToType (F.presheaf.stalk x)) : ToType (F.presheaf.stalk y) :=
  fiberGerm F (hF.isCoveringMap.monodromy γ ⟨⟨x, v⟩, rfl⟩)

example (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B)) (hF : IsLocallyConstantSheaf F)
    (x : B) (v : ToType (F.presheaf.stalk x)) : ToType (F.presheaf.stalk x) :=
  transportFun F hF (Path.Homotopic.Quotient.refl x) v

end d1_LocalSystem

end HodgeLean.Foundations.Program
