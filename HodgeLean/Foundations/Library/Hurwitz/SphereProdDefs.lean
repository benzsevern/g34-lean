module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hurwitz.CoverFamily
public import HodgeLean.Foundations.Program.BranchedFamilyChartsDefs

@[expose] public section

/-! The finite map `p = (projection, sphere) : Total → B × ℙ¹` of a topological family of
sphere covers. Definitions only. -/

noncomputable section

namespace HodgeLean.Foundations.Library.Hurwitz

open HodgeLean.Foundations.Program.G34Native

/-- The map `p = (a, sphere) : 𝒞 → B × ℙ¹` of a topological family of sphere covers, whose first
component is the projection to the base and whose second is the sphere map.
Source: weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 471–472 (the finite map
`p : 𝒞 → B × ℙ¹`; checked against source). PAPER: lem:gm proof l.471. -/
def TopologicalCoverFamily.sphereProd {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {cover : B → GaloisCurveCover G r} (T : TopologicalCoverFamily cover) :
    T.Total → B × OnePoint ℂ :=
  fun x ↦ (T.projection x, T.sphere x)

example {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {cover : B → GaloisCurveCover G r} (T : TopologicalCoverFamily cover) (x : T.Total) :
    T.sphereProd x = (T.projection x, T.sphere x) := rfl

end HodgeLean.Foundations.Library.Hurwitz
