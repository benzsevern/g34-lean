module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.SphereProdActual
public import HodgeLean.Foundations.Library.HigherDirectImage.ConnectedPunctured

/-! Unit C4 (`ConnectedPunctured.lean`) at one family, the actual printed family
`printedCommonWindowFamily actualCover actualMonodromy`: for `p = (projection, sphere)` and `V` the
complement of the `20` printed branch positions in `B × ℙ¹`, the unit `p_* F ⟶ j_* j^* p_* F` is an
isomorphism for every constant abelian sheaf `F` on the total space. Its only hypothesis is C3's
`actual_sphereProd_hloc`, so this is the joint instance of C4's hypotheses at that family. -/

public section

noncomputable section

open CategoryTheory Set Topology TopologicalSpace HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.ConnectedPuncturedActual

open MarkedCompactTotal (printedCommonWindowFamily)
open PrintedWindowHurwitzFamily (positionPoly)
open HodgeLean.Foundations.Library.Hurwitz

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

/-- The map `p = (projection, sphere)` of the actual printed family, as a morphism of `TopCat`.
Source: weil-qsqrt3 v1.5, §8.1, paragraph before Lemma `lem:gm`, TeX l. 465 (the family
`𝒞 → B × ℙ¹`), and proof of Lemma `lem:gm`, TeX l. 472 (the finite map `p`; checked against
source). -/
def actualSphereProdHom : TopCat.of (F).Total ⟶ TopCat.of (boundary_punctured 17 × OnePoint ℂ) :=
  TopCat.ofHom ⟨(F).sphereProd, SphereProdActual.actual_sphereProd_isProperMap.continuous⟩

/-- The complement of the `20` printed branch positions, as an open of `B × ℙ¹`.
Source: weil-qsqrt3 v1.5, §8.1, paragraph before Lemma `lem:gm`, TeX l. 465 (`𝒰 ⊂ B × ℙ¹`, the
complement of the branch divisor; checked against source). -/
def actualBranchFree : Opens (TopCat.of (boundary_punctured 17 × OnePoint ℂ)) :=
  ⟨{q | ∀ j, q.2 ≠ ((positionPoly q.1.val j : ℂ) : OnePoint ℂ)},
    SphereProdChecks.chainc_c3_branchFree_isOpen (β := fun b : boundary_punctured 17 ↦ b.val)
      (p := positionPoly)
      (PrintedWindowHurwitzFamily.positionPoly_analyticOnNhd.continuous.comp
        continuous_subtype_val)⟩

/-- **C4 at the actual printed family:** `p_* F ≅ j_* j^* p_* F` (the unit) for the constant sheaf
with value `M` on the total space.
Source: weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 472 (`p_*K = j_*p°_*K`; checked
against source); `pushforward_iso_extension_of_connected_punctured`,
`SphereProdActual.actual_sphereProd_hloc`. PAPER: lem:gm proof l.472. -/
theorem actual_pushforward_iso_extension (M : AddCommGrpCat.{0}) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
      actualBranchFree.inclusion').unit.app
      ((Stacks.Topology.pushforwardSheafFunctor actualSphereProdHom).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
          M))) :=
  HodgeLean.Foundations.Library.HigherDirectImage.pushforward_iso_extension_of_connected_punctured
    actualSphereProdHom actualBranchFree (fun x ↦ SphereProdActual.actual_sphereProd_hloc x) M

-- The underlying map is `sphereProd`.
example (x : (F).Total) : actualSphereProdHom x = (F).sphereProd x := rfl

-- The open `V` is the set of points off every printed branch position.
example : (actualBranchFree : Set (boundary_punctured 17 × OnePoint ℂ)) =
    {q | ∀ j, q.2 ≠ ((positionPoly q.1.val j : ℂ) : OnePoint ℂ)} := rfl

#print axioms actual_pushforward_iso_extension

end HodgeLean.Foundations.Program.G34Native.ConnectedPuncturedActual
