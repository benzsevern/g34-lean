module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.LemGm.SheafIsoDefs
public import HodgeLean.Foundations.Library.HigherDirectImage.FiniteFibres
public import HodgeLean.Foundations.Library.HigherDirectImage.Composite
public import HodgeLean.Foundations.Library.HigherDirectImage.IsotypicHom
public import HodgeLean.Foundations.Library.HigherDirectImage.RestrictBijective
import all HodgeLean.Foundations.Program.G34Native.ConnectedPuncturedActual

/-! Proof of unit C8 (`SheafIso.lean`). Proof, one step each. -/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.HigherDirectImage
open HodgeLean.Foundations.Program.G34Native.ConnectedPuncturedActual

namespace HodgeLean.Foundations.Program.G34Native.LemGm

open MarkedCompactTotal (printedCommonWindowFamily)

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

theorem gm_underlying_iso_aux (R : Type) [Ring R] (M : AddCommGrpCat.{0})
    (𝓜 : SheafModuleStructure R ((Stacks.Topology.pushforwardSheafFunctor actualSphereProdHom).obj
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
        M)))
    (q : ℕ) :
    Nonempty ((isotypicHomSheaf R R (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} R) actualBaseProjHom).rightDerived q).obj
          𝓜.sheaf) ≅
      ((Stacks.Topology.pushforwardSheafFunctor actualProjectionHom).rightDerived q).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
          M)) := by
  exact ⟨isotypicHomHigherDirectImageIso actualBaseProjHom R R 𝓜.sheaf q ≪≫
    ((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived q).mapIso
      𝓜.underlyingIso ≪≫
    (higherDirectImage_comp_iso_of_acyclic actualSphereProdHom actualBaseProjHom _
      (fun n hn ↦ isZero_higherDirectImage_of_finite_fibres actualSphereProdHom
        SphereProdActual.actual_sphereProd_isProperMap (T2Space.isSeparatedMap _)
        SphereProdActual.actual_sphereProd_finite_fibres _ n hn) q).symm⟩

/-- **`lem:gm` (i) in sheaf form, as data.** The isomorphism behind `gm_sheaf_iso`:
`isotypicHomHigherDirectImageIso` (unit C7), then `R^q π̄_*` of the unit of `j^* ⊣ j_*` (an
isomorphism on `Hom_{K[G]}(V, 𝓜)` by `isIso_unit_of_restrict_bijective`) and of `j_* eL`. -/
def gmSheafIso {K G : Type} [Field K] [Group G] [Finite G] [NeZero (Nat.card G : K)]
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra K G) V]
    [Module.Finite (MonoidAlgebra K G) V] (M : AddCommGrpCat.{0})
    (𝓜 : SheafModuleStructure (MonoidAlgebra K G)
      ((Stacks.Topology.pushforwardSheafFunctor actualSphereProdHom).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
          M)))
    (L' : TopCat.Sheaf AddCommGrpCat.{0}
      ((Opens.toTopCat (TopCat.of (boundary_punctured 17 × OnePoint ℂ))).obj actualBranchFree))
    (eL : (TopCat.Sheaf.pullback AddCommGrpCat.{0} actualBranchFree.inclusion').obj
        ((isotypicHomSheaf (MonoidAlgebra K G) V _).obj 𝓜.sheaf) ≅ L')
    (q : ℕ) :
    (isotypicHomSheaf (MonoidAlgebra K G) V (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra K G)) actualBaseProjHom).rightDerived
          q).obj 𝓜.sheaf) ≅
      ((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived q).obj
        ((Stacks.Topology.pushforwardSheafFunctor actualBranchFree.inclusion').obj L') :=
  haveI : Module.Projective (MonoidAlgebra K G) V :=
    Module.projective_of_isSemisimpleRing (MonoidAlgebra K G) V
  haveI := isIso_unit_of_restrict_bijective actualBranchFree _
    (isotypicHomSheaf_restrict_bijective (MonoidAlgebra K G) V actualBranchFree 𝓜.sheaf _
      𝓜.underlyingIso
      (restrict_bijective_of_isIso_unit actualBranchFree _ (actual_pushforward_iso_extension M)))
  isotypicHomHigherDirectImageIso actualBaseProjHom (MonoidAlgebra K G) V 𝓜.sheaf q ≪≫
    ((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived q).mapIso
      (asIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
        actualBranchFree.inclusion').unit.app
          ((isotypicHomSheaf (MonoidAlgebra K G) V _).obj 𝓜.sheaf)) ≪≫
        (Stacks.Topology.pushforwardSheafFunctor actualBranchFree.inclusion').mapIso eL)

theorem gm_sheaf_iso_aux {K G : Type} [Field K] [Group G] [Finite G] [NeZero (Nat.card G : K)]
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra K G) V]
    [Module.Finite (MonoidAlgebra K G) V] (M : AddCommGrpCat.{0})
    (𝓜 : SheafModuleStructure (MonoidAlgebra K G)
      ((Stacks.Topology.pushforwardSheafFunctor actualSphereProdHom).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
          M)))
    (L' : TopCat.Sheaf AddCommGrpCat.{0}
      ((Opens.toTopCat (TopCat.of (boundary_punctured 17 × OnePoint ℂ))).obj actualBranchFree))
    (eL : (TopCat.Sheaf.pullback AddCommGrpCat.{0} actualBranchFree.inclusion').obj
        ((isotypicHomSheaf (MonoidAlgebra K G) V _).obj 𝓜.sheaf) ≅ L')
    (q : ℕ) :
    Nonempty ((isotypicHomSheaf (MonoidAlgebra K G) V (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra K G)) actualBaseProjHom).rightDerived
          q).obj 𝓜.sheaf) ≅
      ((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived q).obj
        ((Stacks.Topology.pushforwardSheafFunctor actualBranchFree.inclusion').obj L')) :=
  ⟨gmSheafIso V M 𝓜 L' eL q⟩

end HodgeLean.Foundations.Program.G34Native.LemGm
