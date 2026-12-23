module

public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedTensorLocalFrame

/-! # The frame of a tensor product of two framed modules

For a sheaf of commutative rings `R` on a space `T` and modules `M`, `N` over it with frames `eM`,
`eN` on an open `U`, the sheafified tensor product `RingedTensor.tensor R M N` has a frame on `U`
whose frame section is the pure tensor of the frame sections of `eM` and `eN`
(`exists_tensor_frame_pure`).

The frame is main's `RingedTensor.rightFactorFrameIso M N U eN : (M ⊗ N)|_U ≅ M|_U` followed by
`eM`. The key computation (`rightFactorFrameIso_hom_pure`) is that `rightFactorFrameIso` sends
`s ⊗ (frame section of eN)` to `s`: the pure tensor is the image of `s ⊗ g` for the generator `g`
of the open-section generator module, which goes to `s ⊗ 1` and then to `1 • s = s` under the
right unit.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace Opposite
open HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.LefschetzOneOne.RingedTensor

namespace HodgeLean.Foundations.Library.Families.RingedTensorFrame

universe u

variable {T : TopCat.{u}} {R : TopCat.Sheaf CommRingCat.{u} T}

/-- Main's local right-factor frame sends `s ⊗ (frame section of e)` to `s`. Source: Hartshorne,
*Algebraic Geometry* (1977), §II.5 (tensor product of locally free sheaves), citation not checked
against the text; definitions of `RingedTensor.rightFactorFrameIso` and `rightFactorIsoOfZigzag`;
`openSectionGeneratorMap_generator`, `RingedTensor.map_pure`, `RingedTensor.rightUnitIso_pure`. -/
theorem rightFactorFrameIso_hom_pure (M P : SheafOfModules.{u} (scalarSheaf R)) (U : Opens T)
    (e : P.over U ≅ SheafOfModules.unit ((scalarSheaf R).over U)) (s : M.val.obj (op U)) :
    (rightFactorFrameIso M P U e).hom.val.app (op (Over.mk (𝟙 U)))
      (pure R M P U s (localFrameSection e)) = s := by
  let F := SheafOfModules.overFunctor (scalarSheaf R) U
  let a := openSectionGeneratorMap P U (localFrameSection e)
  let eO : (SheafOfModules.unit (scalarSheaf R)).over U ≅
      SheafOfModules.unit ((scalarSheaf R).over U) := Iso.refl _
  let b := openSectionGeneratorMap (SheafOfModules.unit (scalarSheaf R)) U (localFrameSection eO)
  haveI : IsIso (a.over U) := frameGeneratorMap_over_isIso e
  haveI : IsIso (b.over U) := frameGeneratorMap_over_isIso eO
  haveI : IsIso ((map (𝟙 M) a).over U) := map_over_isIso (𝟙 M) a U
  haveI : IsIso ((map (𝟙 M) b).over U) := map_over_isIso (𝟙 M) b U
  let g : (openSectionGenerator (R := scalarSheaf R) U).val.obj (op U) :=
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (scalarSheaf R).obj)).unit.app
      ((PresheafOfModules.free (scalarSheaf R).obj).obj (yoneda.obj U))).app (op U)
        (ModuleCat.freeMk (𝟙 U))
  have hag : a.val.app (op U) g = localFrameSection e :=
    openSectionGeneratorMap_generator P U (localFrameSection e)
  have hbg : b.val.app (op U) g = localFrameSection eO :=
    openSectionGeneratorMap_generator (SheafOfModules.unit (scalarSheaf R)) U (localFrameSection eO)
  have hA : (map (𝟙 M) a).val.app (op U) (pure R M _ U s g) =
      pure R M P U s (localFrameSection e) :=
    (map_pure (𝟙 M) a U s g).trans (congrArg₂ (pure R M P U) rfl hag)
  have hB : (map (𝟙 M) b).val.app (op U) (pure R M _ U s g) =
      pure R M (SheafOfModules.unit _) U s (1 : R.obj.obj (op U)) :=
    (map_pure (𝟙 M) b U s g).trans (congrArg₂ (pure R M _ U) rfl hbg)
  have hinv : (inv (F.map (map (𝟙 M) a))).val.app (op (Over.mk (𝟙 U)))
      (pure R M P U s (localFrameSection e)) = pure R M _ U s g := by
    rw [← hA]
    exact congrArg (fun h ↦ h.val.app (op (Over.mk (𝟙 U))) (pure R M _ U s g))
      (IsIso.hom_inv_id (F.map (map (𝟙 M) a)))
  change (F.map (rightUnitIso M).hom).val.app (op (Over.mk (𝟙 U)))
      ((F.map (map (𝟙 M) b)).val.app (op (Over.mk (𝟙 U)))
        ((inv (F.map (map (𝟙 M) a))).val.app (op (Over.mk (𝟙 U)))
          (pure R M P U s (localFrameSection e)))) = s
  rw [hinv]
  change (rightUnitIso M).hom.val.app (op U) ((map (𝟙 M) b).val.app (op U) (pure R M _ U s g)) = s
  rw [hB, rightUnitIso_pure, one_smul]

/-- **R5(b)(i).** The sheafified tensor product of two modules with frames on `U` has a frame on `U`
whose frame section is the pure tensor of the two frame sections. Source: Stacks Project, Tag 01CR
and Tag 01CB (a tensor product of two invertible modules is invertible; sheafification commutes with
restriction to an open), citation not checked against the text; Hartshorne, *Algebraic Geometry*
(1977), §II.5, citation not checked against the text; main's `RingedTensor.rightFactorFrameIso`. -/
theorem exists_tensor_frame_pure {M N : SheafOfModules.{u} (scalarSheaf R)} {U : Opens T}
    (eM : M.over U ≅ SheafOfModules.unit ((scalarSheaf R).over U))
    (eN : N.over U ≅ SheafOfModules.unit ((scalarSheaf R).over U)) :
    ∃ e : (tensor R M N).over U ≅ SheafOfModules.unit ((scalarSheaf R).over U),
      localFrameSection e = pure R M N U (localFrameSection eM) (localFrameSection eN) := by
  refine ⟨rightFactorFrameIso M N U eN ≪≫ eM, ?_⟩
  have h := rightFactorFrameIso_hom_pure M N U eN (localFrameSection eM)
  change (rightFactorFrameIso M N U eN).inv.val.app (op (Over.mk (𝟙 U))) (localFrameSection eM) = _
  refine (congrArg (fun x ↦ (rightFactorFrameIso M N U eN).inv.val.app (op (Over.mk (𝟙 U))) x)
    h.symm).trans ?_
  exact congrArg (fun φ ↦ φ.val.app (op (Over.mk (𝟙 U)))
    (pure R M N U (localFrameSection eM) (localFrameSection eN)))
    (rightFactorFrameIso M N U eN).hom_inv_id

end HodgeLean.Foundations.Library.Families.RingedTensorFrame

end

#print axioms HodgeLean.Foundations.Library.Families.RingedTensorFrame.rightFactorFrameIso_hom_pure
#print axioms HodgeLean.Foundations.Library.Families.RingedTensorFrame.exists_tensor_frame_pure
