module

public import HodgeLean.Foundations.LefschetzOneOne.GagaRankOneSurjections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

@[expose] public section

/-! # Actual framed module arrows with specified right inverses -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace HodgeLean.Foundations.LefschetzOneOne
universe u

/-- A specified right inverse makes an actual arrow between globally framed rank-one sheaves monic. -/
theorem framed_module_mono_of_right_inverse {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (R : Sheaf J CommRingCat.{u})
    {M N : SheafOfModules.{u} ((sheafCompose J (forget₂ CommRingCat RingCat)).obj R)}
    (eM : M ≅ SheafOfModules.unit _) (eN : N ≅ SheafOfModules.unit _)
    (q : M ⟶ N) (s : N ⟶ M) (hs : s ≫ q = 𝟙 N) : Mono q := by
  have hi (V : Cᵒᵖ) : Function.Injective (q.val.app V) := by
    let eMV := ((SheafOfModules.evaluation _ V).mapIso eM).toLinearEquiv
    let eNV := ((SheafOfModules.evaluation _ V).mapIso eN).toLinearEquiv
    apply rankOne_injective_of_surjective (R := R.obj.obj V) eMV eNV (q.val.app V).hom
    intro t
    exact ⟨s.val.app V t, congrArg (fun a : N ⟶ N ↦ a.val.app V t) hs⟩
  constructor
  intro K f g hfg
  ext V m
  apply hi V
  exact congrArg (fun a : K ⟶ N ↦ a.val.app V m) hfg

#print axioms framed_module_mono_of_right_inverse
end HodgeLean.Foundations.LefschetzOneOne
