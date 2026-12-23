module
-- shake: keep-all

public import HodgeLean.Foundations.Library.HigherDirectImage.ConnectedPunctured
public import HodgeLean.Foundations.Library.HigherDirectImage.IsotypicHomDefs
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.Algebra.Module.LinearMap.End

/-! Proof of `RestrictBijective.lean` (unit C8 route steps 3–4). Proof, one step
each. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace HodgeLean.Foundations.Library.HigherDirectImage

namespace RestrictBijectiveProofs

/-- `Hom_R(R, –)` is the forgetful functor from `R`-modules to abelian groups, by evaluation at
`1`. -/
def isotypicHomSelfIso (R : Type u) [Ring R] :
    isotypicHom R R ≅ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} :=
  NatIso.ofComponents
    (fun M ↦ AddEquiv.toAddCommGrpIso
      ((ModuleCat.homAddEquiv).trans (LinearMap.ringLmapEquivSelf R ℕ M).toAddEquiv))
    (by intro M N g; ext f; rfl)

/-- A restriction-type map `G(U) → G(W)` with `W = U ⊓ V` is bijective as soon as some map
`op U ⟶ op W` is (the category of opens is thin). -/
theorem bijective_homOfLE_of_eq {Y : TopCat.{u}} (G : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (U V W : Opens Y) (f : Opposite.op U ⟶ Opposite.op W) (hW : W = U ⊓ V)
    (hf : Function.Bijective ((TopCat.Sheaf.presheaf G).map f)) :
    Function.Bijective ((TopCat.Sheaf.presheaf G).map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op) := by
  subst hW
  have h : f = (homOfLE (inf_le_left : U ⊓ V ≤ U)).op := Subsingleton.elim _ _
  rwa [h] at hf

end RestrictBijectiveProofs

theorem restrict_bijective_of_isIso_unit_aux {Y : TopCat.{u}} (V : Opens Y)
    (G : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (hG : IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
      V.inclusion').unit.app G))
    (U : Opens Y) :
    Function.Bijective ((TopCat.Sheaf.presheaf G).map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op) := by
  have hj : Topology.IsOpenEmbedding V.inclusion' := V.isOpenEmbedding
  haveI := hj.functor_isContinuous
  have key := Adjunction.unit_leftAdjointUniq_hom_app
    (hj.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
      (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V)) (Opens.grothendieckTopology Y))
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} V.inclusion') G
  haveI : IsIso ((Adjunction.leftAdjointUniq
      (hj.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
        (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V)) (Opens.grothendieckTopology Y))
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} V.inclusion')).hom.app G) :=
    Iso.isIso_hom ((Adjunction.leftAdjointUniq
      (hj.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
        (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V)) (Opens.grothendieckTopology Y))
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} V.inclusion')).app G)
  haveI hcomp : IsIso
      ((hj.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
        (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V))
        (Opens.grothendieckTopology Y)).unit.app G ≫
      ((Opens.map V.inclusion').sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V))).map
        ((Adjunction.leftAdjointUniq
          (hj.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
            (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V)) (Opens.grothendieckTopology Y))
          (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} V.inclusion')).hom.app G)) := by
    rw [key]; exact hG
  haveI h1 : IsIso
      ((hj.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
        (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V))
        (Opens.grothendieckTopology Y)).unit.app G) :=
    IsIso.of_isIso_comp_right _
      (((Opens.map V.inclusion').sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V))).map
        ((Adjunction.leftAdjointUniq
          (hj.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
            (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V)) (Opens.grothendieckTopology Y))
          (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} V.inclusion')).hom.app G))
  haveI h2 : IsIso ((sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).map
      ((hj.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
        (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V))
        (Opens.grothendieckTopology Y)).unit.app G)) := Functor.map_isIso _ _
  have hU : IsIso (((hj.isOpenMap.adjunction.op.whiskerLeft _).unit.app G.obj).app
      (Opposite.op U)) :=
    (inferInstance : IsIso (((sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).map
      ((hj.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
        (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V))
        (Opens.grothendieckTopology Y)).unit.app G)).app (Opposite.op U)))
  rw [Adjunction.whiskerLeft_unit_app_app] at hU
  exact RestrictBijectiveProofs.bijective_homOfLE_of_eq G U V _ _ (Opens.functor_map_eq_inf V U)
    ((ConcreteCategory.isIso_iff_bijective _).mp hU)

theorem isotypicHomSheaf_restrict_bijective_aux {Y : TopCat.{u}} (R : Type u) [Ring R]
    (V : Type u) [AddCommGroup V] [Module R V] (O : Opens Y)
    (𝓜 : TopCat.Sheaf (ModuleCat.{u} R) Y) (A : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (e : (isotypicHomSheaf R R Y).obj 𝓜 ≅ A)
    (hA : ∀ U : Opens Y,
      Function.Bijective ((TopCat.Sheaf.presheaf A).map (homOfLE (inf_le_left : U ⊓ O ≤ U)).op))
    (U : Opens Y) :
    Function.Bijective ((TopCat.Sheaf.presheaf ((isotypicHomSheaf R V Y).obj 𝓜)).map
      (homOfLE (inf_le_left : U ⊓ O ≤ U)).op) := by
  haveI hA' : IsIso ((TopCat.Sheaf.presheaf A).map (homOfLE (inf_le_left : U ⊓ O ≤ U)).op) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (hA U)
  haveI hR : IsIso ((isotypicHom R R).map
      ((TopCat.Sheaf.presheaf 𝓜).map (homOfLE (inf_le_left : U ⊓ O ≤ U)).op)) :=
    (NatIso.isIso_map_iff ((sheafToPresheaf _ _).mapIso e) _).mpr hA'
  haveI hF : IsIso ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
      ((TopCat.Sheaf.presheaf 𝓜).map (homOfLE (inf_le_left : U ⊓ O ≤ U)).op)) :=
    (NatIso.isIso_map_iff (RestrictBijectiveProofs.isotypicHomSelfIso R) _).mp hR
  haveI := isIso_of_reflects_iso
    ((TopCat.Sheaf.presheaf 𝓜).map (homOfLE (inf_le_left : U ⊓ O ≤ U)).op)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  exact ConcreteCategory.bijective_of_isIso ((isotypicHom R V).map
    ((TopCat.Sheaf.presheaf 𝓜).map (homOfLE (inf_le_left : U ⊓ O ≤ U)).op))

end HodgeLean.Foundations.Library.HigherDirectImage
