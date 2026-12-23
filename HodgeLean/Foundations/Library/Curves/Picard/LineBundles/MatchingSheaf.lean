module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingFrames
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

@[expose] public section

/-! # Gluing matching coordinates

The sheaf condition is checked coordinate by coordinate in the structure sheaf.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
namespace Matching
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme} {c : Cocycle X}

private theorem res_res {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W)
    (s : Γ(X, W)) :
    X.presheaf.map (homOfLE hUV).op (X.presheaf.map (homOfLE hVW).op s) =
      X.presheaf.map (homOfLE (hUV.trans hVW)).op s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

 theorem compatible_on {V : X.Opens} (s : Matching c V) (i j : c.I)
    (W : X.Opens) (hV : W ≤ V) (hi : W ≤ c.opens i) (hj : W ≤ c.opens j) :
    X.presheaf.map (homOfLE (le_inf hV hj)).op (s.value j) =
      (c.value i j W hi hj : Γ(X, W)) *
        X.presheaf.map (homOfLE (le_inf hV hi)).op (s.value i) := by
  have hs := congrArg (fun a => X.presheaf.map
    (homOfLE (le_inf (le_inf hV hi) hj)).op a) (s.compatible i j)
  have hu := congrArg Units.val (c.restrict i j (V ⊓ c.opens i ⊓ c.opens j) W
    hi hj (inf_le_left.trans inf_le_right) inf_le_right (le_inf (le_inf hV hi) hj))
  simp only [map_mul, res_res] at hs
  exact hs.trans (congrArg (fun a => a * _) hu)

private theorem cover_inf {ι : Type*} (U : ι → X.Opens) (V : X.Opens) :
    (⨆ k, U k) ⊓ V ≤ ⨆ k, U k ⊓ V := by
  rw [iSup_inf_eq]

/-- Compatible matching coordinates have a unique gluing. -/
theorem existsUnique_gluing {ι : Type*} (U : ι → X.Opens)
    (sf : ∀ k, Matching c (U k))
    (hsf : ∀ k l, restrict inf_le_left (sf k) = restrict inf_le_right (sf l)) :
    ∃! s : Matching c (⨆ k, U k), ∀ k, restrict (le_iSup U k) s = sf k := by
  have hcoord (j : c.I) : ∃! a : Γ(X, (⨆ k, U k) ⊓ c.opens j),
      ∀ k, X.presheaf.map (homOfLE (inf_le_inf_right _ (le_iSup U k))).op a =
        (sf k).value j := by
    apply X.sheaf.existsUnique_gluing' (fun k => U k ⊓ c.opens j) _
      (fun k => homOfLE (inf_le_inf_right _ (le_iSup U k))) (cover_inf U _) _
    intro k l
    have hh := congrArg (fun s => X.presheaf.map
      (homOfLE (show (U k ⊓ c.opens j) ⊓ (U l ⊓ c.opens j) ≤
        (U k ⊓ U l) ⊓ c.opens j from
          le_inf (le_inf (inf_le_left.trans inf_le_left)
            (inf_le_right.trans inf_le_left)) (inf_le_left.trans inf_le_right))).op
        (s.value j)) (hsf k l)
    simp only [restrict_value, res_res] at hh
    exact hh
  choose a ha huniq using hcoord
  have ha_on (j : c.I) (k : ι) (W : X.Opens) (hW : W ≤ U k) (hj : W ≤ c.opens j) :
      X.presheaf.map (homOfLE (le_inf (hW.trans (le_iSup U k)) hj)).op (a j) =
        X.presheaf.map (homOfLE (le_inf hW hj)).op ((sf k).value j) := by
    have hh := congrArg (fun z => X.presheaf.map (homOfLE (le_inf hW hj)).op z) (ha j k)
    simpa only [res_res] using hh
  let s : Matching c (⨆ k, U k) := {
    value := a
    compatible := by
      intro i j
      apply X.sheaf.eq_of_locally_eq' (fun k => U k ⊓ c.opens i ⊓ c.opens j) _
        (fun k => homOfLE (inf_le_inf_right _ (inf_le_inf_right _ (le_iSup U k))))
        (by rw [iSup_inf_eq, iSup_inf_eq])
      intro k
      change X.presheaf.map _ (X.presheaf.map _ (a j)) =
        X.presheaf.map _ (_ * X.presheaf.map _ (a i))
      simp only [map_mul, res_res]
      have hu := congrArg Units.val (c.restrict i j
        ((⨆ k, U k) ⊓ c.opens i ⊓ c.opens j) (U k ⊓ c.opens i ⊓ c.opens j)
        (inf_le_left.trans inf_le_right) inf_le_right
        (inf_le_left.trans inf_le_right) inf_le_right
        (inf_le_inf_right _ (inf_le_inf_right _ (le_iSup U k))))
      simp only [Units.coe_map, MonoidHom.coe_ofClass] at hu
      rw [hu]
      rw [ha_on j k _ (inf_le_left.trans inf_le_left) inf_le_right,
        ha_on i k _ (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)]
      exact (sf k).compatible i j }
  refine ⟨s, ?_, ?_⟩
  · intro k
    ext j
    exact ha j k
  · intro t ht
    ext j
    exact huniq j (t.value j) (fun k => congrArg (fun z => z.value j) (ht k))

/-- The presheaf of matching coordinates satisfies the sheaf condition. -/
theorem isSheaf (c : Cocycle X) :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (presheaf c).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
  intro ι U sf hs
  change ∀ k, Matching c (U k) at sf
  change ∀ k l, restrict inf_le_left (sf k) = restrict inf_le_right (sf l) at hs
  change ∃! s : Matching c (⨆ k, U k), ∀ k, restrict (le_iSup U k) s = sf k
  exact existsUnique_gluing (c := c) U sf hs

/-- The actual module sheaf of matching coordinates. -/
def sheaf (c : Cocycle X) : X.Modules := ⟨presheaf c, isSheaf c⟩

/-- A frame on each chart of the supplied cocycle. -/
def frame (c : Cocycle X) (i : c.I) :
    (sheaf c).restrict (c.opens i).ι ≅ unit (c.opens i).toScheme := by
  refine ?_ ≪≫ Scheme.Modules.restrictUnitIso (c.opens i).ι
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun V => ?_) ?_
  · refine ModuleCat.isoMk
      ((coordinateEquiv i ((c.opens i).ι_image_le V.unop)).toAddEquiv.toAddCommGrpIso) ?_
    intro r
    ext s
    exact ((coordinateEquiv i ((c.opens i).ι_image_le V.unop)).map_smul
      (((c.opens i).ι.appIso V.unop).inv r) s).symm
  · intro V W f
    ext s
    exact coordinate_restrict i ((c.opens i).ι_image_le V.unop)
      ((c.opens i).ι_image_le W.unop) ((c.opens i).ι.image_mono f.unop.le) s

/-- The matching sheaf is locally a free module of rank one. -/
def line (c : Cocycle X) : Line X where
  module := sheaf c
  trivial x := by
    obtain ⟨i, hi⟩ := c.covers x
    exact ⟨c.opens i, hi, ⟨frame c i⟩⟩

end Matching
end HodgeLean.Foundations.Curves.Picard.LineBundles
