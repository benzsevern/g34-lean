module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticMatchingFrames
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

@[expose] public section
/-! # Sheaf gluing for analytic matching coordinates -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
namespace Matching
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] {c : Cocycle X}

namespace AnalyticMatchingSheaf
end AnalyticMatchingSheaf
open AnalyticMatchingSheaf

theorem AnalyticMatchingSheaf.res_res {U V W : Open X} (hUV : U ≤ V) (hVW : V ≤ W)
    (s : (Section X (W))) :
    (analyticRing X).obj.map (homOfLE hUV).op ((analyticRing X).obj.map (homOfLE hVW).op s) =
      (analyticRing X).obj.map (homOfLE (hUV.trans hVW)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

 theorem compatible_on {V : Open X} (s : Matching c V) (i j : c.I)
    (W : Open X) (hV : W ≤ V) (hi : W ≤ c.opens i) (hj : W ≤ c.opens j) :
    (analyticRing X).obj.map (homOfLE (le_inf hV hj)).op (s.value j) =
      (c.value i j W hi hj : (Section X (W))) *
        (analyticRing X).obj.map (homOfLE (le_inf hV hi)).op (s.value i) := by
  have hs := congrArg (fun a => (analyticRing X).obj.map
    (homOfLE (le_inf (le_inf hV hi) hj)).op a) (s.compatible i j)
  have hu := congrArg Units.val (c.restrict i j (V ⊓ c.opens i ⊓ c.opens j) W
    hi hj (inf_le_left.trans inf_le_right) inf_le_right (le_inf (le_inf hV hi) hj))
  simp only [map_mul, res_res] at hs
  exact hs.trans (congrArg (fun a => a * _) hu)

namespace AnalyticMatchingSheaf
end AnalyticMatchingSheaf
open AnalyticMatchingSheaf

theorem AnalyticMatchingSheaf.cover_inf {ι : Type*} (U : ι → Open X) (V : Open X) :
    (⨆ k, U k) ⊓ V ≤ ⨆ k, U k ⊓ V := by
  rw [iSup_inf_eq]

/-- Compatible matching coordinates have a unique gluing. -/
theorem existsUnique_gluing {ι : Type*} (U : ι → Open X)
    (sf : ∀ k, Matching c (U k))
    (hsf : ∀ k l, restrict inf_le_left (sf k) = restrict inf_le_right (sf l)) :
    ∃! s : Matching c (⨆ k, U k), ∀ k, restrict (le_iSup U k) s = sf k := by
  have hcoord (j : c.I) : ∃! a : (Section X ((⨆ k, U k) ⊓ c.opens j)),
      ∀ k, (analyticRing X).obj.map (homOfLE (inf_le_inf_right _ (le_iSup U k))).op a =
        (sf k).value j := by
    apply TopCat.Sheaf.existsUnique_gluing' (analyticRing X) (fun k => U k ⊓ c.opens j) _
      (fun k => homOfLE (inf_le_inf_right _ (le_iSup U k))) (cover_inf U _) _
    intro k l
    have hh := congrArg (fun s => (analyticRing X).obj.map
      (homOfLE (show (U k ⊓ c.opens j) ⊓ (U l ⊓ c.opens j) ≤
        (U k ⊓ U l) ⊓ c.opens j from
          le_inf (le_inf (inf_le_left.trans inf_le_left)
            (inf_le_right.trans inf_le_left)) (inf_le_left.trans inf_le_right))).op
        (s.value j)) (hsf k l)
    simp only [restrict_value, res_res] at hh
    exact hh
  choose a ha huniq using hcoord
  have ha_on (j : c.I) (k : ι) (W : Open X) (hW : W ≤ U k) (hj : W ≤ c.opens j) :
      (analyticRing X).obj.map (homOfLE (le_inf (hW.trans (le_iSup U k)) hj)).op (a j) =
        (analyticRing X).obj.map (homOfLE (le_inf hW hj)).op ((sf k).value j) := by
    have hh := congrArg (fun z => (analyticRing X).obj.map (homOfLE (le_inf hW hj)).op z) (ha j k)
    simpa only [res_res] using hh
  let s : Matching c (⨆ k, U k) := {
    value := a
    compatible := by
      intro i j
      apply TopCat.Sheaf.eq_of_locally_eq' (analyticRing X) (fun k => U k ⊓ c.opens i ⊓ c.opens j) _
        (fun k => homOfLE (inf_le_inf_right _ (inf_le_inf_right _ (le_iSup U k))))
        (by rw [iSup_inf_eq, iSup_inf_eq])
      intro k
      change (analyticRing X).obj.map _ ((analyticRing X).obj.map _ (a j)) =
        (analyticRing X).obj.map _ (_ * (analyticRing X).obj.map _ (a i))
      simp only [map_mul, res_res]
      rw [res_res, res_res]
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
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
      (presheaf c).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
  intro ι U sf hs
  change ∀ k, Matching c (U k) at sf
  change ∀ k l, restrict inf_le_left (sf k) = restrict inf_le_right (sf l) at hs
  change ∃! s : Matching c (⨆ k, U k), ∀ k, restrict (le_iSup U k) s = sf k
  exact existsUnique_gluing (c := c) U sf hs

/-- The actual module sheaf of matching coordinates. -/
def sheaf (c : Cocycle X) : SheafOfModules (analyticRing X) := ⟨presheaf c, isSheaf c⟩

/-- Evaluation in one chart gives an actual frame of the matching module sheaf. -/
def frame (c : Cocycle X) (i : c.I) :
    (sheaf c).over (c.opens i) ≅ SheafOfModules.unit ((analyticRing X).over (c.opens i)) := by
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun V ↦ ?_) ?_
  · refine ModuleCat.isoMk
      ((coordinateEquiv i V.unop.hom.le).toAddEquiv.toAddCommGrpIso) ?_
    intro r
    ext s
    exact ((coordinateEquiv i V.unop.hom.le).map_smul r s).symm
  · intro V W f
    ext s
    exact coordinate_restrict i V.unop.hom.le W.unop.hom.le f.unop.left.le s

/-- A holomorphic unit cocycle gives a locally rank-one analytic module. -/
def line (c : Cocycle X) : AnalyticLine X where
  module := sheaf c
  trivial x := by
    obtain ⟨i, hi⟩ := c.covers x
    exact ⟨c.opens i, hi, ⟨frame c i⟩⟩

#print axioms existsUnique_gluing
#print axioms isSheaf
#print axioms frame
#print axioms line
end Matching
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
