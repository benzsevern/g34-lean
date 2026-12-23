module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescentDefs

@[expose] public section

/-! # Algebra and restriction of analytic matching coordinates -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
namespace Matching
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {c : Cocycle X} {V W : Open X}

@[ext] theorem ext {s t : Matching c V} (h : ∀ i, s.value i = t.value i) : s = t := by
  cases s
  cases t
  congr
  funext i
  exact h i

instance : Zero (Matching c V) := ⟨⟨fun _ => 0, by
  intro i j
  simp only [map_zero, mul_zero]⟩⟩

instance : Add (Matching c V) where
  add s t := ⟨fun i => s.value i + t.value i, by
    intro i j
    simp only [map_add, s.compatible i j, t.compatible i j, mul_add]⟩

instance : Neg (Matching c V) where
  neg s := ⟨fun i => -s.value i, by
    intro i j
    simp only [map_neg, s.compatible i j, mul_neg]⟩

@[simp] theorem zero_value (i : c.I) : (0 : Matching c V).value i = 0 := rfl
@[simp] theorem add_value (s t : Matching c V) (i : c.I) :
    (s + t).value i = s.value i + t.value i := rfl
@[simp] theorem neg_value (s : Matching c V) (i : c.I) :
    (-s).value i = -s.value i := rfl

instance : AddCommGroup (Matching c V) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

namespace AnalyticMatching
end AnalyticMatching
open AnalyticMatching

theorem AnalyticMatching.map_map {U V W : Open X} (hUV : U ≤ V) (hVW : V ≤ W)
    (s : (Section X (W))) :
    (analyticRing X).obj.map (homOfLE hUV).op
      ((analyticRing X).obj.map (homOfLE hVW).op s) =
        (analyticRing X).obj.map (homOfLE (hUV.trans hVW)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

instance : SMul (Section X (V)) (Matching c V) where
  smul a s := ⟨fun i => (analyticRing X).obj.map (homOfLE inf_le_left).op a * s.value i, by
    intro i j
    simp only [map_mul, s.compatible i j]
    rw [map_map, map_map]
    letI := sectionCommRing X (V ⊓ c.opens i ⊓ c.opens j)
    ring⟩

@[simp] theorem smul_value (a : (Section X (V))) (s : Matching c V) (i : c.I) :
    (a • s).value i = (analyticRing X).obj.map (homOfLE inf_le_left).op a * s.value i := rfl

instance : Module (Section X (V)) (Matching c V) where
  one_smul s := by ext; simp only [smul_value, map_one, one_mul]
  mul_smul a b s := by ext; simp only [smul_value, map_mul, mul_assoc]
  smul_zero a := by ext; simp only [smul_value, zero_value, mul_zero]
  smul_add a s t := by ext; simp only [smul_value, add_value, mul_add]
  add_smul a b s := by ext; simp only [smul_value, add_value, map_add, add_mul]
  zero_smul s := by ext; simp only [smul_value, zero_value, map_zero, zero_mul]

/-- Restriction of the actual matching coordinates. -/
def restrict (h : W ≤ V) (s : Matching c V) : Matching c W where
  value i := (analyticRing X).obj.map (homOfLE (inf_le_inf_right _ h)).op (s.value i)
  compatible i j := by
    have hs := congrArg
      (fun a => (analyticRing X).obj.map
        (homOfLE (inf_le_inf_right (c.opens j) (inf_le_inf_right (c.opens i) h))).op a)
      (s.compatible i j)
    simp only [map_mul, map_map] at hs ⊢
    have hu := congrArg Units.val (c.restrict i j
      (V ⊓ c.opens i ⊓ c.opens j) (W ⊓ c.opens i ⊓ c.opens j)
      (inf_le_left.trans inf_le_right) inf_le_right
      (inf_le_left.trans inf_le_right) inf_le_right
      (inf_le_inf_right _ (inf_le_inf_right _ h)))
    simp only [Units.coe_map, MonoidHom.coe_ofClass] at hu
    exact hs.trans (congrArg (fun a => a * _) hu)

@[simp] theorem restrict_value (h : W ≤ V) (s : Matching c V) (i : c.I) :
    (restrict h s).value i =
      (analyticRing X).obj.map (homOfLE (inf_le_inf_right _ h)).op (s.value i) := rfl

@[simp] theorem restrict_refl (s : Matching c V) : restrict le_rfl s = s := by
  ext i
  simp [restrict_value]

 theorem restrict_trans {U : Open X} (hUV : U ≤ V) (hVW : V ≤ W)
    (s : Matching c W) : restrict hUV (restrict hVW s) = restrict (hUV.trans hVW) s := by
  ext i
  exact map_map _ _ _

 theorem restrict_add (h : W ≤ V) (s t : Matching c V) :
    restrict h (s + t) = restrict h s + restrict h t := by
  ext i
  exact map_add _ _ _

 theorem restrict_smul (h : W ≤ V) (a : (Section X (V))) (s : Matching c V) :
    restrict h (a • s) = ((analyticRing X).obj.map (homOfLE h).op a) • restrict h s := by
  ext i
  simp only [restrict_value, smul_value, map_mul]
  rw [map_map, map_map]

local instance (V : (Open X)ᵒᵖ) : Module ((analyticRing X).obj.obj V) (Matching c V.unop) :=
  inferInstanceAs (Module (Section X (V.unop)) (Matching c V.unop))

/-- Matching coordinates, as a presheaf of modules over the structure presheaf. -/
def presheaf (c : Cocycle X) : PresheafOfModules (analyticRing X).obj where
  obj V := ModuleCat.of (Section X (V.unop)) (Matching c V.unop)
  map {V W} f := ModuleCat.semilinearMapAddEquiv ((analyticRing X).obj.map f).hom
    (ModuleCat.of (Section X (V.unop)) (Matching c V.unop))
    (ModuleCat.of (Section X (W.unop)) (Matching c W.unop)) {
    toFun := restrict f.unop.le
    map_add' := restrict_add f.unop.le
    map_smul' := fun a s => restrict_smul f.unop.le a s }
  map_id V := by
    ext s
    exact restrict_refl s
  map_comp f g := by
    ext s
    exact (restrict_trans g.unop.le f.unop.le s).symm

#print axioms presheaf
#print axioms restrict_trans
#print axioms restrict_smul
end Matching
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
