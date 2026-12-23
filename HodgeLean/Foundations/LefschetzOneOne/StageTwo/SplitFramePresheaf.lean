module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.TransitionRestriction

@[expose] public section

/-! # Local coordinates for a frame extension presheaf

The integer coordinate is constant before sheafification.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Restriction of a transition unit in the additive kernel sheaf. -/
theorem atlasTransition_additive_restrict (L : AnalyticLine X) (x y : ComplexPoint X)
    {V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen L y) (k : V ≤ W) :
    (unitSheaf (HodgeLean.Foundations.Analytic.f4_analytification X).atlas.holSheafRing).obj.map
        (homOfLE k).op (Additive.ofMul (atlasTransition L x y W hx hy)) =
      Additive.ofMul (atlasTransition L x y V (k.trans hx) (k.trans hy)) := by
  exact congrArg Additive.ofMul (atlasTransition_restrict L x y hx hy k)

namespace SplitFrame

abbrev kernelSheaf (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] :=
  unitSheaf (HodgeLean.Foundations.Analytic.f4_analytification X).atlas.holSheafRing

/-- Integer and unit coordinates on the intersections with a frame cover. -/
abbrev Coordinates (L : AnalyticLine X)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) :=
  ℤ × ∀ x : ComplexPoint X,
    (kernelSheaf X).obj.obj (Opposite.op (U ⊓ frameOpen L x))

/-- The transition regarded as a section of the fixed additive unit sheaf. -/
def transitionSection (L : AnalyticLine X) (x y : ComplexPoint X)
    (V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : V ≤ frameOpen L x) (hy : V ≤ frameOpen L y) :
    (kernelSheaf X).obj.obj (Opposite.op V) :=
  @Additive.ofMul (((analyticRing X).obj.obj (Opposite.op V))ˣ)
    (atlasTransition L x y V hx hy)

/-- Compatible local extension coordinates, with the prescribed lift-difference convention. -/
def sectionGroup (L : AnalyticLine X)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) :
    AddSubgroup (Coordinates L U) where
  carrier := Set.ofPred fun (c : Coordinates L U) ↦
    ∀ (x y : ComplexPoint X)
      (V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
      (hV : V ≤ U) (hx : V ≤ frameOpen L x) (hy : V ≤ frameOpen L y),
      (kernelSheaf X).obj.map (homOfLE (le_inf hV hy)).op (c.2 y) =
        (kernelSheaf X).obj.map (homOfLE (le_inf hV hx)).op (c.2 x) +
          c.1 • transitionSection L x y V hx hy
  zero_mem' := by
    intro x y V hV hx hy
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero, zero_zsmul, add_zero]
  add_mem' := by
    intro a b ha hb x y V hV hx hy
    change (kernelSheaf X).obj.map _ (a.2 y + b.2 y) =
      (kernelSheaf X).obj.map _ (a.2 x + b.2 x) +
        (a.1 + b.1) • transitionSection L x y V hx hy
    rw [map_add, ha x y V hV hx hy, hb x y V hV hx hy, map_add, add_zsmul]
    abel
  neg_mem' := by
    intro a ha x y V hV hx hy
    change (kernelSheaf X).obj.map _ (-a.2 y) =
      (kernelSheaf X).obj.map _ (-a.2 x) +
        (-a.1) • transitionSection L x y V hx hy
    rw [map_neg, ha x y V hV hx hy, map_neg, neg_zsmul, neg_add]

/-- Successive restrictions in the kernel sheaf equal restriction along the composite. -/
theorem kernel_map_comp
    {U V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (h : V ≤ U) (k : W ≤ V)
    (a : (kernelSheaf X).obj.obj (Opposite.op U)) :
    (kernelSheaf X).obj.map (homOfLE k).op
      ((kernelSheaf X).obj.map (homOfLE h).op a) =
      (kernelSheaf X).obj.map (homOfLE (k.trans h)).op a := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

#print axioms kernel_map_comp

/-- Restrict compatible extension coordinates to a smaller open. -/
def restrict (L : AnalyticLine X)
    {U V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))} (h : V ≤ U) :
    sectionGroup L U →+ sectionGroup L V where
  toFun c := ⟨(c.1.1, fun x ↦ (kernelSheaf X).obj.map
      (homOfLE (inf_le_inf h le_rfl)).op (c.1.2 x)), by
    intro x y W hW hx hy
    change (kernelSheaf X).obj.map _ ((kernelSheaf X).obj.map _ (c.1.2 y)) =
      (kernelSheaf X).obj.map _ ((kernelSheaf X).obj.map _ (c.1.2 x)) +
        c.1.1 • transitionSection L x y W hx hy
    rw [kernel_map_comp, kernel_map_comp]
    exact c.2 x y W (hW.trans h) hx hy⟩
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext x
      exact map_zero _
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext x
      exact map_add _ _ _

#print axioms restrict

/-- Restricting extension coordinates to the same open is the identity. -/
theorem restrict_refl (L : AnalyticLine X)
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))} (c : sectionGroup L U) :
    restrict L le_rfl c = c := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · funext x
    change (kernelSheaf X).obj.map (𝟙 _) (c.1.2 x) = c.1.2 x
    rw [CategoryTheory.Functor.map_id]
    rfl

#print axioms restrict_refl

/-- Restriction of extension coordinates respects composition of open inclusions. -/
theorem restrict_trans (L : AnalyticLine X)
    {U V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (h : V ≤ U) (k : W ≤ V) (c : sectionGroup L U) :
    restrict L k (restrict L h c) = restrict L (k.trans h) c := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · funext x
    exact kernel_map_comp (inf_le_inf h le_rfl) (inf_le_inf k le_rfl) (c.1.2 x)

#print axioms restrict_trans

/-- The presheaf of locally compatible integer and unit coordinates. -/
def presheaf (L : AnalyticLine X) :
    TopCat.Presheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) where
  obj U := AddCommGrpCat.of (sectionGroup L U.unop)
  map f := AddCommGrpCat.ofHom (restrict L f.unop.le)
  map_id U := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro c
    exact restrict_refl L c
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro c
    exact (restrict_trans L f.unop.le g.unop.le c).symm

#print axioms presheaf

end SplitFrame

#print axioms SplitFrame.sectionGroup
#print axioms atlasTransition_additive_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
