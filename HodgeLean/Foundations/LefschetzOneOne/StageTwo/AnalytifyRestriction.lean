module

public import HodgeLean.Foundations.LefschetzOneOne.ModuleTransport
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over

@[expose] public section

/-! # Inverse-image opens and restriction of module pullback -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback
universe u
variable {T S : TopCat.{u}}

/-- Inverse image commutes with the product used to push a restricted sheaf forward. -/
def overStarPostIso (f : T ⟶ S) (U : TopologicalSpace.Opens S) :
    Over.star U ⋙ Over.post (TopologicalSpace.Opens.map f) ≅
      TopologicalSpace.Opens.map f ⋙ Over.star ((TopologicalSpace.Opens.map f).obj U) :=
  NatIso.ofComponents (fun V ↦
    Over.isoMk (asIso (prodComparison (TopologicalSpace.Opens.map f) U V))
      (Subsingleton.elim _ _))
    (by intro V W g; apply Subsingleton.elim)

/-- Inverse image of opens is continuous for the canonical topological sites. -/
instance opensMapSiteContinuous (f : T ⟶ S) :
    (TopologicalSpace.Opens.map f).IsContinuous (Opens.grothendieckTopology S)
      (Opens.grothendieckTopology T) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map f)
    (coverPreserving_opens_map f)

/-- Inverse image also acts continuously between the slice sites of an open. -/
instance opensOverPostSiteContinuous (f : T ⟶ S) (U : TopologicalSpace.Opens S) :
    (Over.post (X := U) (TopologicalSpace.Opens.map f)).IsContinuous
      ((Opens.grothendieckTopology S).over U)
      ((Opens.grothendieckTopology T).over ((TopologicalSpace.Opens.map f).obj U)) := by
  haveI : RepresentablyFlat (Over.post (X := U) (TopologicalSpace.Opens.map f)) :=
    CategoryTheory.flat_of_preservesFiniteLimits _
  exact Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfFlat _ _) ((coverPreserving_opens_map f).overPost U)

/-- Restrict the actual ringed-space morphism to the slice of an open. -/
def overRingMap (f : T ⟶ S)
    {A : TopCat.Sheaf RingCat.{u} S} {B : TopCat.Sheaf RingCat.{u} T}
    (φ : A ⟶ ((TopologicalSpace.Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj B)
    (U : TopologicalSpace.Opens S) :
    A.over U ⟶ ((Over.post (X := U) (TopologicalSpace.Opens.map f)).sheafPushforwardContinuous RingCat
      ((Opens.grothendieckTopology S).over U)
      ((Opens.grothendieckTopology T).over ((TopologicalSpace.Opens.map f).obj U))).obj
        (B.over ((TopologicalSpace.Opens.map f).obj U)) where
  hom :=
    { app := fun V ↦ φ.hom.app (Opposite.op V.unop.left)
      naturality := by
        intro V W g
        exact φ.hom.naturality g.unop.left.op }

/-- The inverse-image functor on slices is final, since it carries the terminal open to the terminal open. -/
instance opensOverPostFinal (f : T ⟶ S) (U : TopologicalSpace.Opens S) :
    (Over.post (X := U) (TopologicalSpace.Opens.map f)).Final := by
  constructor
  intro Y
  let t : StructuredArrow Y (Over.post (X := U) (TopologicalSpace.Opens.map f)) :=
    .mk (Y := Over.mk (𝟙 U)) (Over.homMk Y.hom (Subsingleton.elim _ _))
  have ht : IsTerminal t :=
    { lift := fun P ↦ StructuredArrow.homMk
        (Over.homMk P.pt.right.hom (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
      uniq := by
        intros
        apply StructuredArrow.hom_ext
        apply Subsingleton.elim }
  exact isConnected_of_isTerminal _ ht

/-- Pullback on the open slice takes its structure module to the structure module. -/
def overPullbackUnitIso (f : T ⟶ S)
    {A : TopCat.Sheaf RingCat.{u} S} {B : TopCat.Sheaf RingCat.{u} T}
    (φ : A ⟶ ((TopologicalSpace.Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj B)
    (U : TopologicalSpace.Opens S) :
    (SheafOfModules.pullback (overRingMap f φ U)).obj (SheafOfModules.unit (A.over U)) ≅
      SheafOfModules.unit (B.over ((TopologicalSpace.Opens.map f).obj U)) :=
  asIso (SheafOfModules.pullbackObjUnitToUnit (overRingMap f φ U))

/-- The composite through the source slice is continuous. -/
instance opensStarPostSiteContinuous (f : T ⟶ S) (U : TopologicalSpace.Opens S) :
    (Over.star U ⋙ Over.post (TopologicalSpace.Opens.map f)).IsContinuous
      (Opens.grothendieckTopology S)
      ((Opens.grothendieckTopology T).over ((TopologicalSpace.Opens.map f).obj U)) :=
  Functor.isContinuous_comp _ _ _ ((Opens.grothendieckTopology S).over U) _

/-- The composite through the target slice is continuous. -/
instance opensMapStarSiteContinuous (f : T ⟶ S) (U : TopologicalSpace.Opens S) :
    (TopologicalSpace.Opens.map f ⋙ Over.star ((TopologicalSpace.Opens.map f).obj U)).IsContinuous
      (Opens.grothendieckTopology S)
      ((Opens.grothendieckTopology T).over ((TopologicalSpace.Opens.map f).obj U)) :=
  Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology T) _

#print axioms opensMapStarSiteContinuous
#print axioms opensStarPostSiteContinuous
#print axioms overPullbackUnitIso
#print axioms opensOverPostFinal
#print axioms overRingMap
#print axioms opensOverPostSiteContinuous
#print axioms opensMapSiteContinuous
#print axioms overStarPostIso
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback
