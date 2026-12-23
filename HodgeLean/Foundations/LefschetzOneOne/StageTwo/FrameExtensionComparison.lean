module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrameExtension

@[expose] public section

/-! # Maps from compatible coordinates to a prescribed frame extension -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Evaluate compatible coordinates using the retained local lifts of an extension. -/
def comparisonLocal {L : AnalyticLine X} (F : FrameExtension L)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (c : sectionGroup L U)
    (x : ComplexPoint X) : F.middle.obj.obj (Opposite.op (U ⊓ frameOpen L x)) :=
  F.inclusion.hom.app (Opposite.op (U ⊓ frameOpen L x)) (c.1.2 x) +
    c.1.1 • F.middle.obj.map (homOfLE inf_le_right).op (F.lift x)

/-- Evaluation in a supplied extension commutes with restriction on a frame chart. -/
theorem comparisonLocal_restrict {L : AnalyticLine X} (F : FrameExtension L)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (c : sectionGroup L U)
    (x : ComplexPoint X) (V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (h : V ≤ U ⊓ frameOpen L x) :
    F.middle.obj.map (homOfLE h).op (comparisonLocal F U c x) =
      F.inclusion.hom.app (Opposite.op V)
          ((kernelSheaf X).obj.map (homOfLE h).op (c.1.2 x)) +
        c.1.1 • F.middle.obj.map (homOfLE (h.trans inf_le_right)).op (F.lift x) := by
  dsimp only [comparisonLocal]
  rw [map_add, map_zsmul,
    ← NatTrans.naturality_apply F.inclusion.hom (homOfLE h).op]
  apply congrArg (fun b : F.middle.obj.obj (Opposite.op V) ↦
    F.inclusion.hom.app (Opposite.op V)
      ((kernelSheaf X).obj.map (homOfLE h).op (c.1.2 x)) + c.1.1 • b)
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  rfl

/-- Evaluations of compatible coordinates agree on intersections of frame charts. -/
theorem comparisonLocal_compatible {L : AnalyticLine X} (F : FrameExtension L)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (c : sectionGroup L U) :
    TopCat.Presheaf.IsCompatible F.middle.obj (fun x : ComplexPoint X ↦ U ⊓ frameOpen L x)
      (comparisonLocal F U c) := by
  intro x y
  let V := (U ⊓ frameOpen L x) ⊓ (U ⊓ frameOpen L y)
  have hU : V ≤ U := inf_le_left.trans inf_le_left
  have hx : V ≤ frameOpen L x := inf_le_left.trans inf_le_right
  have hy : V ≤ frameOpen L y := inf_le_right.trans inf_le_right
  change F.middle.obj.map (homOfLE (inf_le_left : V ≤ U ⊓ frameOpen L x)).op
      (comparisonLocal F U c x) =
    F.middle.obj.map (homOfLE (inf_le_right : V ≤ U ⊓ frameOpen L y)).op
      (comparisonLocal F U c y)
  rw [comparisonLocal_restrict, comparisonLocal_restrict]
  rw [c.2 x y V hU hx hy]
  exact F.overlap_coordinates x y V hx hy c.1.1
    ((kernelSheaf X).obj.map (homOfLE (le_inf hU hx)).op (c.1.2 x))

/-- Compatible coordinate evaluations glue uniquely in any supplied frame extension. -/
theorem comparison_glue {L : AnalyticLine X} (F : FrameExtension L)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (c : sectionGroup L U) :
    ∃! s : F.middle.obj.obj (Opposite.op U), ∀ x : ComplexPoint X,
      F.middle.obj.map (homOfLE (inf_le_left : U ⊓ frameOpen L x ≤ U)).op s =
        comparisonLocal F U c x := by
  exact F.middle.existsUnique_gluing' (fun x : ComplexPoint X ↦ U ⊓ frameOpen L x) U
    (fun _ ↦ homOfLE inf_le_left) (frameIntersections_cover L U)
    (comparisonLocal F U c) (comparisonLocal_compatible F U c)

/-- The global evaluation of compatible coordinates in a supplied extension. -/
def comparisonSection {L : AnalyticLine X} (F : FrameExtension L)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (c : sectionGroup L U) :
    F.middle.obj.obj (Opposite.op U) :=
  (comparison_glue F U c).choose

/-- The global comparison section has its specified evaluation on every frame chart. -/
theorem comparisonSection_on {L : AnalyticLine X} (F : FrameExtension L)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (c : sectionGroup L U)
    (x : ComplexPoint X) :
    F.middle.obj.map (homOfLE (inf_le_left : U ⊓ frameOpen L x ≤ U)).op
        (comparisonSection F U c) = comparisonLocal F U c x :=
  (comparison_glue F U c).choose_spec.1 x

/-- A section with the specified local evaluations is the global comparison section. -/
theorem comparisonSection_unique {L : AnalyticLine X} (F : FrameExtension L)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (c : sectionGroup L U)
    (s : F.middle.obj.obj (Opposite.op U))
    (hs : ∀ x : ComplexPoint X,
      F.middle.obj.map (homOfLE (inf_le_left : U ⊓ frameOpen L x ≤ U)).op s =
        comparisonLocal F U c x) : s = comparisonSection F U c :=
  (comparison_glue F U c).choose_spec.2 s hs

/-- Local comparison evaluation preserves addition of compatible coordinates. -/
theorem comparisonLocal_add {L : AnalyticLine X} (F : FrameExtension L)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (a b : sectionGroup L U) (x : ComplexPoint X) :
    comparisonLocal F U (a + b) x = comparisonLocal F U a x + comparisonLocal F U b x := by
  change F.inclusion.hom.app _ (a.1.2 x + b.1.2 x) +
      (a.1.1 + b.1.1) • F.middle.obj.map (homOfLE inf_le_right).op (F.lift x) =
    (F.inclusion.hom.app _ (a.1.2 x) +
      a.1.1 • F.middle.obj.map (homOfLE inf_le_right).op (F.lift x)) +
    (F.inclusion.hom.app _ (b.1.2 x) +
      b.1.1 • F.middle.obj.map (homOfLE inf_le_right).op (F.lift x))
  rw [map_add, add_zsmul]
  abel

/-- Global evaluation of compatible coordinates is an additive homomorphism. -/
def comparisonSectionHom {L : AnalyticLine X} (F : FrameExtension L)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) :
    sectionGroup L U →+ F.middle.obj.obj (Opposite.op U) where
  toFun := comparisonSection F U
  map_zero' := by
    symm
    apply comparisonSection_unique F U 0 0
    intro x
    rw [map_zero]
    change 0 = F.inclusion.hom.app _ 0 + (0 : ℤ) • _
    rw [map_zero, zero_zsmul, add_zero]
  map_add' a b := by
    symm
    apply comparisonSection_unique F U (a + b) (comparisonSection F U a + comparisonSection F U b)
    intro x
    rw [map_add, comparisonSection_on, comparisonSection_on, comparisonLocal_add]

/-- Local evaluation is natural when the compatible coordinates are restricted. -/
theorem comparisonLocal_naturality {L : AnalyticLine X} (F : FrameExtension L)
    {U V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))} (h : V ≤ U)
    (c : sectionGroup L U) (x : ComplexPoint X) :
    F.middle.obj.map (homOfLE (inf_le_inf h le_rfl)).op (comparisonLocal F U c x) =
      comparisonLocal F V (restrict L h c) x := by
  exact comparisonLocal_restrict F U c x (V ⊓ frameOpen L x) (inf_le_inf h le_rfl)

/-- Global comparison evaluations commute with restriction of compatible coordinates. -/
theorem comparisonSection_restrict {L : AnalyticLine X} (F : FrameExtension L)
    {U V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))} (h : V ≤ U)
    (c : sectionGroup L U) :
    F.middle.obj.map (homOfLE h).op (comparisonSection F U c) =
      comparisonSection F V (restrict L h c) := by
  apply comparisonSection_unique F V (restrict L h c)
  intro x
  have hh := congrArg (fun a ↦ F.middle.obj.map (homOfLE (inf_le_inf h le_rfl)).op a)
    (comparisonSection_on F U c x)
  have ht := hh.trans (comparisonLocal_naturality F h c x)
  have heq : (homOfLE (inf_le_left : U ⊓ frameOpen L x ≤ U)).op ≫
      (homOfLE (inf_le_inf h le_rfl)).op =
      (homOfLE h).op ≫ (homOfLE (inf_le_left : V ⊓ frameOpen L x ≤ V)).op :=
    Subsingleton.elim _ _
  simpa only [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, heq] using ht

/-- The global comparison evaluations form a morphism of presheaves. -/
def comparisonPresheaf {L : AnalyticLine X} (F : FrameExtension L) :
    presheaf L ⟶ F.middle.obj where
  app U := AddCommGrpCat.ofHom (comparisonSectionHom F U.unop)
  naturality {U V} f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro c
    rw [show f = (homOfLE f.unop.le).op from Subsingleton.elim _ _]
    exact (comparisonSection_restrict F f.unop.le c).symm

/-- The comparison presheaf morphism extends to the constructed middle sheaf. -/
def comparisonMap {L : AnalyticLine X} (F : FrameExtension L) : middleSheaf L ⟶ F.middle :=
  ((sheafificationAdjunction (site X) AddCommGrpCat).homEquiv (presheaf L) F.middle).symm
    (comparisonPresheaf F)

/-- The sheaf comparison restricts to the specified evaluation on the coordinate presheaf. -/
theorem comparisonMap_fac {L : AnalyticLine X} (F : FrameExtension L) :
    toSheafify (site X) (presheaf L) ≫ (comparisonMap F).hom = comparisonPresheaf F := by
  exact ((sheafificationAdjunction (site X) AddCommGrpCat).homEquiv
    (presheaf L) F.middle).apply_symm_apply (comparisonPresheaf F)

/-- Comparison evaluation on zero-integer coordinates is the original unit inclusion. -/
theorem comparisonSection_inclusion {L : AnalyticLine X} (F : FrameExtension L)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (a : (kernelSheaf X).obj.obj (Opposite.op U)) :
    comparisonSection F U (inclusionSection L U a) = F.inclusion.hom.app (Opposite.op U) a := by
  symm
  apply comparisonSection_unique F U (inclusionSection L U a)
  intro x
  rw [← NatTrans.naturality_apply F.inclusion.hom (homOfLE inf_le_left).op]
  change F.inclusion.hom.app _ ((kernelSheaf X).obj.map (homOfLE inf_le_left).op a) =
    F.inclusion.hom.app _ ((kernelSheaf X).obj.map (homOfLE inf_le_left).op a) + (0 : ℤ) • _
  rw [zero_zsmul, add_zero]

/-- The presheaf comparison preserves the unit-sheaf inclusion. -/
theorem comparisonPresheaf_inclusion {L : AnalyticLine X} (F : FrameExtension L) :
    inclusion L ≫ comparisonPresheaf F = F.inclusion.hom := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  exact comparisonSection_inclusion F U.unop a

/-- The actual sheaf comparison induces the identity on the fixed kernel sheaf. -/
theorem comparisonMap_inclusion {L : AnalyticLine X} (F : FrameExtension L) :
    sheafInclusion L ≫ comparisonMap F = F.inclusion := by
  apply (sheafToPresheaf (site X) AddCommGrpCat).map_injective
  change (sheafInclusion L).hom ≫ (comparisonMap F).hom = F.inclusion.hom
  rw [sheafInclusion_hom, Category.assoc, comparisonMap_fac, comparisonPresheaf_inclusion]

/-- The zero-composite equation of a supplied extension holds on actual sections. -/
theorem supplied_zero_apply {L : AnalyticLine X} (F : FrameExtension L)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (a : (kernelSheaf X).obj.obj (Opposite.op U)) :
    F.projection.hom.app (Opposite.op U) (F.inclusion.hom.app (Opposite.op U) a) = 0 := by
  exact congrArg (fun f : kernelSheaf X ⟶ (sheafifyFunctor X).obj (constantIntegers X) ↦
    f.hom.app (Opposite.op U) a) F.zero

/-- A retained generator lift restricts to the fixed constant integer generator. -/
theorem suppliedProjection_lift {L : AnalyticLine X} (F : FrameExtension L)
    (x : ComplexPoint X) (V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : V ≤ frameOpen L x) :
    F.projection.hom.app (Opposite.op V)
        (F.middle.obj.map (homOfLE hx).op (F.lift x)) =
      (toSheafify (site X) (constantIntegers X)).app (Opposite.op V) ⟨1⟩ := by
  rw [NatTrans.naturality_apply F.projection.hom (homOfLE hx).op, F.lift_generator x]
  exact (NatTrans.naturality_apply (toSheafify (site X) (constantIntegers X))
    (homOfLE hx).op (⟨1⟩ : ULift ℤ)).symm

/-- Local evaluation has the fixed integer coordinate under the supplied projection. -/
theorem comparisonLocal_projection {L : AnalyticLine X} (F : FrameExtension L)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (c : sectionGroup L U) (x : ComplexPoint X) :
    F.projection.hom.app (Opposite.op (U ⊓ frameOpen L x)) (comparisonLocal F U c x) =
      (toSheafify (site X) (constantIntegers X)).app (Opposite.op (U ⊓ frameOpen L x)) ⟨c.1.1⟩ := by
  rw [comparisonLocal, map_add, map_zsmul, supplied_zero_apply, zero_add,
    suppliedProjection_lift]
  let f := ((toSheafify (site X) (constantIntegers X)).app
    (Opposite.op (U ⊓ frameOpen L x))).hom
  change c.1.1 • f (⟨1⟩ : ULift ℤ) = f ⟨c.1.1⟩
  calc
    c.1.1 • f (⟨1⟩ : ULift ℤ) = f (c.1.1 • (⟨1⟩ : ULift ℤ)) :=
      (map_zsmul f c.1.1 (⟨1⟩ : ULift ℤ)).symm
    _ = f ⟨c.1.1⟩ := by
      apply congrArg f
      change ULift.up (c.1.1 • (1 : ℤ)) = ULift.up c.1.1
      rw [zsmul_eq_mul, mul_one, Int.cast_id]

/-- Global comparison evaluation has the fixed integer image. -/
theorem comparisonSection_projection {L : AnalyticLine X} (F : FrameExtension L)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (c : sectionGroup L U) :
    F.projection.hom.app (Opposite.op U) (comparisonSection F U c) =
      (toSheafify (site X) (constantIntegers X)).app (Opposite.op U) ⟨c.1.1⟩ := by
  apply TopCat.Sheaf.eq_of_locally_eq' ((sheafifyFunctor X).obj (constantIntegers X))
    (fun x : ComplexPoint X ↦ U ⊓ frameOpen L x) U (fun _ ↦ homOfLE inf_le_left)
    (frameIntersections_cover L U)
  intro x
  calc
    _ = F.projection.hom.app (Opposite.op (U ⊓ frameOpen L x))
        (F.middle.obj.map (homOfLE inf_le_left).op (comparisonSection F U c)) :=
      (NatTrans.naturality_apply F.projection.hom (homOfLE inf_le_left).op
        (comparisonSection F U c)).symm
    _ = (toSheafify (site X) (constantIntegers X)).app
        (Opposite.op (U ⊓ frameOpen L x)) ⟨c.1.1⟩ := by
      rw [comparisonSection_on]
      exact comparisonLocal_projection F U c x
    _ = _ := NatTrans.naturality_apply (toSheafify (site X) (constantIntegers X))
      (homOfLE inf_le_left).op (⟨c.1.1⟩ : ULift ℤ)

/-- The presheaf comparison preserves the specified integer-coordinate projection. -/
theorem comparisonPresheaf_projection {L : AnalyticLine X} (F : FrameExtension L) :
    comparisonPresheaf F ≫ F.projection.hom =
      projection L ≫ toSheafify (site X) (constantIntegers X) := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro c
  exact comparisonSection_projection F U.unop c

/-- The actual sheaf comparison induces the identity on the fixed integer quotient. -/
theorem comparisonMap_projection {L : AnalyticLine X} (F : FrameExtension L) :
    comparisonMap F ≫ F.projection = sheafProjection L := by
  apply ((sheafificationAdjunction (site X) AddCommGrpCat).homEquiv
    (presheaf L) ((sheafifyFunctor X).obj (constantIntegers X))).injective
  change toSheafify (site X) (presheaf L) ≫ ((comparisonMap F).hom ≫ F.projection.hom) =
    toSheafify (site X) (presheaf L) ≫ (sheafProjection L).hom
  rw [← Category.assoc, comparisonMap_fac, comparisonPresheaf_projection, sheafProjection_hom_fac]

/-- The constructed frame extension has the class of any extension for the same line. -/
theorem extension_picardClass_eq {L : AnalyticLine X} (F : FrameExtension L) :
    (extension L).picardClass = F.picardClass := by
  exact (extension L).picardClass_eq_of_map F (comparisonMap F)
    (comparisonMap_inclusion F) (comparisonMap_projection F)

/-- Any two prescribed frame extensions of the same analytic line have equal classes. -/
theorem picardClass_eq_same_line {L : AnalyticLine X} (F G : FrameExtension L) :
    F.picardClass = G.picardClass := by
  exact (extension_picardClass_eq F).symm.trans (extension_picardClass_eq G)

#print axioms picardClass_eq_same_line
#print axioms extension_picardClass_eq
#print axioms comparisonMap_projection
#print axioms comparisonPresheaf_projection
#print axioms comparisonSection_projection
#print axioms comparisonLocal_projection
#print axioms suppliedProjection_lift
#print axioms supplied_zero_apply
#print axioms comparisonMap_inclusion
#print axioms comparisonPresheaf_inclusion
#print axioms comparisonSection_inclusion
#print axioms comparisonMap_fac
#print axioms comparisonPresheaf
#print axioms comparisonSection_restrict
#print axioms comparisonLocal_naturality
#print axioms comparisonSectionHom
#print axioms comparisonLocal_add
#print axioms comparisonSection_unique
#print axioms comparisonSection_on
#print axioms comparison_glue
#print axioms comparisonLocal_compatible
#print axioms comparisonLocal_restrict
#print axioms comparisonLocal
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
