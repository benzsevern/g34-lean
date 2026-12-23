module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackAffineMaps
public import HodgeLean.Foundations.ComplexPointGroup

/-! # Holomorphic pairing into a scheme product

The absolute product is handled on affine rectangles. The relative product is the
closed locus of equality of the two base maps.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open CategoryTheory.CartesianMonoidalCategory HodgeLean.Foundations.Analytic
open scoped MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

variable {N : Type} [TopologicalSpace N]

private theorem lift_into_affine_open (S : an_ReducedSpace N)
    {X : Over (Spec ↧ℂ)} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (U : X.left.Opens) [IsAffine (ComplexPoint.openScheme X U).left]
    [LocallyOfFiniteType (ComplexPoint.openScheme X U).hom]
    [QuasiCompact (ComplexPoint.openScheme X U).hom] [IsSeparated (ComplexPoint.openScheme X U).hom]
    (f : N → ComplexPoint X) (hf : an_IsHom S (f4_analytification X) f)
    (hU : ∀ x, f x ∈ Point.overOpen U) :
    an_IsHom S (f4_analytification (ComplexPoint.openScheme X U))
      (fun x ↦ (ComplexPoint.openHomeomorph X U).symm ⟨f x, hU x⟩) := by
  let i := ComplexPoint.openInclusion X U
  let e := ComplexPoint.openHomeomorph X U
  let f' : N → ComplexPoint (ComplexPoint.openScheme X U) := fun x ↦ e.symm ⟨f x, hU x⟩
  have heq (x : N) : Point.map i (f' x) = f x := congrArg Subtype.val (e.apply_symm_apply _)
  apply affine_isHom_of_evaluate S f' (e.continuous_symm.comp (hf.1.subtype_mk hU))
  intro a
  let A := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
  let a' : Γ(X.left, A) := (U.ι.appIso ⊤).inv a
  have hsub : (univ : Set N) ⊆ f ⁻¹' Point.overOpen A := by
    intro x _
    change f x ∈ Point.overOpen A
    rw [show A = U from Scheme.Opens.ι_image_top U]
    exact hU x
  have hh := anrem_isHolFun_restrict S hsub
    (hf.2 _ (Point.isOpen_overOpen A) _ (f4_isHolFun_evaluate X A a'))
  convert hh using 2 with x
  change Point.evaluate ⊤ a (f' x) = Point.evaluate A a' (f x)
  rw [← heq x]
  exact (ComplexPoint.evaluate_openEquiv X U a (f' x)).symm

private theorem product_proj_isAffine (A B : Over (Spec ↧ℂ))
    [IsAffine A.left] [IsAffine B.left] : IsAffine (A ⊗ B).left :=
  inferInstanceAs (IsAffine (pullback A.hom B.hom))

/-- A map into the analytification of an absolute product is holomorphic when its
two projections are holomorphic.
Source: SGA 1 (1971), Exposé XII, §1.1(b) (checked against source). -/
theorem absolute_product_isHom (S : an_ReducedSpace N)
    {X Y : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType (X ⊗ Y).hom] [QuasiCompact (X ⊗ Y).hom] [IsSeparated (X ⊗ Y).hom]
    (f : N → ComplexPoint (X ⊗ Y))
    (hx : an_IsHom S (f4_analytification X) (Point.map (fst X Y) ∘ f))
    (hy : an_IsHom S (f4_analytification Y) (Point.map (snd X Y) ∘ f)) :
    an_IsHom S (f4_analytification (X ⊗ Y)) f := by
  let fx := Point.map (fst X Y) ∘ f
  let fy := Point.map (snd X Y) ∘ f
  let e := HodgeLean.Foundations.complexPointProdHomeomorph X Y
  have hc : Continuous f := e.isEmbedding.isInducing.continuous_iff.2 (hx.1.prodMk hy.1)
  apply isHom_of_open_cover S (f4_analytification (X ⊗ Y)) f hc
  intro z
  obtain ⟨U, hU, hzU, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⊤) (x := (fx z).underlying) (by trivial)
  obtain ⟨V, hV, hzV, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⊤) (x := (fy z).underlying) (by trivial)
  let W : Set N := fx ⁻¹' Point.overOpen U ∩ fy ⁻¹' Point.overOpen V
  have hW : IsOpen W := ((Point.isOpen_overOpen U).preimage hx.1).inter
    ((Point.isOpen_overOpen V).preimage hy.1)
  refine ⟨W, hW, ⟨hzU, hzV⟩, ?_⟩
  let A := ComplexPoint.openScheme X U
  let B := ComplexPoint.openScheme Y V
  letI : IsAffine A.left := hU
  letI : IsAffine B.left := hV
  letI : IsAffine (A ⊗ B).left := product_proj_isAffine A B
  letI : LocallyOfFiniteType A.hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.hom))
  letI : LocallyOfFiniteType B.hom := inferInstanceAs (LocallyOfFiniteType (V.ι ≫ Y.hom))
  letI : IsSeparated A.hom := inferInstanceAs (IsSeparated (U.ι ≫ X.hom))
  letI : IsSeparated B.hom := inferInstanceAs (IsSeparated (V.ι ≫ Y.hom))
  letI : QuasiCompact A.hom := inferInstanceAs (QuasiCompact (U.ι ≫ X.hom))
  letI : QuasiCompact B.hom := inferInstanceAs (QuasiCompact (V.ι ≫ Y.hom))
  letI : LocallyOfFiniteType (A ⊗ B).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst A.hom B.hom ≫ A.hom))
  letI : IsSeparated (A ⊗ B).hom :=
    inferInstanceAs (IsSeparated (pullback.fst A.hom B.hom ≫ A.hom))
  letI : QuasiCompact (A ⊗ B).hom :=
    inferInstanceAs (QuasiCompact (pullback.fst A.hom B.hom ≫ A.hom))
  let R := anrem_openSpace S hW
  let a : A ⟶ X := ComplexPoint.openInclusion X U
  let b : B ⟶ Y := ComplexPoint.openInclusion Y V
  let ea := ComplexPoint.openHomeomorph X U
  let eb := ComplexPoint.openHomeomorph Y V
  let fa : W → ComplexPoint A := fun w ↦ ea.symm ⟨fx w, w.2.1⟩
  let fb : W → ComplexPoint B := fun w ↦ eb.symm ⟨fy w, w.2.2⟩
  have ha := lift_into_affine_open R (X := X) U (fun w : W ↦ fx w) (anrem_isHom_comp R S _ (g := fx)
    (anrem_isHom_openSpace_val S hW) hx) (fun w : W ↦ w.2.1)
  have hb := lift_into_affine_open R (X := Y) V (fun w : W ↦ fy w) (anrem_isHom_comp R S _ (g := fy)
    (anrem_isHom_openSpace_val S hW) hy) (fun w : W ↦ w.2.2)
  let e' := HodgeLean.Foundations.complexPointProdHomeomorph A B
  let F : W → ComplexPoint (A ⊗ B) := fun w ↦ e'.symm (fa w, fb w)
  have hh : ∀ w, e' (F w) = (fa w, fb w) := fun w ↦ e'.apply_symm_apply _
  have h₁ : Point.map (fst A B) ∘ F = fa := funext fun w ↦ congrArg Prod.fst (hh w)
  have h₂ : Point.map (snd A B) ∘ F = fb := funext fun w ↦ congrArg Prod.snd (hh w)
  have hFa : an_IsHom R (f4_analytification A) (Point.map (fst A B) ∘ F) := by
    rw [h₁]
    exact ha
  have hFb : an_IsHom R (f4_analytification B) (Point.map (snd A B) ∘ F) := by
    rw [h₂]
    exact hb
  have hF := affine_product_isHom R F (e'.continuous_symm.comp (ha.1.prodMk hb.1)) hFa hFb
  have hEq : Point.map (a ⊗ₘ b) ∘ F = fun w : W ↦ f w := by
    funext w
    apply CartesianMonoidalCategory.hom_ext
    · change Point.map (fst X Y) (Point.map (a ⊗ₘ b) (F w)) = fx w
      rw [← Point.map_comp_apply, tensorHom_fst, Point.map_comp_apply]
      have hfw := congrFun h₁ w
      change Point.map (fst A B) (F w) = fa w at hfw
      rw [hfw]
      exact congrArg Subtype.val (ea.apply_symm_apply _)
    · change Point.map (snd X Y) (Point.map (a ⊗ₘ b) (F w)) = fy w
      rw [← Point.map_comp_apply, tensorHom_snd, Point.map_comp_apply]
      have hfw := congrFun h₂ w
      change Point.map (snd A B) (F w) = fb w at hfw
      rw [hfw]
      exact congrArg Subtype.val (eb.apply_symm_apply _)
  rw [← hEq]
  exact anrem_isHom_comp _ _ _ hF (f4_map_isHom _)

section Relative

variable {X M : Over (Spec ↧ℂ)}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [IsSeparated M.hom]

/-- The relative square over the algebraic base, regarded as a complex scheme.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
abbrev RelativeSquare (p : X ⟶ M) : Over (Spec ↧ℂ) :=
  Over.mk (pullback.fst p.left p.left ≫ X.hom)

/-- The relative square maps into the absolute square by its two projections.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
def relativeSquareInclusion (p : X ⟶ M) : RelativeSquare p ⟶ X ⊗ X :=
  Over.homMk
    (pullback.mapDesc p.left p.left M.hom ≫ (pullback.congrHom (Over.w p) (Over.w p)).hom)
    (by
      change _ ≫ pullback.fst X.hom X.hom ≫ X.hom = _
      simp [pullback.congrHom, Category.assoc])

private instance relativeSquareInclusion_isClosedImmersion (p : X ⟶ M) :
    IsClosedImmersion (relativeSquareInclusion p).left :=
  inferInstanceAs (IsClosedImmersion
    (pullback.mapDesc p.left p.left M.hom ≫ (pullback.congrHom (Over.w p) (Over.w p)).hom))

/-- Pair two points of the same fibre in the relative square.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
def relativePair (p : X ⟶ M) (x y : ComplexPoint X)
    (h : Point.map p x = Point.map p y) : ComplexPoint (RelativeSquare p) :=
  let w : x.left ≫ p.left = y.left ≫ p.left := congrArg CommaMorphism.left h
  Over.homMk (pullback.lift x.left y.left w) (by
    change pullback.lift x.left y.left w ≫ pullback.fst p.left p.left ≫ X.hom = _
    exact (pullback.lift_fst_assoc x.left y.left w X.hom).trans (Over.w x))

private theorem relativePair_fst (p : X ⟶ M) (x y : ComplexPoint X)
    (h : Point.map p x = Point.map p y) :
    Point.map (fst X X) (Point.map (relativeSquareInclusion p) (relativePair p x y h)) = x := by
  apply Over.OverMorphism.ext
  have hi : (relativeSquareInclusion p).left ≫ pullback.fst X.hom X.hom =
      pullback.fst p.left p.left := by
    simp [relativeSquareInclusion, pullback.congrHom, Category.assoc]
  change ((relativePair p x y h).left ≫ (relativeSquareInclusion p).left) ≫
    pullback.fst X.hom X.hom = x.left
  rw [Category.assoc, hi]
  exact pullback.lift_fst _ _ _

private theorem relativePair_snd (p : X ⟶ M) (x y : ComplexPoint X)
    (h : Point.map p x = Point.map p y) :
    Point.map (snd X X) (Point.map (relativeSquareInclusion p) (relativePair p x y h)) = y := by
  apply Over.OverMorphism.ext
  have hi : (relativeSquareInclusion p).left ≫ pullback.snd X.hom X.hom =
      pullback.snd p.left p.left := by
    simp [relativeSquareInclusion, pullback.congrHom, Category.assoc]
  change ((relativePair p x y h).left ≫ (relativeSquareInclusion p).left) ≫
    pullback.snd X.hom X.hom = y.left
  rw [Category.assoc, hi]
  exact pullback.lift_snd _ _ _

/-- Two holomorphic maps into the total scheme that agree over the base pair into the
relative square holomorphically.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
theorem relativePair_isHom (S : an_ReducedSpace N) (p : X ⟶ M)
    [LocallyOfFiniteType (RelativeSquare p).hom] [QuasiCompact (RelativeSquare p).hom]
    [IsSeparated (RelativeSquare p).hom]
    (a b : N → ComplexPoint X) (hab : ∀ z, Point.map p (a z) = Point.map p (b z))
    (ha : an_IsHom S (f4_analytification X) a) (hb : an_IsHom S (f4_analytification X) b) :
    an_IsHom S (f4_analytification (RelativeSquare p))
      (fun z ↦ relativePair p (a z) (b z) (hab z)) := by
  let i := relativeSquareInclusion p
  let g := fun z ↦ relativePair p (a z) (b z) (hab z)
  letI : LocallyOfFiniteType (X ⊗ X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst X.hom X.hom ≫ X.hom))
  letI : QuasiCompact (X ⊗ X).hom :=
    inferInstanceAs (QuasiCompact (pullback.fst X.hom X.hom ≫ X.hom))
  letI : IsSeparated (X ⊗ X).hom :=
    inferInstanceAs (IsSeparated (pullback.fst X.hom X.hom ≫ X.hom))
  apply closedImmersion_lift_isHom S i g
  apply absolute_product_isHom S
  · have h : Point.map (fst X X) ∘ (Point.map i ∘ g) = a :=
      funext fun z ↦ relativePair_fst p (a z) (b z) (hab z)
    rwa [h]
  · have h : Point.map (snd X X) ∘ (Point.map i ∘ g) = b :=
      funext fun z ↦ relativePair_snd p (a z) (b z) (hab z)
    rwa [h]

end Relative

#print axioms relativePair_isHom
#print axioms absolute_product_isHom

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
