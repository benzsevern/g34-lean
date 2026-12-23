module

public import HodgeLean.Foundations.Algebraic.GrassmannianSheafGlue
public import HodgeLean.Foundations.Algebraic.GrassmannianSheafPullback
public import HodgeLean.Foundations.Algebraic.GrassmannianRepPoints

@[expose] public section

/-! # Sheaves on the Grassmannian: the universal matrices on the Plücker charts

A morphism `t : W ⟶ Spec R` is `W ⟶ Spec Γ(W, ⊤) ⟶ Spec R` for the ring map
`f5sheaf_ringOf t : R ⟶ Γ(W, ⊤)`. The chart of index `I` is `Spec` of its chart ring, and carries
the normalized matrix of the universal chart coordinates (`f5sheaf_chartMat`), a `k × n` matrix
whose columns `I` form the identity. Along the morphism `V ⟶ chart` of chart coordinates
`y : ChartVar I → Γ(V, ⊤)` (the chart morphism `f5rep_chartMor I y` preceded by `V ⟶ Spec Γ(V, ⊤)`),
this matrix pulls back to the normalized matrix of `y`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

namespace HodgeLean.Foundations.Algebraic

set_option backward.isDefEq.respectTransparency false

/-! ### Morphisms into affine schemes -/

/-- The ring map `R ⟶ Γ(W, ⊤)` of a morphism `W ⟶ Spec R`.
Source: EGA I, §2.2.4 (morphisms into affine schemes); Stacks Project, Tag 01I1. -/
def f5sheaf_ringOf {W : Scheme.{0}} {R : CommRingCat.{0}} (t : W ⟶ Spec R) : R ⟶ Γ(W, ⊤) :=
  (Scheme.ΓSpecIso R).inv ≫ t.appTop

theorem f5sheaf_eq_toSpecΓ {W : Scheme.{0}} {R : CommRingCat.{0}} (t : W ⟶ Spec R) :
    t = W.toSpecΓ ≫ Spec.map (f5sheaf_ringOf t) := by
  rw [f5sheaf_ringOf, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem f5sheaf_ringOf_toSpecΓ {W : Scheme.{0}} {R : CommRingCat.{0}} (φ : R ⟶ Γ(W, ⊤)) :
    f5sheaf_ringOf (W.toSpecΓ ≫ Spec.map φ) = φ := by
  rw [f5sheaf_ringOf, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

theorem f5sheaf_ringOf_comp {W W' : Scheme.{0}} {R : CommRingCat.{0}} (f : W' ⟶ W)
    (t : W ⟶ Spec R) : f5sheaf_ringOf (f ≫ t) = f5sheaf_ringOf t ≫ f.appTop := by
  rw [f5sheaf_ringOf, f5sheaf_ringOf, Scheme.Hom.comp_appTop, Category.assoc]


/-! ### The charts and their universal matrices -/

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k n : ℕ}

/-- The chart of index `I` is `Spec` of the chart ring.
Source: EGA II, §2.3.6 (the affine opens `D₊(f)` of `Proj`); Stacks Project, Tag 01MA. -/
def f5sheaf_chartIso (I : f5_PluckerIndex k n) :
    (f5_chart k n I).toScheme ≅ Spec (CommRingCat.of (f5rep_ChartRing k n I)) :=
  Proj.basicOpenIsoSpec (f5_pluckerGrading k n) (f5_pluckerCoord k n I)
    (f5rep_pluckerCoord_mem' I) Nat.one_pos

theorem f5sheaf_chartIso_inv_ι (I : f5_PluckerIndex k n) :
    (f5sheaf_chartIso I).inv ≫ (f5_chart k n I).ι =
      Proj.awayι _ _ (f5rep_pluckerCoord_mem' I) Nat.one_pos := rfl

/-- The universal chart coordinates in the chart ring.
Source: EGA I, §9.7.3; Stacks Project, Tag 089T. -/
def f5sheaf_univ (I : f5_PluckerIndex k n) : f5rep_ChartVar k n I → f5rep_ChartRing k n I :=
  fun v => f5rep_polyToChart k n I (X v)

/-- The universal normalized matrix on the chart of index `I`.
Source: EGA I, §9.7.3; Stacks Project, Tag 089T. -/
def f5sheaf_chartMat (I : f5_PluckerIndex k n) :
    Matrix (Fin k) (Fin n) Γ((f5_chart k n I).toScheme, ⊤) :=
  (f5rep_normMat I (f5sheaf_univ I)).map (f5sheaf_ringOf (f5sheaf_chartIso I).hom).hom

/-- The ring map out of the chart ring of chart coordinates `y`.
Source: EGA I, §9.7.3; Stacks Project, Tag 089T. -/
def f5sheaf_chartRingHom {B : Type} [CommRing B] (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → B) : f5rep_ChartRing k n I →+* B :=
  (eval₂Hom (Int.castRingHom B) y).comp (f5rep_chartToPoly k n I)

theorem f5sheaf_chartRingHom_univ {B : Type} [CommRing B] (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → B) : f5sheaf_chartRingHom I y ∘ f5sheaf_univ I = y := by
  funext v
  simp [f5sheaf_chartRingHom, f5sheaf_univ, f5rep_chartToPoly_polyToChart_apply]

/-- The morphism into the chart of index `I` of chart coordinates `y` on a scheme `V`.
Source: EGA I, §9.7.3; Stacks Project, Tag 089T. -/
def f5sheaf_coordMor (V : Scheme.{0}) (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → Γ(V, ⊤)) : V ⟶ (f5_chart k n I).toScheme :=
  V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (f5sheaf_chartRingHom I y)) ≫ (f5sheaf_chartIso I).inv

theorem f5sheaf_coordMor_ι (V : Scheme.{0}) (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → Γ(V, ⊤)) :
    f5sheaf_coordMor V I y ≫ (f5_chart k n I).ι = V.toSpecΓ ≫ f5rep_chartMor I y := by
  rw [f5sheaf_coordMor, Category.assoc, Category.assoc, f5sheaf_chartIso_inv_ι,
    f5rep_chartMor_eq]
  rfl

theorem f5sheaf_ringOf_coordMor (V : Scheme.{0}) (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → Γ(V, ⊤)) :
    f5sheaf_ringOf (f5sheaf_chartIso I).hom ≫ (f5sheaf_coordMor V I y).appTop =
      CommRingCat.ofHom (f5sheaf_chartRingHom I y) := by
  rw [← f5sheaf_ringOf_comp, f5sheaf_coordMor, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, f5sheaf_ringOf_toSpecΓ]

theorem f5sheaf_matPullback_chartMat (V : Scheme.{0}) (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → Γ(V, ⊤)) :
    f5sheaf_matPullback (f5sheaf_coordMor V I y) (f5sheaf_chartMat I) = f5rep_normMat I y := by
  rw [f5sheaf_matPullback, f5sheaf_chartMat, Matrix.map_map]
  have : (⇑(Scheme.Hom.appTop (f5sheaf_coordMor V I y)) ∘
      ⇑(f5sheaf_ringOf (f5sheaf_chartIso I).hom).hom) = f5sheaf_chartRingHom I y := by
    rw [← CommRingCat.hom_ofHom (f5sheaf_chartRingHom I y), ← f5sheaf_ringOf_coordMor]
    rfl
  rw [this, ← f5rep_normMat_map, f5sheaf_chartRingHom_univ]

/-- A morphism landing in the chart of index `I` is the chart morphism of some coordinates. -/
theorem f5sheaf_exists_coord (V : Scheme.{0}) (I : f5_PluckerIndex k n)
    (w : V ⟶ (f5_grassmannian k n).left)
    (hw : Set.range w ⊆ (f5_chart k n I : Set (f5_grassmannian k n).left)) :
    ∃ y, w = V.toSpecΓ ≫ f5rep_chartMor I y := by
  have hr : Set.range w ⊆ Set.range (f5_chart k n I).ι := by
    rw [Scheme.Opens.range_ι]; exact hw
  set w' := IsOpenImmersion.lift (f5_chart k n I).ι w hr
  have hw' : w = (w' ≫ (f5sheaf_chartIso I).hom) ≫ (f5sheaf_chartIso I).inv ≫
      (f5_chart k n I).ι := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
  rw [f5sheaf_eq_toSpecΓ (w' ≫ (f5sheaf_chartIso I).hom), Category.assoc,
    f5sheaf_chartIso_inv_ι] at hw'
  obtain ⟨y, hy⟩ := f5rep_exists_chartMor I (Spec.map (f5sheaf_ringOf
    (w' ≫ (f5sheaf_chartIso I).hom)) ≫ Proj.awayι _ _ (f5rep_pluckerCoord_mem' I) Nat.one_pos)
    (by
      rintro _ ⟨z, rfl⟩
      rw [← Proj.opensRange_awayι _ _ (f5rep_pluckerCoord_mem' I) Nat.one_pos]
      exact ⟨_, rfl⟩)
  exact ⟨y, by rw [hy]; exact hw'⟩


/-! ### Matrix quotients and chart morphisms -/

theorem f5sheaf_matHom_zero {X : Scheme.{0}} {ι κ : Type} [Fintype κ] :
    f5sheaf_matHom (0 : Matrix κ ι Γ(X, ⊤)) = 0 := by
  apply f5sheaf_free_hom_ext
  intro j
  rw [f5sheaf_ιFree_matHom, comp_zero]
  simp [f5sheaf_scal_zero]

theorem f5sheaf_matMap_mul {A : Type} [CommRing A] (T : Matrix (Fin k) (Fin k) A)
    (N : Matrix (Fin k) (Fin n) A) (v : A ⊗[ℤ] (Fin n → ℤ)) :
    f5rep_matMap (T * N) v = T.mulVec (f5rep_matMap N v) := by
  have : f5rep_matMap (T * N) =
      (Matrix.mulVecLin T).restrictScalars A ∘ₗ f5rep_matMap N := by
    apply (f5rep_basis A n).ext
    intro j
    rw [LinearMap.comp_apply, f5rep_matMap_basis, f5rep_matMap_basis]
    ext a
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [this]
  rfl

theorem f5sheaf_ker_le_of_mul {A : Type} [CommRing A] (T : Matrix (Fin k) (Fin k) A)
    (N : Matrix (Fin k) (Fin n) A) :
    LinearMap.ker (f5rep_matMap N) ≤ LinearMap.ker (f5rep_matMap (T * N)) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [f5sheaf_matMap_mul, hv, Matrix.mulVec_zero]

/-- Matrix quotients with the same kernel: if each matrix is a matrix multiple of the other, the
normalized matrices have equal chart morphisms. -/
theorem f5sheaf_chartMor_eq_of_mul {A : Type} [CommRing A] {I J : f5_PluckerIndex k n}
    {y : f5rep_ChartVar k n I → A} {y' : f5rep_ChartVar k n J → A}
    (T T' : Matrix (Fin k) (Fin k) A) (h : T * f5rep_normMat I y = f5rep_normMat J y')
    (h' : T' * f5rep_normMat J y' = f5rep_normMat I y) :
    f5rep_chartMor I y = f5rep_chartMor J y' := by
  apply f5rep_chartMor_eq_of_chartPoint_eq
  apply Module.Grassmannian.ext
  change LinearMap.ker (f5rep_matMap (f5rep_normMat I y)) =
    LinearMap.ker (f5rep_matMap (f5rep_normMat J y'))
  refine le_antisymm ?_ ?_
  · rw [← h]; exact f5sheaf_ker_le_of_mul T _
  · conv_rhs => rw [← h']
    exact f5sheaf_ker_le_of_mul T' _

/-- Isomorphic matrix quotients of normalized matrices have equal chart morphisms. -/
theorem f5sheaf_chartMor_eq_of_quotIso {V : Scheme.{0}} {I J : f5_PluckerIndex k n}
    {y : f5rep_ChartVar k n I → Γ(V, ⊤)} {y' : f5rep_ChartVar k n J → Γ(V, ⊤)}
    (h : f5sheaf_QuotIso (f5sheaf_matHom (f5rep_normMat I y))
      (f5sheaf_matHom (f5rep_normMat J y'))) :
    f5rep_chartMor I y = f5rep_chartMor J y' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨T, hT⟩ := f5sheaf_matHom_surjective e.hom
  obtain ⟨T', hT'⟩ := f5sheaf_matHom_surjective e.inv
  refine f5sheaf_chartMor_eq_of_mul T T' ?_ ?_
  · apply f5sheaf_matHom_injective
    rw [← f5sheaf_matHom_comp, hT, he]
  · apply f5sheaf_matHom_injective
    rw [← f5sheaf_matHom_comp, hT', ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Equal chart morphisms give isomorphic matrix quotients. -/
theorem f5sheaf_quotIso_of_chartMor_eq {V : Scheme.{0}} {I J : f5_PluckerIndex k n}
    {y : f5rep_ChartVar k n I → Γ(V, ⊤)} {y' : f5rep_ChartVar k n J → Γ(V, ⊤)}
    (h : f5rep_chartMor I y = f5rep_chartMor J y') :
    f5sheaf_QuotIso (f5sheaf_matHom (f5rep_normMat I y))
      (f5sheaf_matHom (f5rep_normMat J y')) := by
  have hdet := f5rep_isUnit_of_chartMor_range I J y (h ▸ f5rep_range_chartMor J y')
  have h2 := (f5rep_chartMor_transition I J y hdet).trans h
  have h3 : f5rep_transition I J y = y' := f5rep_chartMor_injective J h2
  have hinv : IsUnit (f5rep_cols (f5rep_normMat I y) J)⁻¹.det := by
    rw [Matrix.det_nonsing_inv]; exact hdet.ringInverse
  refine ⟨f5sheaf_matIso _ hinv, ?_⟩
  change f5sheaf_matHom _ ≫ f5sheaf_matHom _ = _
  rw [f5sheaf_matHom_comp, ← f5rep_normMat_transition I J y hdet, h3]

end HodgeLean.Foundations.Algebraic
