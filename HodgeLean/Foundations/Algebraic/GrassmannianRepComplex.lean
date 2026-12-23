module

public import HodgeLean.Foundations.Algebraic.GrassmannianRepFunctor

@[expose] public section

/-! # Grassmannian representability: complex points

The complex points of the complex Grassmannian are the morphisms `Spec ℂ → Gr`, hence the rank-`k`
quotients of `ℂ ⊗ ℤⁿ = ℂⁿ`. A morphism from an affine scheme lands in the chart of index `I`
exactly when the corresponding point lies in the chart, that is when the classes of `eᵢ`,
`i ∈ I`, span the quotient.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct Module

namespace HodgeLean.Foundations.Algebraic

variable {k n : ℕ} {A : Type} [CommRing A]

theorem f5rep_corr_chartMor (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) :
    f5rep_Corr (f5rep_chartMor I y) (f5rep_chartPoint I y) := by
  intro C _ g J y' h
  rw [f5rep_SpecMap_chartMor] at h
  rw [f5rep_map_chartPoint]
  exact f5rep_chartPoint_eq_of_chartMor_eq h

theorem f5rep_toGr_chartMor (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) :
    f5rep_toGr k n A (f5rep_chartMor I y) = f5rep_chartPoint I y :=
  f5rep_corr_unique_point (f5rep_corr_toGr (f5rep_chartMor I y)) (f5rep_corr_chartMor I y)

/-- A morphism from `Spec A` lands in the chart of index `I` exactly when its point lies in the
chart of index `I`. -/
theorem f5rep_range_subset_iff_inChart (w : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n))
    (I : f5_PluckerIndex k n) :
    Set.range w ⊆ (Proj.basicOpen (f5_pluckerGrading k n) (f5_pluckerCoord k n I) :
        Set (Proj (f5_pluckerGrading k n))) ↔
      f5rep_InChart I (f5rep_toGr k n A w) := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := f5rep_exists_chartMor I w h
    rw [f5rep_toGr_chartMor]
    exact f5rep_chartPoint_inChart I y
  · intro h
    have e := f5rep_chartPoint_chartCoords h
    have h2 := f5rep_corr_chartMor I (f5rep_chartCoords h)
    rw [e] at h2
    have hw : w = f5rep_chartMor I (f5rep_chartCoords h) :=
      f5rep_corr_unique_hom (f5rep_corr_toGr w) h2
    rw [hw]
    exact f5rep_range_chartMor I _

/-! ### Points in coordinates -/

/-- The identification `A ⊗ ℤⁿ = Aⁿ`, sending `eⱼ` to the `j`-th unit vector.
Source: Bourbaki, Algèbre, Ch. II, §5, no. 1 (extension of scalars of a free module). -/
def f5rep_coordEquiv (A : Type) [CommRing A] (n : ℕ) :
    A ⊗[ℤ] (Fin n → ℤ) ≃ₗ[A] (Fin n → A) :=
  (f5rep_basis A n).equiv (Pi.basisFun A (Fin n)) (Equiv.refl _)

example (j : Fin n) : f5rep_coordEquiv A n (f5rep_basis A n j) = Pi.single j 1 := by
  rw [f5rep_coordEquiv, Basis.equiv_apply, Equiv.refl_apply, Pi.basisFun_apply]

theorem f5rep_coordEquiv_basis (j : Fin n) :
    f5rep_coordEquiv A n (f5rep_basis A n j) = Pi.single j 1 := by
  rw [f5rep_coordEquiv, Basis.equiv_apply, Equiv.refl_apply, Pi.basisFun_apply]

/-- A point of the Grassmannian of a module, transported along a linear isomorphism.
Source: Stacks Project, Tag 089R. -/
def f5rep_grassmannianMap {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M']
    [Module A M'] (L : M ≃ₗ[A] M') (N : Module.Grassmannian A M k) : Module.Grassmannian A M' k where
  toSubmodule := N.toSubmodule.map (L : M →ₗ[A] M')
  finite_quotient := Module.Finite.equiv
    (Submodule.Quotient.equiv N.toSubmodule (N.toSubmodule.map (L : M →ₗ[A] M')) L rfl)
  projective_quotient := Module.Projective.of_equiv
    (Submodule.Quotient.equiv N.toSubmodule (N.toSubmodule.map (L : M →ₗ[A] M')) L rfl)
  rankAtStalk_eq p := by
    rw [← rankAtStalk_eq_of_equiv
      (Submodule.Quotient.equiv N.toSubmodule (N.toSubmodule.map (L : M →ₗ[A] M')) L rfl)]
    exact N.rankAtStalk_eq p

example {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (L : M ≃ₗ[A] M') (N : Module.Grassmannian A M k) :
    (f5rep_grassmannianMap L N).toSubmodule = N.toSubmodule.map (L : M →ₗ[A] M') := rfl

/-- Points of the Grassmannian of a module, transported along a linear isomorphism.
Source: Stacks Project, Tag 089R. -/
def f5rep_grassmannianCongr {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M']
    [Module A M'] (L : M ≃ₗ[A] M') : Module.Grassmannian A M k ≃ Module.Grassmannian A M' k where
  toFun := f5rep_grassmannianMap L
  invFun := f5rep_grassmannianMap L.symm
  left_inv N := Module.Grassmannian.ext (by
    ext v; simp [f5rep_grassmannianMap, Submodule.mem_map_equiv])
  right_inv N := Module.Grassmannian.ext (by
    ext v; simp [f5rep_grassmannianMap, Submodule.mem_map_equiv])

example {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (L : M ≃ₗ[A] M') (N : Module.Grassmannian A M k) :
    (f5rep_grassmannianCongr L).symm (f5rep_grassmannianCongr L N) = N :=
  Equiv.symm_apply_apply _ _

theorem f5rep_grassmannianCongr_toSubmodule {M M' : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] (L : M ≃ₗ[A] M') (N : Module.Grassmannian A M k) :
    (f5rep_grassmannianCongr L N : Submodule A M') = N.toSubmodule.map (L : M →ₗ[A] M') := rfl

theorem f5rep_span_image_eq_top_iff {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M']
    [Module A M'] (Φ : M ≃ₗ[A] M') (S : Set M) :
    Submodule.span A (Φ '' S) = ⊤ ↔ Submodule.span A S = ⊤ := by
  have hmap : Submodule.span A (Φ '' S) = (Submodule.span A S).map (Φ : M →ₗ[A] M') :=
    (Submodule.map_span (Φ : M →ₗ[A] M') S).symm
  have htop : (⊤ : Submodule A M).map (Φ : M →ₗ[A] M') = ⊤ := by
    rw [Submodule.map_top, LinearEquiv.range]
  rw [hmap, ← htop]
  exact (Submodule.map_injective_of_injective Φ.injective).eq_iff

/-- The quotient of a point, in coordinates.
Source: Bourbaki, Algèbre, Ch. II, §1, no. 7 (quotient modules). -/
def f5rep_coordQuotEquiv (N : f5rep_Gr k n A) :
    ((A ⊗[ℤ] (Fin n → ℤ)) ⧸ N.toSubmodule) ≃ₗ[A]
      ((Fin n → A) ⧸ (f5rep_grassmannianCongr (f5rep_coordEquiv A n) N : Submodule A (Fin n → A))) :=
  Submodule.Quotient.equiv N.toSubmodule _ (f5rep_coordEquiv A n) rfl

example (N : f5rep_Gr k n A) : f5rep_coordQuotEquiv N 0 = 0 := map_zero _

theorem f5rep_coordQuotEquiv_mk (N : f5rep_Gr k n A) (v : A ⊗[ℤ] (Fin n → ℤ)) :
    f5rep_coordQuotEquiv N (N.toSubmodule.mkQ v) =
      (f5rep_grassmannianCongr (f5rep_coordEquiv A n) N : Submodule A (Fin n → A)).mkQ
        (f5rep_coordEquiv A n v) := rfl

theorem f5rep_inChart_iff_span (I : f5_PluckerIndex k n) (N : f5rep_Gr k n A) :
    f5rep_InChart I N ↔
      Submodule.span A (((f5rep_grassmannianCongr (f5rep_coordEquiv A n) N :
        Submodule A (Fin n → A))).mkQ '' ((fun i => Pi.single i 1) '' (I.1 : Set (Fin n)))) = ⊤ := by
  rw [f5rep_InChart, ← LinearMap.range_eq_top, f5rep_chartβ, Fintype.range_linearCombination]
  have hset : ((f5rep_grassmannianCongr (f5rep_coordEquiv A n) N :
      Submodule A (Fin n → A))).mkQ '' ((fun i => Pi.single i 1) '' (I.1 : Set (Fin n))) =
      f5rep_coordQuotEquiv N '' Set.range fun b =>
        N.toSubmodule.mkQ (f5rep_basis A n (I.1.orderEmbOfFin I.2 b)) := by
    rw [← Set.range_comp, ← Finset.range_orderEmbOfFin I.1 I.2, ← Set.range_comp,
      ← Set.range_comp]
    congr 1
    funext b
    simp only [Function.comp_apply]
    rw [f5rep_coordQuotEquiv_mk, f5rep_coordEquiv_basis]
  rw [hset, f5rep_span_image_eq_top_iff]


/-! ### Complex points -/

/-- A complex point of the complex Grassmannian is a morphism `Spec ℂ → Gr`.
Source: EGA I, §3.3 (fibre products); Griffiths--Harris, *Principles of Algebraic Geometry*, Ch. 1, §5. -/
def f5rep_complexPointEquiv :
    ComplexPoint (f5_grassmannianOver k n (Spec ↧ℂ) f5_complexStructure) ≃
      (Spec (CommRingCat.of ℂ) ⟶ Proj (f5_pluckerGrading k n)) where
  toFun z := z.left ≫ pullback.snd _ _
  invFun w := Over.homMk (pullback.lift (𝟙 _) w (specZIsTerminal.hom_ext _ _))
    (pullback.lift_fst _ _ _)
  left_inv z := by
    ext : 1
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (Over.w z).symm
    · exact pullback.lift_snd _ _ _
  right_inv w := pullback.lift_snd _ _ _

example (z : ComplexPoint (f5_grassmannianOver k n (Spec ↧ℂ) f5_complexStructure)) :
    f5rep_complexPointEquiv z = z.left ≫ pullback.snd _ _ := rfl


/-- The complex points of the complex Grassmannian are the rank-`k` quotients of `ℂⁿ`.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, Ch. 1, §5; EGA I, §9.7.4. -/
def f5rep_complexEquiv :
    ComplexPoint (f5_grassmannianOver k n (Spec ↧ℂ) f5_complexStructure) ≃
      Module.Grassmannian ℂ (Fin n → ℂ) k :=
  f5rep_complexPointEquiv.trans ((Equiv.ofBijective _ f5rep_toGr_bijective).trans
    (f5rep_grassmannianCongr (f5rep_coordEquiv ℂ n)))

example (z : ComplexPoint (f5_grassmannianOver k n (Spec ↧ℂ) f5_complexStructure)) :
    f5rep_complexEquiv.symm (f5rep_complexEquiv z) = z := Equiv.symm_apply_apply _ _

theorem f5rep_complexEquiv_apply
    (z : ComplexPoint (f5_grassmannianOver k n (Spec ↧ℂ) f5_complexStructure)) :
    f5rep_complexEquiv z = f5rep_grassmannianCongr (f5rep_coordEquiv ℂ n)
      (f5rep_toGr k n ℂ (z.left ≫ pullback.snd _ _)) := rfl

theorem f5rep_mem_complexChart_iff (I : f5_PluckerIndex k n)
    (z : ComplexPoint (f5_grassmannianOver k n (Spec ↧ℂ) f5_complexStructure)) :
    z ∈ Point.overOpen (f5_complexChart k n I) ↔
      Set.range (f5rep_complexPointEquiv z) ⊆
        (Proj.basicOpen (f5_pluckerGrading k n) (f5_pluckerCoord k n I) :
          Set (Proj (f5_pluckerGrading k n))) := by
  constructor
  · intro hz
    have htop := Scheme.preimage_eq_top_of_closedPoint_mem (f5rep_complexPointEquiv z)
      (U := Proj.basicOpen (f5_pluckerGrading k n) (f5_pluckerCoord k n I)) hz
    rintro _ ⟨q, rfl⟩
    have : q ∈ (f5rep_complexPointEquiv z) ⁻¹ᵁ
        Proj.basicOpen (f5_pluckerGrading k n) (f5_pluckerCoord k n I) := by
      rw [htop]; trivial
    exact this
  · intro h
    exact h ⟨_, rfl⟩

theorem f5rep_complex_points :
    ∃ e : ComplexPoint (f5_grassmannianOver k n (Spec ↧ℂ) f5_complexStructure) ≃
        Module.Grassmannian ℂ (Fin n → ℂ) k,
      ∀ (I : f5_PluckerIndex k n) z, z ∈ Point.overOpen (f5_complexChart k n I) ↔
        Submodule.span ℂ ((e z : Submodule ℂ (Fin n → ℂ)).mkQ ''
          ((fun i => Pi.single i 1) '' (I.1 : Set (Fin n)))) = ⊤ := by
  refine ⟨f5rep_complexEquiv, fun I z => ?_⟩
  rw [f5rep_mem_complexChart_iff, f5rep_range_subset_iff_inChart, f5rep_inChart_iff_span]
  rfl

end HodgeLean.Foundations.Algebraic
