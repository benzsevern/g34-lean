module

public import HodgeLean.Adapters.AbelianEndomorphismsDefs
public import HodgeLean.Adapters.DegreeOneLatticeDefs
public import HodgeLean.Adapters.GagaMaps
public import HodgeLean.Adapters.LatticeClassHQDefs
public import HodgeLean.Foundations.GeometricIntegralitySchemes
public import HodgeLean.Foundations.Program.EisensteinMatrixArithmetic
public import HodgeLean.Foundations.Program.PrymFamilyAssemblyDefs
public import HodgeLean.Foundations.Program.PrymSelectedRealizationMapsInterfaces
public import HodgeLean.Foundations.Program.PrymSelectedRealizationProjectorInterfaces
public import HodgeLean.Foundations.Program.PrymSelectedRealizationTorusInterfaces
public import HodgeLean.Foundations.Program.RelativeTorusAbelian
public import HodgeLean.Foundations.Program.RelativeTorusAbelianDefs
public import HodgeLean.Foundations.Program.RelativeTorusKernel
public import HodgeLean.Foundations.Program.RelativeTorusKernelDefs
public import HodgeLean.Foundations.Program.TorusAlgebraizationDefs
public import HodgeLean.Foundations.Program.TorusAlgebraizationProofs
public import HodgeLean.RealDefs.Operations

@[expose] public section






noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations
open scoped TensorProduct CategoryTheory.MonObj Manifold ContDiff
namespace HodgeLean.Foundations.Program

theorem g32x_modelOperator_period (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q) (φ : Λ →+ Λ)
    (x : HQ (b5_model Λ F hF Q) 1) (l : Λ) :
    letI := b5_groupObj Λ F hF Q hQ
    letI : IsIntegral (b5_model Λ F hF Q).left := b5_integral_aux Λ F hF Q hQ
    letI := b5_smooth_aux Λ F hF Q hQ
    letI := b5_projective_aux Λ F hF Q hQ
    abelianPeriodEquiv _ (b63g_modelOperator Λ F hF Q hQ φ x) (b5_periodEquiv Λ F hF Q hQ l) =
      abelianPeriodEquiv _ x (b5_periodEquiv Λ F hF Q hQ (φ l)) := by
  simp [b63g_modelOperator, b63g_dualOperator, b63g_precomp, b63g_modelMap]


theorem g32y_over_hom_ext {Y X : Over (Spec ↧ℂ)} [IsReduced Y.left]
    [LocallyOfFiniteType Y.hom] [IsProjective X.hom] {f g : Y ⟶ X}
    (h : Point.map f = Point.map g) : f = g := by
  refine Over.OverMorphism.ext ?_
  have hf : f.left ≫ X.hom = Y.hom := Over.w f
  have hg : g.left ≫ X.hom = Y.hom := Over.w g
  have : LocallyOfFiniteType (f.left ≫ X.hom) := by rw [hf]; infer_instance
  refine ext_of_apply_eq (K := ℂ) X.hom Set.univ isOpen_univ.isLocallyClosed dense_univ ?_
    (hf.trans hg.symm)
  intro x _ hx
  obtain ⟨a⟩ : Nonempty (Spec ↧ℂ) := inferInstance
  rw [← pointOfClosedPoint_apply Y.hom x hx a]
  have hh := congrArg (fun z => z.left)
    (congrFun h (Over.homMk (pointOfClosedPoint Y.hom x hx) (by simp) :
      Over.mk (𝟙 (Spec ↧ℂ)) ⟶ Y))
  change (pointOfClosedPoint Y.hom x hx ≫ f.left) a = (pointOfClosedPoint Y.hom x hx ≫ g.left) a
  exact congrArg (fun φ : Spec ↧ℂ ⟶ X.left => φ a) hh

theorem g32y_isMonHom_of_point_map_mul {Y X : Over (Spec ↧ℂ)} [GrpObj Y] [GrpObj X]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective X.hom] (h : Y ⟶ X)
    (hmul : ∀ x y : ComplexPoint Y, Point.map h (x * y) = Point.map h x * Point.map h y) :
    IsMonHom h := by
  have h1 : Point.map h 1 = 1 := by
    have := hmul 1 1
    rw [mul_one] at this
    exact left_eq_mul.mp this
  let s : MonoidalCategory.tensorUnit (Over (Spec ↧ℂ)) ⟶ Over.mk (𝟙 (Spec ↧ℂ)) :=
    Over.homMk (MonoidalCategory.tensorUnit (Over (Spec ↧ℂ))).hom (by simp)
  have hs : s ≫ CartesianMonoidalCategory.toUnit _ = 𝟙 _ :=
    CartesianMonoidalCategory.toUnit_unique _ _
  have : IsIntegral (MonoidalCategory.tensorObj Y Y).left :=
    complexSelfProductIntegral_of_isIntegral Y
  have : LocallyOfFiniteType (MonoidalCategory.tensorObj Y Y).hom := by
    change LocallyOfFiniteType (Limits.pullback.fst Y.hom Y.hom ≫ Y.hom)
    infer_instance
  refine ⟨?_, ?_⟩
  · have h1' : (CartesianMonoidalCategory.toUnit _ ≫ η[Y]) ≫ h =
        CartesianMonoidalCategory.toUnit _ ≫ η[X] := h1
    calc η[Y] ≫ h = s ≫ (CartesianMonoidalCategory.toUnit _ ≫ η[Y]) ≫ h := by
          rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp]
      _ = η[X] := by rw [h1', ← Category.assoc, hs, Category.id_comp]
  · apply g32y_over_hom_ext
    funext z
    change z ≫ μ ≫ h = z ≫ MonoidalCategory.tensorHom h h ≫ μ
    have hz : z = CartesianMonoidalCategory.lift (z ≫ CartesianMonoidalCategory.fst Y Y)
        (z ≫ CartesianMonoidalCategory.snd Y Y) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hz, ← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.lift_map,
      ← Hom.mul_def, ← Hom.mul_def]
    exact hmul _ _


theorem g32y_algebraize_torus_map (X Y : Over (Spec ↧ℂ))
    [GrpObj X] [GrpObj Y] [IsIntegral X.left] [IsIntegral Y.left]
    [Smooth X.hom] [Smooth Y.hom] [IsProjective X.hom] [IsProjective Y.hom]
    (φ : b2_abelianLattice X →+ b2_abelianLattice Y)
    (hφ : b2_abelianF X ≤ (b2_abelianF Y).comap (b2_cplxMap φ)) :
    ∃ f : X ⟶ Y, IsMonHom f ∧ ∀ t,
      Point.map f (Additive.toMul (b2_abelianToPoint X t)) =
        Additive.toMul (b2_abelianToPoint Y (b2_torusHom _ _ φ hφ t)) := by
  classical
  let eX := AddEquiv.ofBijective (b2_abelianToPoint X) (b2_abelianToPoint_bijective X)
  let ψ : Additive (ComplexPoint X) →+ Additive (ComplexPoint Y) :=
    (b2_abelianToPoint Y).comp ((b2_torusHom _ _ φ hφ).comp eX.symm.toAddMonoidHom)
  let F : ComplexPoint X → ComplexPoint Y := fun x ↦ Additive.toMul (ψ (Additive.ofMul x))
  let := b2_latticeMap_discrete (b2_abelianF X) (b2_abelianF_isWeightOne X)
  let := b2_latticeMap_discrete (b2_abelianF Y) (b2_abelianF_isWeightOne Y)
  have hF : ContMDiff (modelWithCornersSelf ℂ (Fin (TopologicalSpace.dim X.left) → ℂ))
      (modelWithCornersSelf ℂ (Fin (TopologicalSpace.dim Y.left) → ℂ)) ω F :=
    (b2_abelianToPoint_contMDiff Y).comp
      ((b2_torusHom_contMDiff _ _ φ hφ).comp (b2_abelianToPoint_symm_contMDiff X))
  obtain ⟨f, hf⟩ := gagam_algebraize X Y F hF
  refine ⟨f, g32y_isMonHom_of_point_map_mul f ?_, ?_⟩
  · intro x y
    rw [hf]
    exact ψ.map_add (Additive.ofMul x) (Additive.ofMul y)
  · intro t
    rw [hf]
    change Additive.toMul (b2_abelianToPoint Y
      (b2_torusHom _ _ φ hφ (eX.symm (eX t)))) = _
    rw [eX.symm_apply_apply]

theorem g32y_lattice_retract_points (X Y : Over (Spec ↧ℂ))
    [GrpObj X] [GrpObj Y] [IsIntegral X.left] [IsIntegral Y.left]
    [Smooth X.hom] [Smooth Y.hom] [IsProjective X.hom] [IsProjective Y.hom]
    (f : AbelianEnd X)
    (iL : b2_abelianLattice Y →+ b2_abelianLattice X)
    (pL : b2_abelianLattice X →+ b2_abelianLattice Y)
    (hiL : b2_abelianF Y ≤ (b2_abelianF X).comap (b2_cplxMap iL))
    (hpL : b2_abelianF X ≤ (b2_abelianF Y).comap (b2_cplxMap pL))
    (N : ℕ) (hret : pL.comp iL = N • AddMonoidHom.id _)
    (hφ : ∀ x l, abelianPeriod X (abelianEndAction X f x) l =
      abelianPeriod X x (iL (pL l))) :
    ∃ i : Y ⟶ X, ∃ q : X ⟶ Y,
      IsMonHom i ∧ IsMonHom q ∧ i ≫ q = 𝟙 Y ^ N ∧ q ≫ i = f.hom ∧
      (∀ t, Point.map i (Additive.toMul (b2_abelianToPoint Y t)) =
        Additive.toMul (b2_abelianToPoint X (b2_torusHom _ _ iL hiL t))) ∧
      ∀ t, Point.map q (Additive.toMul (b2_abelianToPoint X t)) =
        Additive.toMul (b2_abelianToPoint Y (b2_torusHom _ _ pL hpL t)) := by
  classical
  obtain ⟨i, hi, hipt⟩ := g32y_algebraize_torus_map Y X iL hiL
  obtain ⟨q, hq, hqpt⟩ := g32y_algebraize_torus_map X Y pL hpL
  have hiLpL : b2_abelianF X ≤ (b2_abelianF X).comap (b2_cplxMap (iL.comp pL)) := by
    have hc : b2_cplxMap (iL.comp pL) = b2_cplxMap iL ∘ₗ b2_cplxMap pL :=
      by
        ext
        rfl
    intro x hx
    change b2_cplxMap (iL.comp pL) x ∈ b2_abelianF X
    rw [hc, LinearMap.comp_apply]
    exact hiL (hpL hx)
  have hpLiL : b2_abelianF Y ≤ (b2_abelianF Y).comap (b2_cplxMap (pL.comp iL)) := by
    have hc : b2_cplxMap (pL.comp iL) = b2_cplxMap pL ∘ₗ b2_cplxMap iL :=
      by
        ext
        rfl
    intro x hx
    change b2_cplxMap (pL.comp iL) x ∈ b2_abelianF Y
    rw [hc, LinearMap.comp_apply]
    exact hpL (hiL hx)
  refine ⟨i, q, hi, hq, ?_, ?_, hipt, hqpt⟩
  · apply g32y_over_hom_ext
    funext y
    obtain ⟨t, rfl⟩ := b2_abelianToPoint_bijective Y |>.surjective (Additive.ofMul y)
    have hpow (y : ComplexPoint Y) : Point.map (𝟙 Y ^ N) y = y ^ N := by
      change y ≫ (𝟙 Y) ^ N = y ^ N
      rw [MonObj.comp_pow, Category.comp_id]
    change Point.map q (Point.map i (Additive.toMul (b2_abelianToPoint Y t))) =
      Point.map (𝟙 Y ^ N) (Additive.toMul (b2_abelianToPoint Y t))
    rw [hipt, hqpt, hpow, g32y_torusHom_comp _ _ _ iL pL hiL hpL hpLiL]
    have hs : ∀ t, b2_torusHom _ _ (pL.comp iL) hpLiL t = N • t := by
      have hscalar : b2_abelianF Y ≤ (b2_abelianF Y).comap
          (b2_cplxMap (N • AddMonoidHom.id (b2_abelianLattice Y))) := hret ▸ hpLiL
      intro t
      simpa only [hret] using (g32y_torusHom_nsmul (b2_abelianF Y) N hscalar t)
    rw [hs]
    exact (b2_abelianToPoint Y).map_nsmul N t
  · apply g32y_over_hom_ext
    funext x
    obtain ⟨t, rfl⟩ := b2_abelianToPoint_bijective X |>.surjective (Additive.ofMul x)
    change Point.map i (Point.map q (Additive.toMul (b2_abelianToPoint X t))) =
      Point.map f.hom (Additive.toMul (b2_abelianToPoint X t))
    rw [hqpt, hipt, g32y_torusHom_comp _ _ _ pL iL hpL hiL hiLpL]
    exact b2_abelianEnd_torusHom X f (iL.comp pL) hφ hiLpL t

theorem g32y_lattice_retract (X Y : Over (Spec ↧ℂ))
    [GrpObj X] [GrpObj Y] [IsIntegral X.left] [IsIntegral Y.left]
    [Smooth X.hom] [Smooth Y.hom] [IsProjective X.hom] [IsProjective Y.hom]
    (f : AbelianEnd X)
    (iL : b2_abelianLattice Y →+ b2_abelianLattice X)
    (pL : b2_abelianLattice X →+ b2_abelianLattice Y)
    (hiL : b2_abelianF Y ≤ (b2_abelianF X).comap (b2_cplxMap iL))
    (hpL : b2_abelianF X ≤ (b2_abelianF Y).comap (b2_cplxMap pL))
    (N : ℕ) (hret : pL.comp iL = N • AddMonoidHom.id _)
    (hφ : ∀ x l, abelianPeriod X (abelianEndAction X f x) l =
      abelianPeriod X x (iL (pL l))) :
    ∃ i : Y ⟶ X, ∃ q : X ⟶ Y,
      IsMonHom i ∧ IsMonHom q ∧ i ≫ q = 𝟙 Y ^ N ∧ q ≫ i = f.hom := by
  obtain ⟨i, q, hi, hq, hr, hqi, _, _⟩ :=
    g32y_lattice_retract_points X Y f iL pL hiL hpL N hret hφ
  exact ⟨i, q, hi, hq, hr, hqi⟩

end HodgeLean.Foundations.Program
