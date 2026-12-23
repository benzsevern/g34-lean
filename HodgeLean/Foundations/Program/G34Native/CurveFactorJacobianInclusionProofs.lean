module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.JacobianModel
public import HodgeLean.Foundations.Program.G34Native.CurveFactorComparisons
import HodgeLean.Foundations.AbelianQuotient.ImageGroup
import HodgeLean.Foundations.Program.SchoenTowerI2aNormalQuotientComparison
import HodgeLean.Foundations.Program.PrymSelectedRealizationMapsInterfaces
import HodgeLean.Foundations.Program.RelativeTorusKernel

/-! # Algebraization of the saturated Jacobian inclusion -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

local instance curveFactorJacobianPeriodsFinite {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : GaloisCurveCover G n) : Module.Finite ℤ (b3_periodLattice ℂ D.C) :=
  b3_periodLattice_finite (by simp)

local instance curveFactorJacobianPeriodsFree {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : GaloisCurveCover G n) : Module.Free ℤ (b3_periodLattice ℂ D.C) :=
  b3_periodLattice_free

private theorem closedImmersion_of_point_injective {A B : AbelianQuotient.Variety}
    (f : AbelianQuotient.Hom A B) (hf : Function.Injective (Point.map f.hom)) :
    IsClosedImmersion f.hom.left := by
  obtain ⟨_, _, hIntegral, hSmooth, hProjective, _, _, hSurj⟩ :=
    AbelianQuotient.canonical_image_abelian f
  letI : IsProper f.hom.left := AbelianQuotient.proper_hom f
  let I := AbelianQuotient.imageModel f
  let p := AbelianQuotient.imageFactor f
  letI : IsIntegral I.left := hIntegral
  letI : Smooth I.hom := hSmooth
  letI : IsProjective I.hom := hProjective
  letI : IsProper p.left := by
    haveI : IsProper (p.left ≫ I.hom) := by
      rw [Over.w p]
      infer_instance
    exact IsProper.of_comp p.left I.hom
  have hcomp : p ≫ AbelianQuotient.imageInclusion f = f.hom :=
    Over.OverMorphism.ext (Scheme.Hom.toImage_imageι f.hom.left)
  have hp : Function.Injective (Point.map p) := by
    intro x y h
    apply hf
    rw [← hcomp]
    exact congrArg (Point.map (AbelianQuotient.imageInclusion f)) h
  letI : IsIso p.left := s2v_i2a_proper_point_bijective_isIso A.X I p
    (zmtiso_normal_of_smooth I.left I.hom) ⟨hp, hSurj⟩
  change IsClosedImmersion f.hom.left
  have heq : p.left ≫ (AbelianQuotient.imageInclusion f).left = f.hom.left :=
    congrArg (fun q : A.X ⟶ B.X => q.left) hcomp
  rw [← heq]
  letI : IsClosedImmersion p.left := inferInstance
  letI : IsClosedImmersion (AbelianQuotient.imageInclusion f).left := by
    change IsClosedImmersion f.hom.left.imageι
    infer_instance
  exact IsClosedImmersion.comp p.left (AbelianQuotient.imageInclusion f).left

private theorem pointMap_mul_of_theta
    {S T X Y : Type} [AddMonoid S] [AddMonoid T] [Mul X] [Mul Y]
    (θS : S → X) (θT : T → Y) (t : S →+ T) (f : X → Y)
    (hsurj : Function.Surjective θS)
    (hS : ∀ s v, θS (s + v) = θS s * θS v)
    (hT : ∀ s v, θT (s + v) = θT s * θT v)
    (hf : ∀ s, f (θS s) = θT (t s)) (x y : X) :
    f (x * y) = f x * f y := by
  obtain ⟨s, rfl⟩ := hsurj x
  obtain ⟨v, rfl⟩ := hsurj y
  rw [← hS, hf, map_add, hT, hf, hf]

attribute [local irreducible] b5_model b2_abelianF b5_periodEquiv

set_option maxHeartbeats 400000 in
theorem curveFactor_jacobian_closedImmersion_aux {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : GaloisCurveCover G n) (B : CurveFactorData D) :
    let P := B.fiber D
    let A : AbelianQuotient.Variety := ⟨P.X, P.grp, P.comm, P.integral, P.smooth, P.projective⟩
    ∃ i : AbelianQuotient.Hom A (curveJacobian D.C),
      IsClosedImmersion i.hom.left ∧
      ∀ x : ComplexPoint P.X,
        Point.map i.hom x =
          b5_thetaEquiv (b3_periodLattice ℂ D.C) (b3_periodF ℂ D.C)
            (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection D.C)
            (curveIntersection_riemann D.C) (B.toJacobian D x) := by
  intro P A
  let J := curveJacobian D.C
  let a := b4_groupEnd ℂ (C := D.C) B.coefficient
  let N := B.denominator
  let Λ := b3_periodLattice ℂ D.C
  let F := b3_periodF ℂ D.C
  let hF : b2_IsWeightOne Λ F := b3_isWeightOne (Module.finrank_self ℂ)
  let haF := b4_groupEnd_periodF D.holomorphic_action B.coefficient
  let L := projectorLattice a N
  let FL := projectorF a N F
  letI : Module.Finite ℤ L := Module.Finite.of_injective L.subtype Subtype.val_injective
  letI : Module.Free ℤ L :=
    Module.Free.of_basis (Submodule.basisOfPid (Module.Free.chooseBasis ℤ Λ) L).2
  let hFL := projectorWeightOne a N B.projector_sq B.denominator_ne_zero F hF haF
  let QL := projectorQ a N B.intersection
  let hQL := projectorRiemann a N F B.intersection
    (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) B.intersection B.intersection_spec)
  let θP : b2_torus L FL ≃ₜ ComplexPoint A.X := b5_thetaEquiv L FL hFL QL hQL
  let θJ : b2_torus Λ F ≃ₜ ComplexPoint J.X :=
    b5_thetaEquiv Λ F hF (curveIntersection D.C) (curveIntersection_riemann D.C)
  let t : b2_torus L FL →+ b2_torus Λ F := saturatedTorusInclusion a N F
  let f : ComplexPoint A.X → ComplexPoint J.X := fun x => θJ (t (θP.symm x))
  letI := b2_latticeMap_discrete FL hFL
  letI := b2_latticeMap_discrete F hF
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim A.X.left) A.X.hom := inferInstance
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim J.X.left) J.X.hom := inferInstance
  have hP : ContMDiff 𝓘(ℂ, Fin (TopologicalSpace.dim A.X.left) → ℂ)
      𝓘(ℂ, b5_V L FL) ω θP.symm :=
    (b5_theta_holomorphicFunctions L FL hFL QL hQL).2.1
  have hJ : ContMDiff 𝓘(ℂ, b5_V Λ F)
      𝓘(ℂ, Fin (TopologicalSpace.dim J.X.left) → ℂ) ω θJ :=
    (b5_theta_holomorphicFunctions Λ F hF
      (curveIntersection D.C) (curveIntersection_riemann D.C)).1
  have ht : ContMDiff 𝓘(ℂ, b5_V L FL) 𝓘(ℂ, b5_V Λ F) ω t :=
    b2_torusHom_contMDiff FL F L.subtype.toAddMonoidHom le_rfl
  obtain ⟨u, hu⟩ := gagam_algebraize A.X J.X f (hJ.comp (ht.comp hP))
  have hPoint (x : ComplexPoint A.X) : Point.map u x = θJ (B.toJacobian D x) :=
    congrFun hu x
  have hPointTheta (x : b2_torus L FL) : Point.map u (θP x) = θJ (t x) := by
    simpa only [f, θP.symm_apply_apply] using congrFun hu (θP x)
  have hmon : IsMonHom u := by
    apply g32x_isMonHom_of_pointMap_mul J.X A.X u
    have hpadd (s v : b2_torus L FL) : θP (s + v) = θP s * θP v :=
      (b5_group L FL hFL QL hQL).2.1 s v
    have hjadd (s v : b2_torus Λ F) : θJ (s + v) = θJ s * θJ v :=
      (b5_group Λ F hF (curveIntersection D.C) (curveIntersection_riemann D.C)).2.1 s v
    exact pointMap_mul_of_theta θP θJ t (Point.map u) θP.surjective hpadd hjadd hPointTheta
  let i : AbelianQuotient.Hom A J := ⟨u, hmon⟩
  have hinj : Function.Injective (Point.map i.hom) := by
    change Function.Injective (Point.map u)
    intro x y h
    apply B.toJacobian_injective D
    apply θJ.injective
    exact (hPoint x).symm.trans (h.trans (hPoint y))
  exact ⟨i, closedImmersion_of_point_injective i hinj, hPoint⟩


end HodgeLean.Foundations.Program.G34Native
