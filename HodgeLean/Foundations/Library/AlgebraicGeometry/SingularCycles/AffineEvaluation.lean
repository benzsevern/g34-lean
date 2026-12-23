module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.EtaleHolomorphicEvaluation
public import HodgeLean.Foundations.Program.SchoenCycleC11AffineHelpers

@[expose] public section

/-! # Affine evaluation and holomorphic étale sections
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
namespace AlgebraicGeometry.SingularCycles

/-- Affine section-algebra coordinates evaluate the actual global regular functions.
Source: Mathlib, Scheme.toSpecΓ_appTop; ComplexPoint.affineSpecEquiv_apply. -/
theorem affine_coordinate_evaluation (X : Over (Spec ↧ℂ)) [IsAffine X.left]
    (z : ComplexPoint X) (b : Γ(X.left, ⊤)) :
    letI := s2e_c11_affineSectionAlgebra X
    s2e_c11_affineCoordinateHomeomorph X z b = Point.evaluate ⊤ b z := by
  letI := s2e_c11_affineSectionAlgebra X
  have hb : (s2e_c11_affineCoordinateIso X).hom.left.appTop
      ((Scheme.ΓSpecIso Γ(X.left, ⊤)).inv b) = b := by
    change X.left.toSpecΓ.appTop ((Scheme.ΓSpecIso Γ(X.left, ⊤)).inv b) = b
    rw [Scheme.toSpecΓ_appTop]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso Γ(X.left, ⊤)).inv_hom_id b
  change affineSpecEquiv Γ(X.left, ⊤) (Point.map (s2e_c11_affineCoordinateIso X).hom z) b = _
  rw [affineSpecEquiv_apply, evaluate_top_eq_appTop, evaluate_top_eq_appTop]
  change (Scheme.ΓSpecIso ↧ℂ).hom
    ((z.left ≫ (s2e_c11_affineCoordinateIso X).hom.left).appTop
      ((Scheme.ΓSpecIso Γ(X.left, ⊤)).inv b)) = _
  rw [Scheme.Hom.comp_appTop]
  change (Scheme.ΓSpecIso ↧ℂ).hom (z.left.appTop
    ((s2e_c11_affineCoordinateIso X).hom.left.appTop
      ((Scheme.ΓSpecIso Γ(X.left, ⊤)).inv b))) = _
  rw [hb]

/-- Continuous lifts through affine étale maps preserve holomorphic regular evaluations.
Source: SGA 1, Exposé XII, §1; the affine coordinate map and étale algebra evaluation. -/
theorem affine_etale_lift_evaluation {M : Type*} [TopologicalSpace M]
    (S : an_ReducedSpace M) {U : Set M} (hU : IsOpen U)
    (X Z : Over (Spec ↧ℂ)) [IsAffine X.left] [IsAffine Z.left]
    (f : X ⟶ Z) [Etale f.left] (s : U → ComplexPoint X) (hs : Continuous s)
    (hbase : ∀ a : Γ(Z.left, ⊤),
      S.IsHolFun (fun y => Point.evaluate ⊤ a (Point.map f (s y))))
    (b : Γ(X.left, ⊤)) : S.IsHolFun (fun y => Point.evaluate ⊤ b (s y)) := by
  letI := s2e_c11_affineSectionAlgebra X
  letI := s2e_c11_affineSectionAlgebra Z
  let A := Γ(Z.left, ⊤)
  let B := Γ(X.left, ⊤)
  let g : A →ₐ[ℂ] B := s2e_c11_affineCoordinateAlgHom X Z f
  letI : Algebra A B := g.toRingHom.toAlgebra
  letI : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  have het : g.toRingHom.Etale := by
    have h : Etale (Spec.map (CommRingCat.ofHom g.toRingHom)) := by
      rw [s2e_c11_affineCoordinateAlgHom_spec]
      infer_instance
    rw [HasRingHomProperty.Spec_iff (P := @Etale)] at h
    exact h
  letI : Algebra.Etale A B := RingHom.etale_algebraMap.mp het
  let E : U → (B →ₐ[ℂ] ℂ) := fun y => s2e_c11_affineCoordinateHomeomorph X (s y)
  have hE : Continuous E := (s2e_c11_affineCoordinateHomeomorph X).continuous.comp hs
  have hEa : ∀ a : A, S.IsHolFun (fun y => E y (algebraMap A B a)) := by
    intro a
    have heq : (fun y => E y (algebraMap A B a)) =
        (fun y => Point.evaluate ⊤ a (Point.map f (s y))) := by
      funext y
      have h := congrArg (fun φ : A →ₐ[ℂ] ℂ => φ a)
        (s2e_c11_affineCoordinateHomeomorph_naturality X Z f (s y))
      exact h.symm.trans (affine_coordinate_evaluation Z _ a)
    rw [heq]
    exact hbase a
  have h := etale_holomorphic_evaluation S hU E
    (fun c => (continuous_affineAlgebraHom_apply B c).comp hE) hEa b
  have heq : (fun y => E y b) = (fun y => Point.evaluate ⊤ b (s y)) := by
    funext y
    exact affine_coordinate_evaluation X _ b
  rw [heq] at h
  exact h

end AlgebraicGeometry.SingularCycles
