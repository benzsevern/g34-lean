module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth
import HodgeLean.Foundations.Library.Families.AbelianDeformAffineLift
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.TensorProduct.Quotient

/-! # Affine chart and overlap lifting for square-zero extensions -/

public section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformAffine

theorem exists_standardSmooth_lift_of_squareZero_aux
    {R' R A : Type} [CommRing R'] [CommRing R] [CommRing A]
    [Algebra R' R] [Algebra R A] [Algebra.IsStandardSmooth R A]
    (hπ : Function.Surjective (algebraMap R' R))
    (hI : RingHom.ker (algebraMap R' R) * RingHom.ker (algebraMap R' R) = ⊥) :
    ∃ (A' : Type) (r : CommRing A'),
      letI : CommRing A' := r
      ∃ a : Algebra R' A',
        letI : Algebra R' A' := a
        Algebra.IsStandardSmooth R' A' ∧ Nonempty ((R ⊗[R'] A') ≃ₐ[R] A) := by
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := R) (S := A)
  exact ⟨Algebra.StandardSmoothLift.LiftedQuot hπ P, inferInstance, inferInstance,
    AbelianDeformAffineLift.isStandardSmooth_liftedQuot_of_squareZero hπ hI P,
    ⟨Algebra.StandardSmoothLift.baseChangeEquiv hπ P⟩⟩

universe u

theorem exists_standardSmooth_lift_of_squareZero_universe_aux
    {R' R A : Type u} [CommRing R'] [CommRing R] [CommRing A]
    [Algebra R' R] [Algebra R A] [Algebra.IsStandardSmooth R A]
    (hπ : Function.Surjective (algebraMap R' R))
    (hI : RingHom.ker (algebraMap R' R) * RingHom.ker (algebraMap R' R) = ⊥) :
    ∃ (A' : Type u) (r : CommRing A'),
      letI : CommRing A' := r
      ∃ a : Algebra R' A',
        letI : Algebra R' A' := a
        Algebra.IsStandardSmooth R' A' ∧ Nonempty ((R ⊗[R'] A') ≃ₐ[R] A) := by
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := R) (S := A)
  let T := Algebra.StandardSmoothLift.LiftedQuot hπ P
  let I := RingHom.ker (algebraMap R' R)
  let J := I.map (algebraMap R' T)
  let q : (R' ⧸ I) ≃ₐ[R'] R :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R' R) hπ
  let e : (T ⧸ J) ≃ₐ[R'] (R ⊗[R'] T) :=
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor T I).restrictScalars R').trans
      (Algebra.TensorProduct.congr q (.refl : T ≃ₐ[R'] T))
  have hJ : IsNilpotent J := by
    refine ⟨2, ?_⟩
    change (I.map (algebraMap R' T)) ^ 2 = ⊥
    rw [← Ideal.map_pow, pow_two, hI, Ideal.map_bot]
  let jac : T := Algebra.StandardSmoothLift.liftedJac hπ P
  have he : e (Ideal.Quotient.mk J jac) = 1 ⊗ₜ[R'] jac := by
    change Algebra.TensorProduct.congr q (.refl : T ≃ₐ[R'] T)
      ((1 : R' ⧸ I) ⊗ₜ[R'] jac) = _
    simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.coe_toAlgHom, map_one, AlgEquiv.coe_refl, id_eq]
  let baseChange : (R ⊗[R'] T) ≃ₐ[R] A :=
    Algebra.StandardSmoothLift.baseChangeEquiv hπ P
  have hJac : IsUnit jac := by
    apply hJ.isUnit_quotient_mk_iff.mp
    have h : IsUnit (baseChange (e (Ideal.Quotient.mk J jac))) := by
      rw [he]
      change IsUnit (Algebra.StandardSmoothLift.baseChangeEquiv hπ P
        (1 ⊗ₜ[R'] Algebra.StandardSmoothLift.liftedJac hπ P))
      rw [Algebra.StandardSmoothLift.baseChangeEquiv_one_tmul_liftedJac]
      exact P.jacobian_isUnit
    simpa only [AlgEquiv.symm_apply_apply] using (h.map baseChange.symm).map e.symm
  let lifted : Algebra.SubmersivePresentation R' T ι σ :=
    { toPreSubmersivePresentation := Algebra.StandardSmoothLift.liftedPre hπ P
      jacobian_isUnit := hJac }
  exact ⟨T, inferInstance, inferInstance, lifted.isStandardSmooth, ⟨baseChange⟩⟩

theorem exists_affine_overlap_lift_iso_of_squareZero_aux
    {R' R B' C' : Type u} [CommRing R'] [CommRing R] [CommRing B'] [CommRing C']
    [Algebra R' R] [Algebra R' B'] [Algebra R' C']
    [Algebra.Smooth R' B'] [Algebra.Smooth R' C']
    (hπ : Function.Surjective (algebraMap R' R))
    (hI : RingHom.ker (algebraMap R' R) * RingHom.ker (algebraMap R' R) = ⊥)
    (e : (R ⊗[R'] B') ≃ₐ[R] (R ⊗[R'] C')) :
    ∃ f : B' ≃ₐ[R'] C', ∀ x : B', e (1 ⊗ₜ[R'] x) = 1 ⊗ₜ[R'] f x := by
  let I := RingHom.ker (algebraMap R' R)
  let q : (R' ⧸ I) ≃ₐ[R'] R :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R' R) hπ
  let reduction (D : Type u) [CommRing D] [Algebra R' D] :
      (D ⧸ I.map (algebraMap R' D)) ≃ₐ[R'] (R ⊗[R'] D) :=
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor D I).restrictScalars R').trans
      (Algebra.TensorProduct.congr q (.refl : D ≃ₐ[R'] D))
  have reduction_mk (D : Type u) [CommRing D] [Algebra R' D] (x : D) :
      reduction D (Ideal.Quotient.mk _ x) = 1 ⊗ₜ[R'] x := by
    change Algebra.TensorProduct.congr q (.refl : D ≃ₐ[R'] D)
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor D I (Ideal.Quotient.mk _ x)) = _
    simp only [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.coe_toAlgHom, map_one, AlgEquiv.coe_refl, id_eq]
  let reducedIso := ((reduction B').trans (e.restrictScalars R')).trans (reduction C').symm
  obtain ⟨f, hf⟩ := AbelianDeformAffineLift.exists_algEquiv_lift_of_quotient_equiv I hI reducedIso
  refine ⟨f, fun x => ?_⟩
  simpa only [reducedIso, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
    AlgEquiv.restrictScalars_apply, reduction_mk] using (congrArg (reduction C') (hf x)).symm

#print axioms exists_standardSmooth_lift_of_squareZero_aux
#print axioms exists_standardSmooth_lift_of_squareZero_universe_aux
#print axioms exists_affine_overlap_lift_iso_of_squareZero_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformAffine
