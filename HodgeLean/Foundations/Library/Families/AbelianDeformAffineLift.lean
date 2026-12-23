module

public import HodgeLean.Ported.Hironaka.Algebra.Smooth.StandardSmoothLift
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.TensorProduct.Quotient

/-! # Lifting submersive presentations and overlap isomorphisms over square-zero extensions -/

public section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformAffineLift

open Algebra Algebra.StandardSmoothLift

/-- Over a square-zero base extension the lifted quotient already has an invertible
Jacobian, so the equations give a submersive presentation on the entire quotient. -/
theorem isStandardSmooth_liftedQuot_of_squareZero
    {R' R A : Type} [CommRing R'] [CommRing R] [CommRing A]
    [Algebra R' R] [Algebra R A] {ι σ : Type} [Finite ι] [Finite σ]
    (hπ : Function.Surjective (algebraMap R' R))
    (hI : RingHom.ker (algebraMap R' R) * RingHom.ker (algebraMap R' R) = ⊥)
    (P : SubmersivePresentation R A ι σ) : IsStandardSmooth R' (LiftedQuot hπ P) := by
  let I := RingHom.ker (algebraMap R' R)
  let T := LiftedQuot hπ P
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
  have he : e (Ideal.Quotient.mk J (liftedJac hπ P)) = 1 ⊗ₜ[R'] liftedJac hπ P := by
    change Algebra.TensorProduct.congr q (.refl : T ≃ₐ[R'] T)
      ((1 : R' ⧸ I) ⊗ₜ[R'] liftedJac hπ P) = _
    simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.coe_toAlgHom, map_one, AlgEquiv.coe_refl, id_eq]
  have hJac : IsUnit (liftedJac hπ P) := by
    apply hJ.isUnit_quotient_mk_iff.mp
    have h : IsUnit ((baseChangeEquiv hπ P) (e (Ideal.Quotient.mk J (liftedJac hπ P)))) := by
      rw [he, baseChangeEquiv_one_tmul_liftedJac]
      exact P.jacobian_isUnit
    simpa only [AlgEquiv.symm_apply_apply] using
      (h.map (baseChangeEquiv hπ P).symm).map e.symm
  exact (show SubmersivePresentation R' T ι σ from
    { toPreSubmersivePresentation := liftedPre hπ P
      jacobian_isUnit := hJac }).isStandardSmooth

#print axioms isStandardSmooth_liftedQuot_of_squareZero

section Overlap

universe u

variable {T B C : Type u} [CommRing T] [CommRing B] [CommRing C]
  [Algebra T B] [Algebra T C]

private theorem exists_quotient_algHom_lift [FormallySmooth T B]
    (I : Ideal T) (hI : I * I = ⊥) (g : B →ₐ[T] C ⧸ I.map (algebraMap T C)) :
    ∃ f : B →ₐ[T] C, ∀ x, Ideal.Quotient.mk _ (f x) = g x := by
  let q := Ideal.Quotient.mkₐ T (I.map (algebraMap T C))
  have hq := Ideal.Quotient.mkₐ_surjective T (I.map (algebraMap T C))
  have hker : IsNilpotent (RingHom.ker q.toRingHom) := by
    refine ⟨2, ?_⟩
    change (RingHom.ker (Ideal.Quotient.mkₐ T (I.map (algebraMap T C))).toRingHom) ^ 2 = ⊥
    rw [Ideal.Quotient.mkₐ_toRingHom, Ideal.mk_ker, ← Ideal.map_pow, pow_two, hI, Ideal.map_bot]
  exact ⟨FormallySmooth.liftOfSurjective g q hq hker,
    FormallySmooth.liftOfSurjective_apply g q hq hker⟩

private theorem bijective_of_quotient_mk_eq (I : Ideal T) (hI : I * I = ⊥)
    (g : B →ₐ[T] B)
    (hg : ∀ x, Ideal.Quotient.mk (I.map (algebraMap T B)) (g x) = Ideal.Quotient.mk _ x) :
    Function.Bijective g := by
  let δ : Module.End T B := g.toLinearMap - 1
  have hmap : (⊤ : Submodule T B).map δ ≤ I • ⊤ := by
    rintro _ ⟨x, -, rfl⟩
    rw [Ideal.smul_top_eq_map]
    exact Ideal.Quotient.eq.mp (hg x)
  have hnil : IsNilpotent δ := by
    refine ⟨2, LinearMap.ext fun x => ?_⟩
    have hx : δ x ∈ I • (⊤ : Submodule T B) :=
      hmap (Submodule.mem_map_of_mem Submodule.mem_top)
    have hδx : δ (δ x) ∈ I • (⊤ : Submodule T B).map δ := by
      rw [← Submodule.map_smul'']
      exact Submodule.mem_map_of_mem hx
    have hzero := Submodule.smul_mono (le_refl I) hmap hδx
    rw [← Submodule.mul_smul, hI, Submodule.bot_smul, Submodule.mem_bot] at hzero
    rw [pow_two]
    exact hzero
  have hu : IsUnit (1 + δ) := hnil.isUnit_one_add
  have hsum : 1 + δ = g.toLinearMap := by
    change 1 + (g.toLinearMap - 1) = g.toLinearMap
    rw [add_comm, sub_add_cancel]
  rw [hsum] at hu
  exact (Module.End.isUnit_iff _).mp hu

/-- Lift a quotient isomorphism between formally smooth algebras over a square-zero ideal.
Both composites of lifts reduce to the identity, and their differences from the identity
have square zero as linear endomorphisms. -/
theorem exists_algEquiv_lift_of_quotient_equiv [FormallySmooth T B] [FormallySmooth T C]
    (I : Ideal T) (hI : I * I = ⊥)
    (e : (B ⧸ I.map (algebraMap T B)) ≃ₐ[T] (C ⧸ I.map (algebraMap T C))) :
    ∃ f : B ≃ₐ[T] C, ∀ x, Ideal.Quotient.mk _ (f x) = e (Ideal.Quotient.mk _ x) := by
  obtain ⟨f, hf⟩ := exists_quotient_algHom_lift I hI (e.toAlgHom.comp (Ideal.Quotient.mkₐ T _))
  obtain ⟨g, hg⟩ :=
    exists_quotient_algHom_lift I hI (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ T _))
  have hf' (x : B) : Ideal.Quotient.mk _ (f x) = e (Ideal.Quotient.mk _ x) := hf x
  have hg' (y : C) : Ideal.Quotient.mk _ (g y) = e.symm (Ideal.Quotient.mk _ y) := hg y
  have hgf := bijective_of_quotient_mk_eq I hI (g.comp f) fun x => by
    rw [AlgHom.comp_apply, hg', hf', AlgEquiv.symm_apply_apply]
  have hfg := bijective_of_quotient_mk_eq I hI (f.comp g) fun y => by
    rw [AlgHom.comp_apply, hf', hg', AlgEquiv.apply_symm_apply]
  have hinj : Function.Injective f := fun _ _ h => hgf.1 (congrArg g h)
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨x, hx⟩ := hfg.2 y
    exact ⟨g x, hx⟩
  exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩, hf'⟩

#print axioms exists_algEquiv_lift_of_quotient_equiv

end Overlap

end HodgeLean.Foundations.Library.Families.AbelianDeformAffineLift
