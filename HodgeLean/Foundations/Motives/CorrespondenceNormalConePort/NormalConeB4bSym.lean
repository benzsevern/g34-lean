module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bSection

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

section
variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

theorem a3b4b_kaehler_smul_eq (x : A ⊗[k] A) (ω : Ω[A⁄k]) :
    x • ω = (Algebra.TensorProduct.lmul' k x : A) • ω := by
  have h1 : ∀ x : A ⊗[k] A, x - (Algebra.TensorProduct.lmul' k x : A) ⊗ₜ[k] (1 : A) ∈
      KaehlerDifferential.ideal k A := by
    intro x
    change _ ∈ RingHom.ker _
    rw [RingHom.mem_ker]
    simp
  have h2 : (x - (Algebra.TensorProduct.lmul' k x : A) ⊗ₜ[k] (1 : A)) • ω = 0 :=
    Ideal.Cotangent.smul_eq_zero_of_mem (h1 x) ω
  rw [sub_smul, sub_eq_zero] at h2
  rw [h2, ← IsScalarTower.algebraMap_smul (A ⊗[k] A) (Algebra.TensorProduct.lmul' k x : A) ω,
    Algebra.TensorProduct.algebraMap_apply]
  rfl

end

section
variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] {r : ℕ}

def a3b4b_tangentScalar : A →+* a3b3_conormalAlg (KaehlerDifferential.ideal k A) :=
  (algebraMap (A ⊗[k] A) (a3b3_conormalAlg (KaehlerDifferential.ideal k A))).comp
    (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A) (B := A))

def a3b4b_tangentDeg1 :
    Ω[A⁄k] →ₗ[A ⊗[k] A] a3b3_conormalAlg (KaehlerDifferential.ideal k A) :=
  (Ideal.Quotient.mkₐ (A ⊗[k] A) _).toLinearMap ∘ₗ
    SymmetricAlgebra.ι (A ⊗[k] A) (KaehlerDifferential.ideal k A).Cotangent

def a3b4b_tangentPoly (b : Module.Basis (Fin r) A Ω[A⁄k]) :
    MvPolynomial (Fin r) A →+* a3b3_conormalAlg (KaehlerDifferential.ideal k A) :=
  MvPolynomial.eval₂Hom (a3b4b_tangentScalar k A) fun i => a3b4b_tangentDeg1 k A (b i)

abbrev a3b4b_polyAlgebra : Algebra (A ⊗[k] A) (MvPolynomial (Fin r) A) :=
  (MvPolynomial.C.comp (Algebra.TensorProduct.lmul' k : A ⊗[k] A →ₐ[k] A).toRingHom).toAlgebra

def a3b4b_coordLinear (b : Module.Basis (Fin r) A Ω[A⁄k]) :
    letI := a3b4b_polyAlgebra k A (r := r)
    Ω[A⁄k] →ₗ[A ⊗[k] A] MvPolynomial (Fin r) A :=
  letI := a3b4b_polyAlgebra k A (r := r)
  { toFun := fun ω => ∑ i, MvPolynomial.C (b.repr ω i) * MvPolynomial.X i
    map_add' := fun ω ω' => by
      simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := fun x ω => by
      rw [a3b4b_kaehler_smul_eq, RingHom.id_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, MvPolynomial.C_mul, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, mul_assoc] }

def a3b4b_tangentPolyInv (b : Module.Basis (Fin r) A Ω[A⁄k]) :
    letI := a3b4b_polyAlgebra k A (r := r)
    a3b3_conormalAlg (KaehlerDifferential.ideal k A) →ₐ[A ⊗[k] A] MvPolynomial (Fin r) A :=
  letI := a3b4b_polyAlgebra k A (r := r)
  Ideal.Quotient.liftₐ _ (SymmetricAlgebra.lift (a3b4b_coordLinear k A b)) (fun a ha => by
    have hle : (KaehlerDifferential.ideal k A).map (algebraMap (A ⊗[k] A)
        (SymmetricAlgebra (A ⊗[k] A) (KaehlerDifferential.ideal k A).Cotangent)) ≤
        RingHom.ker (SymmetricAlgebra.lift (a3b4b_coordLinear k A b)).toRingHom := by
      refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
      change (SymmetricAlgebra.lift (a3b4b_coordLinear k A b)).toRingHom
        (algebraMap _ _ x) = 0
      rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
        RingHom.algebraMap_toAlgebra]
      have : (Algebra.TensorProduct.lmul' k x : A) = 0 := hx
      simp [this]
    exact hle ha)

theorem a3b4b_tangentPolyInv_deg1 (b : Module.Basis (Fin r) A Ω[A⁄k]) (ω : Ω[A⁄k]) :
    a3b4b_tangentPolyInv k A b (a3b4b_tangentDeg1 k A ω) =
      ∑ i, MvPolynomial.C (b.repr ω i) * MvPolynomial.X i := by
  let := a3b4b_polyAlgebra k A (r := r)
  change SymmetricAlgebra.lift (a3b4b_coordLinear k A b) (SymmetricAlgebra.ι _ _ ω) = _
  rw [SymmetricAlgebra.lift_ι_apply]
  rfl

theorem a3b4b_tangentPolyInv_algebraMap (b : Module.Basis (Fin r) A Ω[A⁄k]) (x : A ⊗[k] A) :
    a3b4b_tangentPolyInv k A b (algebraMap (A ⊗[k] A) _ x) =
      MvPolynomial.C (Algebra.TensorProduct.lmul' k x : A) := by
  let := a3b4b_polyAlgebra k A (r := r)
  rw [AlgHom.commutes, RingHom.algebraMap_toAlgebra]
  rfl

theorem a3b4b_tangentScalar_mul_deg1 (a : A) (ω : Ω[A⁄k]) :
    a3b4b_tangentScalar k A a * a3b4b_tangentDeg1 k A ω = a3b4b_tangentDeg1 k A (a • ω) := by
  simp only [a3b4b_tangentScalar, RingHom.comp_apply]
  rw [← Algebra.smul_def, ← map_smul, ← IsScalarTower.algebraMap_smul (A ⊗[k] A) a ω]
  rfl

theorem a3b4b_tangentPolyInv_comp (b : Module.Basis (Fin r) A Ω[A⁄k]) :
    (a3b4b_tangentPolyInv k A b : _ →+* _).comp (a3b4b_tangentPoly k A b) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, a3b4b_tangentPoly, MvPolynomial.eval₂Hom_C,
      a3b4b_tangentScalar, RingHom.id_apply, RingHom.coe_coe, a3b4b_tangentPolyInv_algebraMap]
    simp
  · intro i
    simp only [RingHom.comp_apply, a3b4b_tangentPoly, MvPolynomial.eval₂Hom_X', RingHom.id_apply,
      RingHom.coe_coe, a3b4b_tangentPolyInv_deg1]
    simp [Finsupp.single_apply]

theorem a3b4b_tangentPoly_comp_inv (b : Module.Basis (Fin r) A Ω[A⁄k]) :
    (a3b4b_tangentPoly k A b).comp (a3b4b_tangentPolyInv k A b : _ →+* _) = RingHom.id _ := by
  apply a3b3_conormalAlg_ringHom_ext
  · intro x
    rw [RingHom.comp_apply, RingHom.id_apply, RingHom.coe_coe, a3b4b_tangentPolyInv_algebraMap]
    simp only [a3b4b_tangentPoly, MvPolynomial.eval₂Hom_C, a3b4b_tangentScalar,
      RingHom.comp_apply]
    rw [← sub_eq_zero, ← map_sub]
    apply a3b3_conormalAlg_algebraMap_eq_zero
    change _ ∈ RingHom.ker _
    rw [RingHom.mem_ker]
    simp
  · intro y
    rw [RingHom.comp_apply, RingHom.id_apply, RingHom.coe_coe]
    change a3b4b_tangentPoly k A b (a3b4b_tangentPolyInv k A b
      (a3b4b_tangentDeg1 k A ((KaehlerDifferential.ideal k A).toCotangent y))) =
      a3b4b_tangentDeg1 k A ((KaehlerDifferential.ideal k A).toCotangent y)
    erw [a3b4b_tangentPolyInv_deg1]
    simp only [map_sum, map_mul, a3b4b_tangentPoly, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', a3b4b_tangentScalar_mul_deg1]
    rw [← map_sum]
    congr 1
    exact b.sum_repr _

theorem a3b4b_tangentPoly_bijective (b : Module.Basis (Fin r) A Ω[A⁄k]) :
    Function.Bijective (a3b4b_tangentPoly k A b) := by
  refine Function.bijective_iff_has_inverse.2 ⟨a3b4b_tangentPolyInv k A b, fun P => ?_, fun y => ?_⟩
  · exact RingHom.congr_fun (a3b4b_tangentPolyInv_comp k A b) P
  · exact RingHom.congr_fun (a3b4b_tangentPoly_comp_inv k A b) y

theorem a3b4b_tangentPoly_C (b : Module.Basis (Fin r) A Ω[A⁄k]) (a : A) :
    a3b4b_tangentPoly k A b (MvPolynomial.C a) = a3b4b_tangentScalar k A a :=
  MvPolynomial.eval₂Hom_C _ _ _

end

end HodgeLean.Adapters
