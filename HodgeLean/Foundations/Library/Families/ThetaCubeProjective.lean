module

public import HodgeLean.Foundations.Program.TorusAlgebraization
public import HodgeLean.Foundations.Program.TorusAlgebraizationB54CoordinateRing
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheaf
import HodgeLean.Ported.Hironaka.Scheme.BlowUp.Rees.Map

/-! # The projective map and reference basis for the theta cube -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Program
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison

section ThetaBasis

variable (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) {N : ℕ}

/-- Evaluating homogeneous coordinates at any theta basis generates the third Veronese algebra.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §7.3
(checked against source), and `b54_basis_generates`. -/
theorem thetaBasis_aeval_surjective (hQ : b2_IsRiemannForm Λ F Q)
    (b : Module.Basis (Fin (N + 1)) ℂ (b5_sections Λ F hF Q 3)) :
    Function.Surjective (MvPolynomial.aeval (R := ℂ) (b54_basisGenerator Λ F hF Q b)) := by
  exact (AlgHom.range_eq_top _).mp (by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact b54_basis_generates Λ F hF Q b (b5_S_generated_one Λ F hF Q hQ))

/-- The projective map defined by a basis of degree-one theta sections.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §4.1 and §7.3
(checked against source), and `b54_gradedAeval`, `b5_S_generated_one`. -/
def thetaBasisMap (hQ : b2_IsRiemannForm Λ F Q)
    (b : Module.Basis (Fin (N + 1)) ℂ (b5_sections Λ F hF Q 3)) :
    (b5_model Λ F hF Q).left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) :=
  let φ := b54_gradedAeval (b5_grade Λ F hF Q)
    (b54_basisGenerator Λ F hF Q b) (fun i ↦ ⟨b i, rfl⟩)
  Proj.map φ (b54_irrelevant_le_map_of_surjective φ (thetaBasis_aeval_surjective Λ F hF Q hQ b))

end ThetaBasis

end HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison

open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison

namespace HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaReductions

/-- The theta-basis map respects the complex structure morphisms.
Source: Hironaka port, `AlgebraicGeometry.Proj.map_toSpecZero_assoc`, and Mathlib,
`MvPolynomial.aeval_C`. -/
theorem thetaBasisMap_comp_π (Λ : Type)
    [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q) {N : ℕ}
    (b : Module.Basis (Fin (N + 1)) ℂ (b5_sections Λ F hF Q 3)) :
    thetaBasisMap Λ F hF Q hQ b ≫ ProjSpace.π ℂ N = (b5_model Λ F hF Q).hom := by
  let G := b5_grade Λ F hF Q
  let v := b54_basisGenerator Λ F hF Q b
  have hv : ∀ i, v i ∈ G 1 := fun i ↦ ⟨b i, rfl⟩
  let φ := b54_gradedAeval G v hv
  have hφ := b54_irrelevant_le_map_of_surjective φ (thetaBasis_aeval_surjective Λ F hF Q hQ b)
  let polynomialConstants := CommRingCat.ofHom (ProjSpace.grad0Equiv ℂ N).toRingHom
  let thetaConstants := CommRingCat.ofHom (algebraMap ℂ (G 0))
  have hc : polynomialConstants ≫ CommRingCat.ofHom (GradedRingHom.zeroRingHom φ) =
      thetaConstants := by
    refine CommRingCat.hom_ext (RingHom.ext fun c ↦ Subtype.ext ?_)
    change MvPolynomial.aeval v (MvPolynomial.C c) = algebraMap ℂ (b5_S Λ F hF Q) c
    exact MvPolynomial.aeval_C v c
  change Proj.map φ hφ ≫ (Proj.toSpecZero _ ≫ Spec.map polynomialConstants) =
    Proj.toSpecZero G ≫ Spec.map thetaConstants
  calc
    _ = Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (GradedRingHom.zeroRingHom φ)) ≫
        Spec.map polynomialConstants := Proj.map_toSpecZero_assoc φ hφ _
    _ = _ := by rw [← Spec.map_comp, hc]

end HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaReductions

namespace HodgeLean.Foundations.Library.Families.ThetaCubeEmbedding

/-- The cube of the positive theta line has a finite nonempty basis, and the associated map
embeds its algebraic model into projective space.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 3.2.7 and Cor. 4.5.3 (checked against source). -/
theorem exists_thetaCubeBasis (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q) :
    ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℂ (b5_sections Λ F hF Q 3)),
      IsClosedImmersion (thetaBasisMap Λ F hF Q hQ b) := by
  have : Module.Finite ℂ (b5_sections Λ F hF Q 3) := b5_sections_finite Λ F hF Q hQ 3
  obtain ⟨s, hs⟩ := b5_Lcube_basepointFree Λ F hF Q hQ 0
  have hpos : 0 < Module.finrank ℂ (b5_sections Λ F hF Q 3) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨s, fun h ↦ hs (congrArg (fun t ↦ t.val 0) h)⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let b := Module.finBasisOfFinrankEq ℂ (b5_sections Λ F hF Q 3) hn
  exact ⟨n, b, b54_polynomial_proj_immersion (b5_grade Λ F hF Q)
    (b54_basisGenerator Λ F hF Q b) (fun i ↦ ⟨b i, rfl⟩)
    (thetaBasis_aeval_surjective Λ F hF Q hQ b)⟩

end HodgeLean.Foundations.Library.Families.ThetaCubeEmbedding

#print axioms HodgeLean.Foundations.Library.Families.ThetaCubeEmbedding.exists_thetaCubeBasis
#print axioms HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaReductions.thetaBasisMap_comp_π
