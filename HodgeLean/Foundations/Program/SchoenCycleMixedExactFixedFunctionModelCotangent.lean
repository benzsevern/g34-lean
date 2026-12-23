module

public import HodgeLean.Foundations.Program.SchoenCycleFormalCoordinateFunctionModelBasis
public import HodgeLean.Foundations.Program.SchoenCycleFormalCoordinateFunctionBasis
public import HodgeLean.Foundations.Program.SchoenCycleComplexFixedFunctionNoetherian
public import HodgeLean.Foundations.Program.SchoenCycleMixedExactFixedFunctionCoordinates
public import HodgeLean.Foundations.Program.SchoenCycleFixedFunctionFiniteType
public import HodgeLean.Foundations.Program.SchoenCycleComplexAffineFiniteType
public import HodgeLean.Foundations.Program.SchoenCycleMixedExactFixedFunctionGerms
public import HodgeLean.Foundations.Program.SchoenCycleMixedExactStalkInvariants
public import HodgeLean.Foundations.Program.SchoenCycleComplexFixedFunctionLocalDescent
public import HodgeLean.Foundations.Program.SchoenCycleStep1Symmetric
public import HodgeLean.Foundations.Program.SchoenCycleComplexLocalFixedFunctionFormalStalk
public import HodgeLean.Foundations.Program.SchoenCycleMixedInverseStalkInvariantCoordinates
public import HodgeLean.Foundations.Program.SchoenCycleMixedInverseStalkInvariantValues
public import HodgeLean.Foundations.Program.SchoenCycleExactInvariantCotangentBasis

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry MvPolynomial
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

/-- The actual stabilizer local algebra has a formal coefficient model and an actual cotangent basis consisting of exact mixed elementary functions, with their geometric values retained together.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.2, printed p. 13;
Hartshorne, Algebraic Geometry, II.8; Atiyah–Macdonald, Chapter 10. -/
theorem s2e_mixed_exact_fixed_function_formal_cotangent_basis
    (Z B : Over (Spec ↧ℂ)) [IsIntegral Z.left] [Smooth Z.hom]
    [SmoothOfRelativeDimension 1 Z.hom] [IsProjective Z.hom]
    (n : ℕ) (γ : g3_power Z n ⟶ B) (hγ : ∀ σ, s2_permute Z n σ ≫ γ = γ)
    (U : B.left.Opens) (hW : IsAffineOpen (γ.left ⁻¹ᵁ U))
    (x : ComplexPoint (g3_power Z n)) (hxU : x.underlying ∈ γ.left ⁻¹ᵁ U)
    (b : ℕ) (m : Fin b → ℕ) (ι : (Σ a, Fin (m a)) ≃ Fin n)
    (p : Fin b → ComplexPoint Z) (hp : Function.Injective p)
    (hx : ∀ a i, Point.map (g3_proj Z n (ι ⟨a, i⟩)) x = p a)
    (hcx : IsClosed ({x.underlying} : Set (g3_power Z n).left)) :
    let H := s2e_powerPointStabilizer Z n x
    letI : Fintype H := Fintype.ofFinite H
    let a := fun σ : H => s2_permute Z n σ.val
    let ha1 : a 1 = 𝟙 (g3_power Z n) := s2e_step1_permute_one Z n
    let hamul : ∀ u v, a (u * v) = a v ≫ a u := fun u v => s2e_step1_permute_mul Z n u.val v.val
    let hinv := fun σ : H => hγ σ.val
    let hfix := fun σ : H => s2e_complex_point_fixed_underlying (g3_power Z n)
      (a σ) x σ.property
    let W := γ.left ⁻¹ᵁ U
    letI := s2e_step1_sectionAlgebra (g3_power Z n) W
    letI := s2e_step1_sectionAction (g3_power Z n) B H a ha1 hamul γ hinv U
    letI := s2e_step1_sectionAction_smulComm (g3_power Z n) B H a ha1 hamul γ hinv U
    let P := (hW.primeIdealOf ⟨x.underlying, hxU⟩).asIdeal
    let S := FixedPoints.subalgebra ℂ Γ((g3_power Z n).left, W) H
    let Q := P.under S
    let R := (g3_power Z n).left.presheaf.stalk x.underlying
    letI : Algebra ℂ R := (HodgeLean.Foundations.Curves.stalkC x.underlying).toAlgebra
    ∃ (E : AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime Q))
        (Localization.AtPrime Q) ≃ₐ[ℂ]
        AdicCompletion (idealOfVars (Σ a, Fin (m a)) ℂ)
          (MvPolynomial (Σ a, Fin (m a)) ℂ))
      (c : (Σ a, Fin (m a)) → Localization.AtPrime Q)
      (hc : ∀ i, c i ∈ IsLocalRing.maximalIdeal (Localization.AtPrime Q))
      (D : Module.Basis (Σ a, Fin (m a)) ℂ
        (IsLocalRing.maximalIdeal (Localization.AtPrime Q)).Cotangent),
      (∀ i, D i = (IsLocalRing.maximalIdeal (Localization.AtPrime Q)).toCotangent
        ⟨c i, hc i⟩) ∧
      (∀ i, s2e_complex_fixed_function_local_pullback (g3_power Z n) B H a ha1 hamul γ hinv
        U hW x.underlying hxU hfix (c i) =
        aeval (s2e_curvePowerParameter Z n x)
          (rename ι (s2e_mixed_polynomial_invariant_coordinates ℂ b m (X i)).val)) := by
  dsimp only
  let H := s2e_powerPointStabilizer Z n x
  letI : Fintype H := Fintype.ofFinite H
  let a := fun σ : H => s2_permute Z n σ.val
  let ha1 : a 1 = 𝟙 (g3_power Z n) := s2e_step1_permute_one Z n
  let hamul : ∀ u v, a (u * v) = a v ≫ a u := fun u v => s2e_step1_permute_mul Z n u.val v.val
  let hinv := fun σ : H => hγ σ.val
  let hfix := fun σ : H => s2e_complex_point_fixed_underlying (g3_power Z n) (a σ) x σ.property
  letI : IsLocallyNoetherian (g3_power Z n).left :=
    LocallyOfFiniteType.isLocallyNoetherian (g3_power Z n).hom
  letI : Algebra ℂ ((g3_power Z n).left.presheaf.stalk x.underlying) :=
    (HodgeLean.Foundations.Curves.stalkC x.underlying).toAlgebra
  let W := γ.left ⁻¹ᵁ U
  letI := s2e_step1_sectionAlgebra (g3_power Z n) W
  letI := s2e_step1_sectionAction (g3_power Z n) B H a ha1 hamul γ hinv U
  letI := s2e_step1_sectionAction_smulComm (g3_power Z n) B H a ha1 hamul γ hinv U
  let P := (hW.primeIdealOf ⟨x.underlying, hxU⟩).asIdeal
  let S := FixedPoints.subalgebra ℂ Γ((g3_power Z n).left, W) H
  let Q := P.under S
  letI : IsNoetherianRing S := s2e_complex_fixed_function_noetherian
    (g3_power Z n) B H a ha1 hamul γ hinv U hW
  apply s2e_formal_coordinate_functions_basis_and_model
    (s2e_complex_fixed_function_local_pullback (g3_power Z n) B H a ha1 hamul γ hinv
      U hW x.underlying hxU hfix)
    (fun i => aeval (s2e_curvePowerParameter Z n x)
      (rename ι (s2e_mixed_polynomial_invariant_coordinates ℂ b m (X i)).val))
  exact s2e_mixed_exact_fixed_function_coordinates
    Z B n γ hγ U hW x hxU b m ι p hp hx hcx

#print axioms s2e_mixed_exact_fixed_function_formal_cotangent_basis
end HodgeLean.Foundations.Program
