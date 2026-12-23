module

public import HodgeLean.Foundations.Motives.CorrespondenceFirstFactorProductPair
public import HodgeLean.Foundations.Program.SchoenTransferR2RelativeLift

@[expose] public section

/-! # Relative support retained by the actual arbitrary-factor product trace
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Tracing the first factor of an actual relative product class has an
actual relative lift on the original second-factor pair.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2. -/
theorem singularProductTrace_relative_lift (X : TopCat.{0}) (P : TopPair.{0})
    (hX : ∀ i : ℕ, Module.Finite ℚ (Cohomology ℚ X i)) (d k : ℕ)
    (τ : Cohomology ℚ X d →ₗ[ℚ] ℚ)
    (β : RelativeCohomology ℚ (firstFactorProductPair X P) (d + k)) :
    ∃ γ : RelativeCohomology ℚ P k,
      relativeCohomologyToAbsolute ℚ P k γ =
        singularProductTrace X P.fst hX d k τ
          (relativeCohomologyToAbsolute ℚ (firstFactorProductPair X P) (d + k) β) := by
  let Q := firstFactorProductPair X P
  have hzero : cohomologyMap ℚ (d + k) Q.map
      (relativeCohomologyToAbsolute ℚ Q (d + k) β) = 0 := by
    let S := relativeDualCochainShortComplexNat ℚ Q
    change (HomologicalComplex.homologyMap S.f (d + k) ≫
      HomologicalComplex.homologyMap S.g (d + k)).hom β = 0
    rw [← HomologicalComplex.homologyMap_comp, S.zero,
      HomologicalComplex.homologyMap_zero]
    rfl
  apply s4_assembly_relative_lift
  refine (singularProductTrace_naturality_right X P.fst P.snd hX d k τ P.map
    (relativeCohomologyToAbsolute ℚ Q (d + k) β)).trans ?_
  change singularProductTrace X P.snd hX d k τ
    (cohomologyMap ℚ (d + k) Q.map
      (relativeCohomologyToAbsolute ℚ Q (d + k) β)) = 0
  rw [hzero, map_zero]

end HodgeLean.Foundations.Motives
