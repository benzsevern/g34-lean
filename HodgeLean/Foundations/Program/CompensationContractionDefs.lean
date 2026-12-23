module

public import HodgeLean.Foundations.Program.CompensationEightfold

@[expose] public section

/-! Data for contraction in the matched Künneth summand of C8. -/

set_option maxRecDepth 2048
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters ComplexConjugate

namespace HodgeLean.Foundations.Program

/-- Cup image of the second exterior power of a complex subspace of H¹.
Source: Birkenhake–Lange, Complex Abelian Varieties, second edition, Lemma 1.3.1. -/
def cq9_line (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (S : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1)) :
    Submodule ℂ (ℂ ⊗[ℚ] HQ X 2) :=
  Submodule.span ℂ {z | ∃ x ∈ S, ∃ y ∈ S, (cupProductOf X).cupC rfl x y = z}

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (S : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1))
    (x y : ℂ ⊗[ℚ] HQ X 1) (hx : x ∈ S) (hy : y ∈ S) :
    (cupProductOf X).cupC rfl x y ∈ cq9_line X S :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- Contraction on the (6,2) tensor summand, followed by cup with a surface class.
Source: G34 v1.5, proof of Proposition 10.2; Hatcher, Algebraic Topology, §3.2. -/
def cq9_contract {U : Type*} [AddCommGroup U] [Module ℂ U]
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (I : HQ Y 4 →ₗ[ℚ] ℚ) (y : ℂ ⊗[ℚ] HQ Y 2) :
    U ⊗[ℂ] (ℂ ⊗[ℚ] HQ Y 2) →ₗ[ℂ] U :=
  (TensorProduct.rid ℂ U).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id
      ((cq8_scalarC I).comp ((cupProductOf Y).cupC (by norm_num) |>.flip y))

example {U : Type*} [AddCommGroup U] [Module ℂ U]
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (I : HQ Y 4 →ₗ[ℚ] ℚ) (y w : ℂ ⊗[ℚ] HQ Y 2) (u : U) :
    cq9_contract Y I y (u ⊗ₜ[ℂ] w) =
      cq8_scalarC I ((cupProductOf Y).cupC (by norm_num) w y) • u := by
  simp only [cq9_contract, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.flip_apply]
  rfl

/-- The rationally conjugate matched tensor terms, with coefficient c.
Source: G34 v1.5, proof of Proposition 10.2, two independent classes. -/
def cq9_matched {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (c : ℂ) (u ub : U) (w wb : V) : U ⊗[ℂ] V :=
  c • (u ⊗ₜ[ℂ] w) + conj c • (ub ⊗ₜ[ℂ] wb)

example : cq9_matched (1 : ℂ) (1 : ℂ) 0 (1 : ℂ) 0 ≠ 0 := by
  simp only [cq9_matched, one_smul, map_one, TensorProduct.zero_tmul, smul_zero, add_zero]
  intro h
  have := congrArg (TensorProduct.lid ℂ ℂ) h
  norm_num at this

/-- A concrete rank-two test excludes a zero carrier and dependent coordinate lines. -/
example : Module.finrank ℂ (Fin 2 → ℂ) = 2 ∧
    LinearIndependent ℂ (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℂ) := by
  constructor
  · simp
  · convert (Pi.basisFun ℂ (Fin 2)).linearIndependent using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Pi.basisFun_apply]

end HodgeLean.Foundations.Program
