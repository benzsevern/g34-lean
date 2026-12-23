module

public import HodgeLean.Foundations.Library.Abelian.OrderedProductMaps
public import HodgeLean.Foundations.AbelianQuotient.Defs

@[expose] public section

/-! # Degree-one markings of ordered geometric product maps -/
noncomputable section
open CategoryTheory AlgebraicGeometry HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations
open Program
variable (J : AbelianQuotient.Variety) {r : ℕ} (A : Fin r → AbelianQuotient.Variety)

/-- Sum of the actual ordered projection pullbacks, over complex coefficients.
Source: Birkenhake–Lange, Complex Abelian Varieties, §1.3; `cfd_oneMap`. -/
def orderedProduct_one : (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1) →ₗ[ℂ]
    ℂ ⊗[ℚ] HQ (cfd_product r (fun j => (A j).X)) 1 :=
  ∑ j, (homPullback (cfd_proj r (fun j => (A j).X) j) 1).baseChange ℂ ∘ₗ LinearMap.proj j

/-- Each coordinate is the pullback along that occurrence's actual map.
Source: Birkenhake–Lange, §1.3; G34 v1.5, Proposition 4.6, step 2. -/
def orderedProduct_lower (q : ∀ j, J.X ⟶ (A j).X) :
    (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1) →ₗ[ℂ] (Fin r → ℂ ⊗[ℚ] HQ J.X 1) :=
  LinearMap.pi fun j => (homPullback (q j) 1).baseChange ℂ ∘ₗ LinearMap.proj j

/-- The product marking uses the same actual maps, including any multiplication
normalization already present in them.
Source: Birkenhake–Lange, §1.3; `g32c_lower_proj`, `g32c_proj_one`. -/
theorem orderedProduct_marking (q : ∀ j, J.X ⟶ (A j).X) :
    (homPullback (g32c_lower J.X r (fun j => (A j).X) q) 1).baseChange ℂ ∘ₗ
      orderedProduct_one A = g32p_powerOne J.X r ∘ₗ orderedProduct_lower J A q := by
  apply LinearMap.ext
  intro v
  simp only [orderedProduct_one, orderedProduct_lower, g32p_powerOne,
    LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.pi_apply,
    LinearMap.proj_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← spec_homPullback_comp,
    g32c_lower_proj, spec_homPullback_comp, LinearMap.baseChange_comp, LinearMap.comp_apply]

set_option maxRecDepth 4000 in
/-- Coordinatewise intertwining gives equivariance of the same ordered marking.
Source: G34 v1.5, Proposition 4.6, step 2; `g32c_lowerOne_equivariant_aux`. -/
theorem orderedProduct_equivariant (q : ∀ j, J.X ⟶ (A j).X)
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1))
    (a : ∀ j, Module.End ℂ (ℂ ⊗[ℚ] HQ (A j).X 1))
    (h : ∀ j, u ∘ₗ (homPullback (q j) 1).baseChange ℂ =
      (homPullback (q j) 1).baseChange ℂ ∘ₗ a j) :
    g32p_diag J.X u r ∘ₗ orderedProduct_lower J A q =
      orderedProduct_lower J A q ∘ₗ LinearMap.pi (fun j => a j ∘ₗ LinearMap.proj j) := by
  apply LinearMap.ext
  intro v
  funext j
  simpa only [g32p_diag, orderedProduct_lower, LinearMap.comp_apply,
    LinearMap.pi_apply, LinearMap.proj_apply] using LinearMap.congr_fun (h j) (v j)

#print axioms orderedProduct_one
#print axioms orderedProduct_lower
#print axioms orderedProduct_marking
#print axioms orderedProduct_equivariant
end HodgeLean.Foundations
