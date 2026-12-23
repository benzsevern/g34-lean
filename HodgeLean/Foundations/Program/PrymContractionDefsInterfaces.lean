module

public import HodgeLean.Foundations.Program.CycleFoundationsFinite
public import HodgeLean.Foundations.Program.CyclotomicWeilDefs
public import HodgeLean.Foundations.Program.G32AssemblyInterfaces
public import HodgeLean.Foundations.Program.G32SupplierDefs
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section



/-! # Carriers for the first stage of the G32 contraction

The product `A_ρ × B`, `B = ∏_j P_j`, of a realized fibre and supplier parts, its maps to and from
the power `J(C)^{r+1}`, the centralizer `U` of `G` in the symplectic group of `H¹(J; ℂ)`, its
action on the cohomology of each factor and on the multiplicity spaces, the complementary
determinant lines, and the tensor `Γ` in the exterior algebra of the degree-one cohomology of the
factors, with its class on the product. Every carrier is a definition; none records an invariance,
an algebraicity or a contraction.
-/

noncomputable section
set_option maxHeartbeats 400000

open scoped TensorProduct CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations
open HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program

/-! ## Products and powers -/

variable {A : g32t_Sixfold}

/-- The supplier parts `P_j = P_{χ_j}` of a list of admissible suppliers (repetitions allowed, so
that `P_i^{|n_i|}` is a list with `|n_i|` equal entries).
Source: G32 v0.16, proof of Proposition 4.6 (`B = ∏_i P_i^{|n_i|}`). -/
abbrev g32c_parts (X : g32p_Cover A) {r : ℕ} (S : Fin r → g32p_Supplier)
    (hS : ∀ j, g32p_Admissible X.aut (S j)) (j : Fin r) : Over (Spec ↧ℂ) :=
  (X.part (S j) (hS j)).P

/-- The product `B = ∏_j P_j` of the supplier parts, an abelian variety.
Source: G32 v0.16, proof of Proposition 4.6 (`B = ∏_i P_i^{|n_i|}`); `cfd_product`. -/
abbrev g32c_B (X : g32p_Cover A) {r : ℕ} (S : Fin r → g32p_Supplier)
    (hS : ∀ j, g32p_Admissible X.aut (S j)) : Over (Spec ↧ℂ) :=
  cfd_product r (g32c_parts X S hS)

/-- The degree-`n` wedges of the sum of the eigenspaces of the embeddings `s ≠ t`. In degree
`h (φ(m) - 1)` this is the line `det(⊕_{s ≠ t} V_s)`, spanned by `Z = ∏_{s ≠ t} z_s`.
Source: G32 v0.16, proof of Proposition 4.6, paragraph "The correspondence" (`Z_i`). -/
def g32c_coLine {V : Type*} [AddCommGroup V] [Module ℚ V] {m h : ℕ}
    (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) (t : cyc_Field m →ₐ[ℚ] ℂ) (n : ℕ) :
    Submodule ℂ (⋀[ℂ]^n (ℂ ⊗[ℚ] V)) :=
  LinearMap.range (exteriorPower.map n (⨆ (s) (_ : s ≠ t), cyc_eigenspace e s).subtype)

end HodgeLean.Foundations.Program
