module

public import HodgeLean.Adapters.CupProductOf
public import HodgeLean.Blocks.Weil.WeilClasses
public import HodgeLean.Foundations.Program.CyclotomicWeilDefs
public import HodgeLean.Foundations.Program.G32AssemblyInterfaces
public import HodgeLean.Foundations.Program.G32SupplierDefs
public import HodgeLean.Foundations.Program.PrymContractionDefsInterfaces
public import HodgeLean.Foundations.Program.PrymContractionTwoDefsInterfaces
public import HodgeLean.Foundations.Program.PrymWeilLineAssemblyProofsInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.RealDefs.Operations

@[expose] public section


/-! # Assembly of the degree-six Weil line

Implication from the explicit literature and assembly inputs. The character comparison,
admissibility, embeddings, complementary generators, product algebraicity and degree count
are explicit binders on the assembly. Restored character statements are planned dependencies.
-/

noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 400000

open scoped TensorProduct CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations
open HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program

/-- A prescribed primitive root determines a cyclotomic embedding.
Source: G32 v0.16, proof of Proposition 4.6, paragraph The correspondence;
cyclotomic extension universal property. -/
theorem g32c_embedding_exists (S : g32p_Supplier) (k : ℤˣ) :
    ∃ t : cyc_Field S.m →ₐ[ℚ] ℂ,
      t (g32p_zeta S) = g32p_root S.m ^ (k : ℤ) :=
  g32c_embedding_exists_aux S k

/-- The top exterior power of the sum of all other embedding spaces is nonzero.
Source: G32 v0.16, proof of Proposition 4.6, paragraph The correspondence;
Bourbaki, Algebra, Ch. III, §7.7; `cyc_eigenline_decomposition`. -/
theorem g32c_coLine_ne_bot {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] {m h : ℕ} [NeZero m]
    (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) (t : cyc_Field m →ₐ[ℚ] ℂ) :
    g32c_coLine e t (h * (m.totient - 1)) ≠ ⊥ :=
  g32c_coLine_ne_bot_aux e t

/-- The dimension of the supplier product is the sum of the cyclotomic factor dimensions.
Source: G32 v0.16, proof of Proposition 4.6, paragraph Degrees;
Birkenhake–Lange, Complex Abelian Varieties, §1.3; `cfd_product_dimension`. -/
theorem g32c_degree_count (A : g32t_Sixfold) (X : g32p_Cover A) {r : ℕ}
    (S : Fin r → g32p_Supplier) (hS : ∀ j, g32p_Admissible X.aut (S j)) :
    TopologicalSpace.dim (g32c_B X S hS).left =
      (∑ j, (X.part (S j) (hS j)).k * (S j).m.totient : ℕ) :=
  g32c_degree_count_aux A X S hS

/-- Products of algebraic supplier classes lie in the complex algebraic span of the product.
Source: Fulton, Intersection Theory, §8.1 and §19.1;
`cfd_hom_pullback_span`, `hc9k_cycleClassMultiplicative`; G32 v0.16, Proposition 4.6. -/
theorem g32c_schoen_product_span (A : g32t_Sixfold) (X : g32p_Cover A) {r : ℕ}
    (S : Fin r → g32p_Supplier) (hS : ∀ j, g32p_Admissible X.aut (S j))
    (y : ∀ j, ⋀[ℚ]^(2 * (X.part (S j) (hS j)).k) (HQ (g32c_parts X S hS j) 1))
    (hy : ∀ j, (cupProductOf (g32c_parts X S hS j)).cupWedgeMap _ (y j) ∈
      algebraicCycleClassSpan (g32c_parts X S hS j) (X.part (S j) (hS j)).k)
    (p : ℕ) (hp : 2 * p = ∑ j, 2 * (X.part (S j) (hS j)).k) :
    g32c_classB X S hS (2 * p) (g32c_prodAbs fun j =>
      (HodgeBlocks.complexifyWedge _ (y j) :
        ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ (g32c_parts X S hS j) 1))) ∈
      (algebraicCycleClassSpan (g32c_B X S hS) p).baseChange ℂ :=
  g32c_schoen_product_span_aux A X S hS y hy p hp

end HodgeLean.Foundations.Program
