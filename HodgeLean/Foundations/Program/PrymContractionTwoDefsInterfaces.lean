module

public import HodgeLean.Adapters.AbelianHomPullbackDefs
public import HodgeLean.Adapters.CupProductOf
public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Blocks.Weil.RationalKernel
public import HodgeLean.Foundations.Program.CycleFoundationsFinite
public import HodgeLean.Foundations.Program.G32AssemblyInterfaces
public import HodgeLean.Foundations.Program.G32SupplierDefs
public import HodgeLean.Foundations.Program.PrymContractionDefsInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.RealDefs.Operations

@[expose] public section


/-! # Carriers for the second stage of the G32 contraction

The correspondence `cfd_corrAction` as a bilinear map and its complexification, the degree-one
map `H¹(A_ρ; ℂ) × ∏_j H¹(P_j; ℂ) → H¹(J; ℂ)^{r+1}` induced by the projection `π`, the class on
`B = ∏_j P_j` of an element of the exterior algebra of the factors' degree-one cohomology, and
the product of a family of factor elements in that exterior algebra. Every carrier is a
definition; none records an invariance, an algebraicity or a contraction.
-/

noncomputable section
set_option maxHeartbeats 400000

open scoped TensorProduct CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations
open HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program

/-! ## The complexified correspondence -/

variable {A : g32t_Sixfold}

/-- The degree-one classes of `B = ∏_j P_j` from those of the factors: the sum of the complexified
pullbacks along the factor projections `cfd_proj`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, §1.3; `cfd_oneMap`. -/
def g32c_oneB (X : g32p_Cover A) {r : ℕ} (S : Fin r → g32p_Supplier)
    (hS : ∀ j, g32p_Admissible X.aut (S j)) :
    (∀ j, ℂ ⊗[ℚ] HQ (g32c_parts X S hS j) 1) →ₗ[ℂ] ℂ ⊗[ℚ] HQ (g32c_B X S hS) 1 :=
  ∑ j, (homPullback (cfd_proj r (g32c_parts X S hS) j) 1).baseChange ℂ ∘ₗ LinearMap.proj j

/-- The class in `H^n(B; ℂ)` of the degree-`n` part of an element of the exterior algebra of the
factors' degree-one cohomology: the exterior power of `g32c_oneB` followed by the cup map. For
the product of the complexified Schoen wedges `y_j` this is the class `Y = ⊠_j y_j` of G32.
Source: G32 v0.16, proof of Proposition 4.6, paragraph "The contraction is nonzero"
(`Y = ⊠_i y_i^{⊠|n_i|}`); Birkenhake–Lange, Lemma 1.3.1. -/
def g32c_classB (X : g32p_Cover A) {r : ℕ} (S : Fin r → g32p_Supplier)
    (hS : ∀ j, g32p_Admissible X.aut (S j)) (n : ℕ)
    (x : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (g32c_parts X S hS j) 1)) :
    ℂ ⊗[ℚ] HQ (g32c_B X S hS) n :=
  letI := (torusCohomology_cupProductOf (g32c_B X S hS)).finite
  ((cupProductOf (g32c_B X S hS)).cupWedgeMap n).baseChange ℂ
    ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm
      (exteriorPower.map n (g32c_oneB X S hS)
        (DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i _) x n)))

/-- The product `⊠_j x_j` in the exterior algebra of `∏_j N_j` of a family `x_j ∈ ⋀ N_j`, in the
order of the factors; `g32c_gammaAbs w x` is `w` times its image under the second inclusion.
Source: G32 v0.16, proof of Proposition 4.6, paragraphs "The correspondence" and "The
contraction is nonzero" (`⊠_i`). -/
def g32c_prodAbs {r : ℕ} {N : Fin r → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module ℂ (N j)]
    (x : ∀ j, ExteriorAlgebra ℂ (N j)) : ExteriorAlgebra ℂ (∀ j, N j) :=
  (List.ofFn fun j => ExteriorAlgebra.map (LinearMap.single ℂ N j) (x j)).prod

end HodgeLean.Foundations.Program
