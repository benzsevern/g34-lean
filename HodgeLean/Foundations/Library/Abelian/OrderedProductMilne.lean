module

public import HodgeLean.Foundations.Library.Abelian.OrderedProductNormalization
public import HodgeLean.Foundations.Library.Abelian.MarkedMilneAssembly

@[expose] public section

/-! # Milne transport for the same ordered geometric factors -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations
open Program Symplectic

/-- The actual ordered scheme product, retaining every occurrence.
Source: Birkenhake–Lange, §1.3; `cfd_product`. -/
def orderedProductVariety {r : ℕ} (A : Fin r → AbelianQuotient.Variety) :
    AbelianQuotient.Variety where
  X := cfd_product r (fun j => (A j).X)
  group := inferInstance
  commutative := inferInstance
  integral := inferInstance
  smooth := inferInstance
  projective := inferInstance

/-- Cup realization of the degree-2p part using the actual projection marking.
Source: Birkenhake–Lange, Lemma 1.3.1; Fulton, §19.1. -/
def orderedProduct_class {r : ℕ} (A : Fin r → AbelianQuotient.Variety) (p : ℕ)
    (z : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) :
    ℂ ⊗[ℚ] HQ (orderedProductVariety A).X (2 * p) :=
  letI := (torusCohomology_cupProductOf (orderedProductVariety A).X).finite
  ((cupProductOf (orderedProductVariety A).X).cupWedgeMap (2 * p)).baseChange ℂ
    ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (2 * p)).symm
      (exteriorPower.map (2 * p) (orderedProduct_one A)
        (DirectSum.decompose (fun n : ℕ => ⋀[ℂ]^n _) z (2 * p))))

set_option maxRecDepth 4000 in
/-- Invariant tensors on original factors are algebraic on their actual ordered
product. Integral normalizations are derived from the same positive retractions.
Source: Milne (1999), Theorem 3.2 and Lemma 3.1; G34 v1.5, Proposition 4.6, step 2. -/
theorem orderedProduct_milne_algebraic (J : AbelianQuotient.Variety)
    {r : ℕ} (A : Fin r → AbelianQuotient.Variety)
    (inc : ∀ j, (A j).X ⟶ J.X) (proj : ∀ j, J.X ⟶ (A j).X)
    (degree : Fin r → ℕ) (hd : ∀ j, 0 < degree j)
    (hi : ∀ j, IsMonHom (inc j)) (hq : ∀ j, IsMonHom (proj j))
    (hr : ∀ j, inc j ≫ proj j = 𝟙 (A j).X ^ degree j)
    (pol : HQ J.X 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf J.X) pol))
    (hpos : PolarizationPositive (finiteBetti_abelian J.X) (spec_bettiDeRhamIso_abelian J.X)
      (hodgeDecomposition_of_abelian J.X) (torusCohomology_cupProductOf J.X) hη)
    (act : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1) → ∀ j, Module.End ℂ (ℂ ⊗[ℚ] HQ (A j).X 1))
    (heq : ∀ u ∈ g32p_lefschetz J.X pol, ∀ j,
      u ∘ₗ (homPullback (proj j) 1).baseChange ℂ =
        (homPullback (proj j) 1).baseChange ℂ ∘ₗ act u j)
    (p : ℕ) (z : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (hz : ∀ u ∈ g32p_lefschetz J.X pol,
      ExteriorAlgebra.map (LinearMap.pi fun j => act u j ∘ₗ LinearMap.proj j) z = z) :
    orderedProduct_class A p z ∈
      (algebraicCycleClassSpan (orderedProductVariety A).X p).baseChange ℂ := by
  classical
  let N := ∏ j, degree j
  have hN : 0 < N := Finset.prod_pos (fun j _ => hd j)
  let q : ∀ j, J.X ⟶ (A j).X := fun j => proj j ≫ 𝟙 (A j).X ^ (N / degree j)
  let i : (orderedProductVariety A).X ⟶ g3_power J.X r :=
    g32c_lift J.X r (fun j => (A j).X) inc
  let π := g32c_lower J.X r (fun j => (A j).X) q
  letI : IsMonHom i := g32c_lift_isMonHom J.X r _ inc hi
  have hret : i ≫ π = 𝟙 (orderedProductVariety A).X ^ N :=
    g32c_lift_lower J.X r _ inc q N (fun j =>
      g32c_comp_pow_retract _ _ (hr j) (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
  exact markedMilne_algebraic J (orderedProductVariety A) pol hη hpos r p i π N hN hret
    (orderedProduct_one A) (orderedProduct_lower J A q) (orderedProduct_marking J A q)
    (fun u => LinearMap.pi fun j => act u j ∘ₗ LinearMap.proj j)
    (fun u hu => orderedProduct_equivariant J A q u (act u) fun j =>
      normalizedProjection_intertwines J (A j) (proj j) _ u (act u j) (heq u hu j)) z hz

#print axioms orderedProduct_class
#print axioms orderedProduct_milne_algebraic
end HodgeLean.Foundations
