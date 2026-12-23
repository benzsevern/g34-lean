module

public import HodgeLean.Foundations.Program.G34Native.MarkedContractionDegreesProofs
import HodgeLean.Foundations.Program.G34Native.MarkedPrintedGeometricPrymFamily
import HodgeLean.Foundations.Program.G34Native.SignedSchoenContractionChecksDefs
import HodgeLean.Foundations.Program.G34Native.SignedSchoenContractionChecksProofs
import HodgeLean.Foundations.Program.CompensationAssemblyCycleLinear

/-!
# Degree and trace inputs for separated Prym contraction

An implication from occurrence cohomological degrees and a top cup realized by a
nonzero complex multiple of a positive-degree cycle on the ordered complement. The marked application
takes its cup realization, dual algebraicity and cross membership as inputs.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

/-- The dimension of the ordered product is the sum of the dimensions of
its occurrences.
Source: `cfd_product_dimension` and the recursive definition of `cfd_product`. -/
public theorem orderedProductVariety_dim_eq_sum
    {r : ℕ} (Q : Fin r → AbelianQuotient.Variety) :
    TopologicalSpace.dim (orderedProductVariety Q).X.left =
      ∑ j, TopologicalSpace.dim (Q j).X.left :=
  orderedProductVariety_dim_eq_sum_aux Q

/-- An even complement degree bounded by the top degree gives both degree
casts for the separated contraction.
Source: G34 v1.5, Proposition 4.6, steps 2–3; `Nat.add_sub_of_le`. -/
public theorem contraction_degree_equations_of_even_degree
    (q d v : ℕ) (hv : v ≤ 2 * d) (heven : v % 2 = 0) :
    (2 * q + v = 2 * (q + v / 2)) ∧ (v + 2 * (d - v / 2) = 2 * d) :=
  contraction_degree_equations_of_even_degree_aux q d v hv heven

/-- A nonzero complex multiple of a positive-degree cycle class has nonzero
trace in the degree-normalized coordinate.
Source: `cfd_top_integration`; Fulton, Intersection Theory, §19.1. -/
public theorem contraction_trace_ne_zero_of_cycle_degree
    (B : Over (Spec ↧ℂ)) [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (d : ℕ) (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ)
    (t : AlgebraicCycle B.left ℚ)
    (ht : I (ccm3_cycleClass B d t) = AlgebraicCycle.degree B.hom t)
    (hdeg : 0 < AlgebraicCycle.degree B.hom t)
    (a : ℂ) (ha : a ≠ 0)
    (w : ℂ ⊗[ℚ] HQ B (2 * d))
    (hw : w = a ⊗ₜ[ℚ] ccm3_cycleClass B d t) :
    TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ (I.toLinearMap.baseChange ℂ w) ≠ 0 :=
  contraction_trace_ne_zero_of_cycle_degree_aux B d I t ht hdeg a ha w hw

-- Two occurrences of a one-dimensional abelian variety contribute twice.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example (E : AbelianQuotient.Variety) (hE : TopologicalSpace.dim E.X.left = 1) :
    TopologicalSpace.dim (orderedProductVariety (fun _ : Fin 2 => E)).X.left = 2 := by
  have hUnit : TopologicalSpace.dim (cfd_product 0 (fun _ => E.X)).left = 0 := by
    change TopologicalSpace.dim (PrimeSpectrum ℂ) = 0
    unfold TopologicalSpace.dim
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
    rfl
  have hOne : TopologicalSpace.dim (cfd_product 1 (fun _ => E.X)).left = 1 :=
    cfd_product_dimension E.X (cfd_product 0 (fun _ => E.X)) 1 0 hE hUnit
  exact cfd_product_dimension E.X (cfd_product 1 (fun _ => E.X)) 1 1 hE hOne

-- Two degree-one occurrences on a complement of dimension two.
example : (2 * 4 + 2 = 2 * (4 + 2 / 2)) ∧ (2 + 2 * (2 - 2 / 2) = 2 * 2) := by
  decide

-- An even degree above the bound breaks the second cast.
example : ¬ (4 + 2 * (1 - 4 / 2) = 2 * (1 : ℕ)) := by
  decide

-- An odd degree within the bound breaks both casts.
example : (2 * 4 + 1 ≠ 2 * (4 + 1 / 2)) ∧ (1 + 2 * (1 - 1 / 2) ≠ 2 * (1 : ℕ)) := by
  decide

-- A degree-one coordinate can give a nonreal trace.
example :
    TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ (Complex.I ⊗ₜ[ℚ] (1 : ℚ)) ≠ 0 := by
  simpa only [TensorProduct.AlgebraTensorModule.rid_tmul, one_smul] using Complex.I_ne_zero

-- The zero cycle gives zero trace even with a nonzero coefficient.
example
    (B : Over (Spec ↧ℂ)) [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (d : ℕ) (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ) :
    TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ
      (I.toLinearMap.baseChange ℂ (Complex.I ⊗ₜ[ℚ] ccm3_cycleClass B d 0)) = 0 := by
  rw [cq_cycleClass_zero, TensorProduct.tmul_zero, map_zero, map_zero]

attribute [local irreducible] markedPrintedGeometricPrymFamily GeometricPrymFamily.toPrymFamily

local notation "markedFamily" => markedPrintedGeometricPrymFamily.toPrymFamily

local notation "markedPrintedGeometricPrymFamily_prop46_of_separated_kernel" =>
  markedPrintedGeometricPrymFamily_prop46_of_separated_kernel_aux

-- The trace helper fills the pairing field with exactly the assembly's cast.
example
    (B : Over (Spec ↧ℂ)) [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (d p v : ℕ) (hv : v + 2 * p = 2 * d) (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ)
    (z : ℂ ⊗[ℚ] HQ B v) (y : ℂ ⊗[ℚ] HQ B (2 * p))
    (t : AlgebraicCycle B.left ℚ)
    (ht : I (ccm3_cycleClass B d t) = AlgebraicCycle.degree B.hom t)
    (hdeg : 0 < AlgebraicCycle.degree B.hom t)
    (a : ℂ) (ha : a ≠ 0)
    (hw : (cupProductOf B).cupC hv z y = a ⊗ₜ[ℚ] ccm3_cycleClass B d t) :
    TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ
      (I.toLinearMap.baseChange ℂ ((cupProductOf B).cupC hv z y)) ≠ 0 :=
  contraction_trace_ne_zero_of_cycle_degree B d I t ht hdeg a ha _ hw

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private def cycleTraceKernelFields
    (A B : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj B] [IsCommMonObj B] [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (d c p q v : ℕ)
    (hc : 2 * q + v = 2 * c) (hv : v + 2 * p = 2 * d)
    (L : Submodule ℂ (ℂ ⊗[ℚ] HQ A (2 * q))) : Prop :=
  ∃ (z : ℂ ⊗[ℚ] HQ B v) (y : ℂ ⊗[ℚ] HQ B (2 * p))
    (t : AlgebraicCycle B.left ℚ) (a : ℂ),
    (∀ x, t x ≠ 0 → Order.coheight x = d) ∧
    0 < AlgebraicCycle.degree B.hom t ∧ a ≠ 0 ∧
    (cupProductOf B).cupC hv z y = a ⊗ₜ[ℚ] ccm3_cycleClass B d t ∧
    y ∈ (algebraicCycleClassSpan B p).baseChange ℂ ∧
    ∀ x ∈ L, (HQ.castEquiv (A ⊗ B) hc).toLinearMap.baseChange ℂ
      (cq8_crossC A B (2 * q) v x z) ∈ (algebraicCycleClassSpan (A ⊗ B) c).baseChange ℂ

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem separatedKernelInput_of_cycle_trace
    (A B : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj B] [IsCommMonObj B] [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (d c p q v : ℕ) (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ)
    (hc : 2 * q + v = 2 * c) (hv : v + 2 * p = 2 * d)
    (L : Submodule ℂ (ℂ ⊗[ℚ] HQ A (2 * q)))
    (hI : ∀ t : AlgebraicCycle B.left ℚ,
      (∀ x, t x ≠ 0 → Order.coheight x = d) →
      I (ccm3_cycleClass B d t) = AlgebraicCycle.degree B.hom t)
    (hfields : cycleTraceKernelFields A B d c p q v hc hv L) :
    SignedSchoenContractionChecks.separatedKernelInput A B d c p q v I hc hv L := by
  unfold cycleTraceKernelFields at hfields
  obtain ⟨z, y, t, a, hpure, hdeg, ha, hw, hy, hcross⟩ := hfields
  exact ⟨z, y, hy, contraction_trace_ne_zero_of_cycle_degree B d I t (hI t hpure)
    hdeg a ha _ hw, hcross⟩

-- Assemble the kernel from the cup realization and the two membership inputs.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example
    (r : ℕ) (Q : (markedFamily).S → Fin r → AbelianQuotient.Variety)
    (m : (markedFamily).S → Fin r → ℕ)
    (hm : ∀ s j, m s j ≤ 2 * TopologicalSpace.dim (Q s j).X.left)
    (heven : ∀ s, (∑ j, m s j) % 2 = 0)
    (hfields : ∀ s,
      let P := (markedFamily).fiber s
      let B := orderedProductVariety (Q s)
      let d := ∑ j, TopologicalSpace.dim (Q s j).X.left
      let v := ∑ j, m s j
      letI := (torusCohomology_cupProductOf P.X).finite
      ∀ (hc : 2 * 4 + v = 2 * (4 + v / 2))
        (hv : v + 2 * (d - v / 2) = 2 * d),
        @cycleTraceKernelFields P.X B.X
          P.grp P.comm P.integral P.smooth P.projective
          B.group B.commutative B.integral B.smooth B.projective
          d (4 + v / 2) (d - v / 2) 4 v hc hv
          (g32p_wedgeClasses P.X P.W.Vs 8)) :
    g34s_Prop46 markedFamily := by
  classical
  let d := fun s => ∑ j, TopologicalSpace.dim (Q s j).X.left
  let v := fun s => ∑ j, m s j
  have hd : ∀ s, TopologicalSpace.dim (orderedProductVariety (Q s)).X.left = d s :=
    fun s => orderedProductVariety_dim_eq_sum (Q s)
  have hvBound s : v s ≤ 2 * d s := by
    change (∑ j, m s j) ≤ 2 * (∑ j, TopologicalSpace.dim (Q s j).X.left)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hm s j
  have h s := contraction_degree_equations_of_even_degree 4 (d s) (v s)
    (hvBound s) (heven s)
  choose I hI using fun s => cfd_top_integration (orderedProductVariety (Q s)).X (d s) (hd s)
  exact markedPrintedGeometricPrymFamily_prop46_of_separated_kernel r Q d
    (fun s => 4 + v s / 2) (fun s => d s - v s / 2) v
    hd I (fun s => (h s).1) (fun s => (h s).2)
    (by
      intro s
      let P := (markedFamily).fiber s
      let B := orderedProductVariety (Q s)
      letI := (torusCohomology_cupProductOf P.X).finite
      exact @separatedKernelInput_of_cycle_trace P.X B.X
        P.grp P.comm P.integral P.smooth P.projective
        B.group B.commutative B.integral B.smooth B.projective
        (d s) (4 + v s / 2) (d s - v s / 2) 4 (v s) (I s) (h s).1 (h s).2
        (g32p_wedgeClasses P.X P.W.Vs 8) (hI s) (hfields s (h s).1 (h s).2))

#print axioms orderedProductVariety_dim_eq_sum
#print axioms contraction_degree_equations_of_even_degree
#print axioms contraction_trace_ne_zero_of_cycle_degree

end HodgeLean.Foundations.Program.G34Native
