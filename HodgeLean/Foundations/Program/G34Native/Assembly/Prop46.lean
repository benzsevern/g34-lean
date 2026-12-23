module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCoupledTailDefs
public import HodgeLean.Foundations.Program.G34Native.SignedSchoenContractionChecks
public import HodgeLean.Foundations.Program.CycleFoundationsIntegration
public import HodgeLean.Foundations.Program.G34Native.MarkedContractionDegrees
public import HodgeLean.Foundations.Program.LimitMixedHodgeBor2Graded

/-!
# Proposition 4.6 on the printed Prym family

Implication from stated hypotheses on an arbitrary ordered complement: the frame, dual,
pairing and cross-membership inputs are arguments, not supplied here. This is an assembly
instrument, not evidence for its hypotheses.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Symplectic HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

attribute [local irreducible] markedPrintedGeometricPrymFamily

local notation "P₀" => markedPrintedGeometricPrymFamily.toPrymFamily
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Implication from stated hypotheses on an arbitrary ordered complement of the printed Prym
fibre; the hypotheses are arguments, not supplied here. Assembly instrument, not evidence for them.
Source: G34 v1.5, §4.2, Proposition 4.6, spaces, classes and degrees and Steps 1–3
(checked against source). -/
public theorem g34_prop46_of_ordered_complement
    {r : ℕ} (Q : (P₀).S → Fin r → AbelianQuotient.Variety)
    (m : (P₀).S → Fin r → ℕ)
    (hbound : ∀ s, (∑ j, m s j) ≤ 2 * TopologicalSpace.dim (orderedProductVariety (Q s)).X.left)
    (heven : ∀ s, (∑ j, m s j) % 2 = 0)
    (frame : ∀ s j, Fin (m s j) → ℂ ⊗[ℚ] HQ (Q s j).X 1)
    (B : (P₀).S → AbelianQuotient.Variety)
    (d k : (P₀).S → ℕ)
    (z : ∀ s, ℂ ⊗[ℚ] HQ (B s).X (2 * k s))
    (hB : ∀ s, B s = orderedProductVariety (Q s))
    (hd : ∀ s, d s = TopologicalSpace.dim (B s).X.left)
    (hk : ∀ s, k s = (∑ j, m s j) / 2)
    (hz : ∀ s, HEq (z s) (MarkedCoupledTail.tailClass (Q s) (k s) (m s) (frame s)))
    (y : ∀ s, ℂ ⊗[ℚ] HQ (B s).X (2 * (d s - k s)))
    (hy : ∀ s, y s ∈ (algebraicCycleClassSpan (B s).X (d s - k s)).baseChange ℂ)
    (hpair : ∀ s (hv : 2 * k s + 2 * (d s - k s) = 2 * d s),
      (cupProductOf (B s).X).cupC hv (z s) (y s) ≠ 0)
    (hcross : ∀ s (hc : 2 * 4 + 2 * k s = 2 * (4 + k s)),
      ∀ x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8,
        (HQ.castEquiv (((P₀).fiber s).X ⊗ (B s).X) hc).toLinearMap.baseChange ℂ
          (cq8_crossC ((P₀).fiber s).X (B s).X (2 * 4) (2 * k s) x (z s)) ∈
            (algebraicCycleClassSpan (((P₀).fiber s).X ⊗ (B s).X) (4 + k s)).baseChange ℂ) :
    g34s_Prop46 P₀ := by
  have hProduct : B = fun s => orderedProductVariety (Q s) := funext hB
  subst B
  have hTail : z = fun s => MarkedCoupledTail.tailClass (Q s) (k s) (m s) (frame s) :=
    funext fun s => eq_of_heq (hz s)
  subst z
  have hc (s : (P₀).S) : 2 * 4 + 2 * k s = 2 * (4 + k s) := by omega
  have hv (s : (P₀).S) : 2 * k s + 2 * (d s - k s) = 2 * d s := by
    rw [hd s, hk s, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (heven s))]
    exact (contraction_degree_equations_of_even_degree 4 _ _ (hbound s) (heven s)).2
  let I (s : (P₀).S) : HQ (orderedProductVariety (Q s)).X (2 * d s) ≃ₗ[ℚ] ℚ := by
    letI := (finiteBetti_abelian (orderedProductVariety (Q s)).X).finite (2 * d s)
    refine LinearEquiv.ofFinrankEq _ _ ?_
    obtain ⟨e, _⟩ := cfd_top_integration (orderedProductVariety (Q s)).X (d s) (hd s).symm
    exact e.finrank_eq
  refine markedPrintedGeometricPrymFamily_prop46_of_separated_kernel r Q d
    (fun s => 4 + k s) (fun s => d s - k s) (fun s => 2 * k s)
    (fun s => (hd s).symm) I hc hv ?_
  intro s
  let P := (P₀).fiber s
  letI := (torusCohomology_cupProductOf P.X).finite
  let tail := MarkedCoupledTail.tailClass (Q s) (k s) (m s) (frame s)
  let trace := TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ
  let cup := (cupProductOf (orderedProductVariety (Q s)).X).cupC (hv s) tail (y s)
  have htrace : trace ((I s).toLinearMap.baseChange ℂ cup) ≠ 0 := by
    intro hzero
    have hzero' : trace ((I s).toLinearMap.baseChange ℂ cup) = trace 0 :=
      hzero.trans (map_zero trace).symm
    have hcup : (I s).toLinearMap.baseChange ℂ cup = 0 := trace.injective hzero'
    exact hpair s (hv s)
      ((e1bor2_baseChange_injective (I s).injective)
        (hcup.trans (map_zero ((I s).toLinearMap.baseChange ℂ)).symm))
  exact ⟨tail, y s, hy s, htrace, fun x hx => hcross s (hc s) x hx⟩

end HodgeLean.Foundations.Program.G34Native
