module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodImageProofs

/-! Implication from a trace-form isometry commuting with the quadratic order to transport
of the normalized Weil graph within the bounded period domain. The graph coordinate determines
the full filtration in the fixed marking and is recovered from it. -/

public section

open HodgeLean.Papers

namespace HodgeLean.Foundations.Program

/-- The complexified lattice isometry transports the normalized filtration to a bounded graph.
The opposite eigenblock is the transposed block of the same graph, as forced by isotropy.
Source: G34 v1.5, §2, `def:weiltype` and `subsec:moduli`. Van Geemen, LNM 1594 (1994),
Lemma 5.10. Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §9.6
(checked against sources). -/
theorem weil_period_image_graph {n : ℕ} [NeZero n]
    (d : Fin n ⊕ Fin n → ℤ) (r : Fin n ⊕ Fin n → ℝ)
    (hr : ∀ i, r i ≠ 0)
    (hnorm : ∀ i, (r i : ℂ) ^ 2 * d i = Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i)
    (g : weil_period_Lattice (Fin n ⊕ Fin n) ≃ₗ[ℤ] weil_period_Lattice (Fin n ⊕ Fin n))
    (hE : ∀ x y, weil_period_E d (g x) (g y) = weil_period_E d x y)
    (hω : ∀ x, g (weil_period_omega x) = weil_period_omega (g x))
    (τ : wtr_Domain n) :
    ∃ σ : wtr_Domain n, weil_period_F r (wtr_toMat n σ) =
      (weil_period_F r (wtr_toMat n τ)).map (g.toLinearMap.baseChange ℂ) :=
  weil_period_image_graph_aux d r hr hnorm g hE hω τ

/-- A normalized filtration has a unique bounded-domain coordinate in the fixed marking.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §9.6,
the matrix domain preceding Remark 9.6.1 (checked against source). See `weil_period_F_injective`. -/
theorem weil_period_coordinate_unique {n : ℕ}
    (r : Fin n ⊕ Fin n → ℝ) (hr : ∀ i, r i ≠ 0) :
    Function.Injective (fun τ : wtr_Domain n => weil_period_F r (wtr_toMat n τ)) :=
  weil_period_coordinate_unique_aux r hr

#print axioms weil_period_image_graph
#print axioms weil_period_coordinate_unique

end HodgeLean.Foundations.Program
