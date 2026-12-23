module

public import HodgeLean.Foundations.HodgeGroupTransportProofs

public section

/-! # Transport of the Hodge circle and the Hodge group

An equivalence of complexifications that carries one internal decomposition
onto another conjugates the circle action and the grading operator. When the
equivalence comes from a rational one, the two Hodge groups have the same
matrices in corresponding rational bases. For an equivalence that is only
complex-linear, the Hodge group statement is not claimed: rationality of the
defining equations is lost.
-/

open scoped TensorProduct

namespace HodgeLean.Foundations

variable {V V' : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
  (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (hH : DirectSum.IsInternal H)
  (H' : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V')) (hH' : DirectSum.IsInternal H')

/-- An equivalence carrying the pieces of `H` onto those of `H'` conjugates
the circle action.
Source: bookkeeping: shown here. Setting: Abdulali, Internat. J. Math. 10 (1999), §2.5
(the marked family). -/
theorem circleAction_map_equiv
    (u : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V'))
    (hu : ∀ pq, H' pq = (H pq).map u.toLinearMap) (z : Circle) :
    g2_circleAction H' hH' z = u.conj (g2_circleAction H hH z) :=
  HodgeGroupTransportProofs.circleAction_map_equiv_aux H hH H' hH' u hu z

/-- An equivalence carrying the pieces of `H` onto those of `H'` conjugates
the grading operator.
Source: bookkeeping: shown here. Setting: Abdulali, Internat. J. Math. 10 (1999), §2.5
(the marked family). -/
theorem gradingOperator_map_equiv
    (u : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V'))
    (hu : ∀ pq, H' pq = (H pq).map u.toLinearMap) :
    gradingOperator H' hH' = u.conj (gradingOperator H hH) :=
  HodgeGroupTransportProofs.gradingOperator_map_equiv_aux H hH H' hH' u hu

/-- A rational equivalence carrying the pieces of `H` onto those of `H'`
gives equal Hodge groups in a basis and its image.
Source: bookkeeping: shown here. Used for the marking in G34, Hexagon v1.5,
Corollary `cor:typeIII`, TeX line 633. -/
theorem hodgeGroup_map_basis {n : ℕ} (e : V ≃ₗ[ℚ] V') (b : Module.Basis (Fin n) ℚ V)
    (hu : ∀ pq, H' pq = (H pq).map (e.toLinearMap.baseChange ℂ)) :
    g2_hodgeGroup H' hH' (b.map e) = g2_hodgeGroup H hH b :=
  HodgeGroupTransportProofs.hodgeGroup_map_basis_aux H hH H' hH' e b hu

example (z : Circle) (c : ℂˣ) :
    g2_circleAction H hH z =
      (LinearEquiv.smulOfUnit c : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)).conj (g2_circleAction H hH z) := by
  refine circleAction_map_equiv H hH H hH _ (fun pq => le_antisymm (fun x hx => ?_) ?_) z
  · exact Submodule.mem_map.mpr ⟨c⁻¹ • x, (H pq).smul_mem _ hx, smul_inv_smul c x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (H pq).smul_mem _ hx

#print axioms circleAction_map_equiv
#print axioms gradingOperator_map_equiv
#print axioms hodgeGroup_map_basis

end HodgeLean.Foundations
