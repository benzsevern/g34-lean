module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section

/-! # Equivariant homeomorphisms obtained by lifting base homotopies -/
noncomputable section
open unitInterval
namespace HodgeLean.Foundations.Library.Hurwitz

/-- Lifting a homotopy from the identity to a base homeomorphism produces a
homeomorphism upstairs commuting with every specified deck transformation.
The homotopy must stay in the base of the covering throughout.
Source: Hatcher, Algebraic Topology, Propositions 1.30 and 1.34. -/
theorem covering_homeomorph_of_homotopy
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E, X)) (hp : IsCoveringMap p) (h : X ≃ₜ X)
    (H : (ContinuousMap.id X).Homotopy ⟨h, h.continuous⟩) :
    ∃ L : E ≃ₜ E, (∀ z, p (L z) = h (p z)) ∧
      ∀ d : E ≃ₜ E, (∀ z, p (d z) = p z) → ∀ z, L (d z) = d (L z) := by
  let A : C(I × E, X) := ⟨fun z ↦ H (z.1, p z.2),
    H.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩
  have hA : ∀ z, A (0, z) = p ((ContinuousMap.id E) z) := fun z ↦ H.map_zero_left (p z)
  let F := hp.liftHomotopy A (ContinuousMap.id E) hA
  have hF (t : I) (z : E) : p (F (t, z)) = H (t, p z) :=
    congrFun (hp.liftHomotopy_lifts A (ContinuousMap.id E) hA) (t, z)
  have hF0 (z : E) : F (0, z) = z := hp.liftHomotopy_zero A (ContinuousMap.id E) hA z
  have hF1 (z : E) : p (F (1, z)) = h (p z) :=
    (hF 1 z).trans (H.map_one_left (p z))
  let B : C(I × E, X) := ⟨fun z ↦ H (symm z.1, h.symm (p z.2)),
    H.continuous.comp ((continuous_symm.comp continuous_fst).prodMk
      (h.symm.continuous.comp (p.continuous.comp continuous_snd)))⟩
  have hB : ∀ z, B (0, z) = p ((ContinuousMap.id E) z) := by
    intro z
    change H (symm 0, h.symm (p z)) = p z
    rw [symm_zero]
    exact (H.map_one_left (h.symm (p z))).trans (h.apply_symm_apply (p z))
  let G := hp.liftHomotopy B (ContinuousMap.id E) hB
  have hG (t : I) (z : E) : p (G (t, z)) = H (symm t, h.symm (p z)) :=
    congrFun (hp.liftHomotopy_lifts B (ContinuousMap.id E) hB) (t, z)
  have hG0 (z : E) : G (0, z) = z := hp.liftHomotopy_zero B (ContinuousMap.id E) hB z
  have hG1 (z : E) : p (G (1, z)) = h.symm (p z) := by
    rw [hG, symm_one]
    exact H.map_zero_left (h.symm (p z))
  have hleft (z : E) : G (1, F (1, z)) = z := by
    have heq := hp.eq_of_comp_eq
      (G.continuous.comp (continuous_id.prodMk continuous_const))
      (F.continuous.comp (continuous_symm.prodMk continuous_const))
      (g₁ := fun t : I ↦ G (t, F (1, z)))
      (g₂ := fun t : I ↦ F (symm t, z))
      (by funext t; change p (G (t, F (1, z))) = p (F (symm t, z))
          rw [hG, hF1, h.symm_apply_apply, hF])
      0 (by rw [hG0, symm_zero])
    have := congrFun heq 1
    simpa only [symm_one, hF0] using this
  have hright (z : E) : F (1, G (1, z)) = z := by
    have heq := hp.eq_of_comp_eq
      (F.continuous.comp (continuous_id.prodMk continuous_const))
      (G.continuous.comp (continuous_symm.prodMk continuous_const))
      (g₁ := fun t : I ↦ F (t, G (1, z)))
      (g₂ := fun t : I ↦ G (symm t, z))
      (by funext t; change p (F (t, G (1, z))) = p (G (symm t, z))
          rw [hF, hG1, hG, symm_symm])
      0 (by rw [hF0, symm_zero])
    have := congrFun heq 1
    simpa only [symm_one, hG0] using this
  let L : E ≃ₜ E := {
    toFun := fun z ↦ F (1, z)
    invFun := fun z ↦ G (1, z)
    left_inv := hleft
    right_inv := hright
    continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := G.continuous.comp (continuous_const.prodMk continuous_id) }
  refine ⟨L, hF1, ?_⟩
  intro d hd z
  have heq := hp.eq_of_comp_eq
    (F.continuous.comp (continuous_id.prodMk continuous_const))
    (d.continuous.comp (F.continuous.comp (continuous_id.prodMk continuous_const)))
    (g₁ := fun t : I ↦ F (t, d z)) (g₂ := fun t : I ↦ d (F (t, z)))
    (by funext t; change p (F (t, d z)) = p (d (F (t, z)))
        rw [hF, hd, hd, hF])
    0 (by rw [hF0, hF0])
  exact congrFun heq 1

#print axioms covering_homeomorph_of_homotopy
end HodgeLean.Foundations.Library.Hurwitz
