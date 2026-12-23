module
-- shake: keep-all

public import HodgeLean.Foundations.Program.RelativeTorusKernelDefs

/-! Implication from holomorphic generators in flat coordinates to a holomorphic
subbundle of a complexified lattice local system. -/

public section

namespace HodgeLean.Foundations.Program

theorem isHolomorphicSubbundle_of_flatCoordFrames_aux
    {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B]
    (L : b2_LatticeLocalSystem B)
    (G : ∀ b, Submodule ℂ (L.cFiber b))
    (hframes : ∀ c : B,
      ∃ (U : Set B) (hU : IsSimplyConnected U) (hc : c ∈ U), IsOpen U ∧
        ∃ (r : ℕ) (v : Fin r → B → L.cFiber c),
          (∀ i, b2_IsHolomorphicOn E (v i) U) ∧
          ∀ b (hb : b ∈ U),
            Submodule.span ℂ (Set.range fun i ↦ v i b) =
              (G b).map (L.flatTransport U hU ⟨b, hb⟩ ⟨c, hc⟩).toLinearMap) :
    L.IsHolomorphicSubbundle E G := by
  classical
  intro c
  obtain ⟨U, hU, hc, hUo, r, v, hv, hspan⟩ := hframes c
  let s (i : Fin r) (b : B) : L.cFiber b :=
    if hb : b ∈ U then (L.flatTransport U hU ⟨b, hb⟩ ⟨c, hc⟩).symm (v i b) else 0
  refine ⟨U, hU, hc, hUo, r, s, ?_, ?_⟩
  · intro i
    unfold b2_LatticeLocalSystem.IsHolomorphicSectionOn b2_IsHolomorphicOn
    apply (hv i).congr
    intro b hb
    simp only [Function.comp_apply, b2_LatticeLocalSystem.flatCoord, s, dif_pos hb,
      LinearEquiv.apply_symm_apply]
  · intro b hb
    let T := L.flatTransport U hU ⟨b, hb⟩ ⟨c, hc⟩
    have hs : (fun i ↦ s i b) = T.symm ∘ (fun i ↦ v i b) := by
      funext i
      simp only [s, dif_pos hb, Function.comp_apply, T]
    rw [hs, Set.range_comp]
    change Submodule.span ℂ (T.symm.toLinearMap '' Set.range (fun i ↦ v i b)) = G b
    rw [← Submodule.map_span, hspan b hb]
    exact (Submodule.map_symm_eq_iff T).2 rfl

end HodgeLean.Foundations.Program
