module
-- shake: keep-all

public import HodgeLean.Foundations.Program.RelativeTorusFlatCoordFramesProofs

/-! Implication from holomorphic generators in flat coordinates to a holomorphic
subbundle of a complexified lattice local system. -/

public section

namespace HodgeLean.Foundations.Program

/-- Pull the holomorphic generators back from their common reference fibre.
Source: `b2_LatticeLocalSystem.IsHolomorphicSubbundle` and `LinearEquiv.apply_symm_apply`. -/
theorem isHolomorphicSubbundle_of_flatCoordFrames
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
    L.IsHolomorphicSubbundle E G :=
  isHolomorphicSubbundle_of_flatCoordFrames_aux L G hframes

example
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
    L.IsHolomorphicSubbundle E G :=
  isHolomorphicSubbundle_of_flatCoordFrames L G hframes

end HodgeLean.Foundations.Program
