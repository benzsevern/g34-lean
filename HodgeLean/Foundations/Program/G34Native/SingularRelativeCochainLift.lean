module

public import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.Cap.Relative
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cOpenLift

@[expose] public section

/-! # Actual relative cochains for ambient cochains vanishing on a subspace -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- Pullback from the actual relative-chain quotient is injective on cochains.
Source: Hatcher, Algebraic Topology, §3.1, relative singular cochains. -/
theorem singular_relative_cochain_pullback_injective
    (R : Type) [CommRing R] (P : TopPair) (n : ℕ) :
    Function.Injective (relativeCochainToAbsolute R P n) := by
  intro φ ψ he
  ext c
  obtain ⟨a, rfl⟩ := b6m_relativeChainProjection_surjective R P n c
  exact LinearMap.congr_fun he a

end HodgeLean.Foundations.Program.G34Native
