module

public import HodgeLean.Foundations.Program.VariationHodgePeriod

/-! # Coherence of a transport frame of a local system

A frame `frame m : A m ≃ L.fiber b₀` that agrees with the marking followed by transport
along every path class to the reference point `b₀` gives, after removing the marking, a
transport-invariant frame `(mark m).symm.trans (frame m)` on the fibres of the local system. This
is the frame-coherence input `hframe` of
`HodgeLean.Foundations.Library.Hilbert.relativeCycleClass_locallyConstant_of_transport`
(P-d unit PD6).
-/

@[expose] public section

namespace HodgeLean.Foundations.Program.d1_LocalSystem

/-- A frame given by the marking followed by transport along every path class to `b₀` is,
after removing the marking, invariant under transport on a path-connected base.
Source: Hatcher, Algebraic Topology (2002), §1.1, composition of path classes in the
fundamental groupoid; Voisin, Hodge Theory and Complex Algebraic Geometry I (2002), §9.2.1,
parallel transport of a local system (citation not checked against the text). -/
theorem transportFrame_coherent
    {B : Type*} [TopologicalSpace B] [PathConnectedSpace B] (L : d1_LocalSystem B) (b₀ : B)
    {A : B → Type*} [∀ m, AddCommMonoid (A m)] [∀ m, Module ℚ (A m)]
    (mark : ∀ m, A m ≃ₗ[ℚ] L.fiber m) (frame : ∀ m, A m ≃ₗ[ℚ] L.fiber b₀)
    (hframe : ∀ m (γ : Path.Homotopic.Quotient m b₀),
      frame m = (mark m).trans (L.transport γ))
    {m m' : B} (γ : Path.Homotopic.Quotient m m') :
    (L.transport γ).trans ((mark m').symm.trans (frame m')) = (mark m).symm.trans (frame m) := by
  let δ : Path.Homotopic.Quotient m' b₀ :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath m' b₀)
  apply LinearEquiv.ext
  intro x
  rw [hframe m' δ, hframe m (γ.trans δ)]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact (L.d1per_transport_trans γ δ x).symm

end HodgeLean.Foundations.Program.d1_LocalSystem
