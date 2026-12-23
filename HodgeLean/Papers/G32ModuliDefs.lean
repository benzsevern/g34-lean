module

public import HodgeLean.Papers.G32TransferDefs
public import HodgeLean.Papers.WeilModuliInterfaces

@[expose] public section

/-! # G32 Theorem A, stage 1: the Weil-moduli interface (definitions)

Stage 1 of the premise-first route to G32 v0.16 Theorem A supplies the moduli-space fields of
`G32TransferDatum`: the nine-dimensional base `M`, the universal fibres `univ` and Landherr
coverage `cover`. This file records:

* `g32m_toMat`: the coordinates `ℂ⁹ ≅ M₃(ℂ)`;
* `g32m_periodSet`: the bounded realization `{Z ∈ M₃(ℂ) | 1 - Zᴴ Z > 0}` of the Hermitian
  symmetric domain `𝓗₃` of `SU(3,3)`, as a subset of `ℂ⁹`;
* `g32m_Domain`: its interior, an open subset of `ℂ⁹`, which carries Mathlib's charted-space and
  analytic-manifold structure;
* `g32m_UniversalFamily`: the named premise holding the universal fibres over `𝓗₃` and Landherr
  coverage;
* `g32m_StageFields`: the fields of `G32TransferDatum` that stages 2–6 still supply, over this
  base;
* `g32m_transferFields`: the transfer datum with `M`, `univ` and `cover` taken from stage 1.

Nothing here asserts Theorem A, and no field states it.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open scoped CategoryTheory.MonObj Manifold ContDiff ComplexOrder Matrix
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.WeilPower
open HodgeLean.Foundations.Symplectic HodgeLean.Foundations.HermitianForm HodgeLean.Adapters

namespace HodgeLean.Papers

example : g32m_toMat (fun k => (k : ℂ)) 1 2 = 5 := by
  simp [g32m_toMat, finProdFinEquiv]; norm_num

/-- Membership unfolds to the positivity of `1 - Zᴴ Z`. -/
example (z : Fin 9 → ℂ) (h : (1 - (g32m_toMat z)ᴴ * g32m_toMat z).PosDef) :
    z ∈ g32m_periodSet :=
  h

example : ChartedSpace (Fin 9 → ℂ) g32m_Domain := inferInstance

example : IsManifold 𝓘(ℂ, Fin 9 → ℂ) ω g32m_Domain := inferInstance

example : T2Space g32m_Domain := inferInstance

/-- A universal family gives, for each member `P`, an isogeny target that is again a member. -/
example (F : g32m_UniversalFamily) (P : g32t_Sixfold) (hP : g32t_IsMember P) :
    ∃ Q, g32t_IsMember Q ∧ g32t_KIsog P Q :=
  let ⟨τ, h⟩ := F.cover P hP
  ⟨F.univ τ, F.member τ, h⟩

/-- **The fields of `G32TransferDatum` that stages 2–6 still supply**, over the base `𝓗₃` and the
universal fibres of `F`: the family `S`, `fiber` with its stage-2, stage-3 and stage-5 fields,
dominance (stage 4), Hilbert spreading and isogeny transport. Each field has exactly the type
of the field of `G32TransferDatum` with the same name, with `M := g32m_Domain` and
`univ := F.univ`.
Source: G32 v0.16, Lemma 2.2, Lemma 3.6, Proposition 4.6, Corollary 5.11, Proposition 6.3,
Lemma 7.1; the fields of `G32TransferDatum`. -/
structure g32m_StageFields (F : g32m_UniversalFamily) where
  /-- The index set of the family (the Hurwitz component). -/
  S : Type
  /-- The fibres of the family. -/
  fiber : S → g32t_Sixfold
  /-- Stage 2: each fibre is a polarized sixfold of Weil type for `ℚ(√-3)`. -/
  fiber_polarized : ∀ s, g32t_PolarizedWeil (fiber s)
  /-- Stage 5: each fibre has Hermitian discriminant `[-2]`. -/
  fiber_disc : ∀ s, g32t_disc (fiber_polarized s) = classNegTwo
  /-- Stage 3: the Weil classes of each fibre are algebraic. -/
  fiber_alg : ∀ s, g32t_WeilAlg (fiber s)
  /-- Stage 4: dominance. -/
  dominant : ∃ U : Set g32m_Domain, IsOpen U ∧ U.Nonempty ∧
    ∀ m ∈ U, ∃ s, g32t_KIsog (fiber s) (F.univ m)
  /-- Hilbert spreading. -/
  spread : ∃ C : Set (Set g32m_Domain), C.Countable ∧
    (∀ Z ∈ C, IsClosedAnalytic (Fin 9 → ℂ) Z) ∧ {m | g32t_WeilAlg (F.univ m)} = ⋃₀ C
  /-- Isogeny transport. -/
  transport : ∀ P Q, g32t_KIsog P Q → (g32t_WeilAlg P ↔ g32t_WeilAlg Q)

/-- **The bridge to the transfer layer.** From a universal family `F` and the remaining stage
fields `R`, the transfer datum whose `M` is the period domain `𝓗₃` (with Mathlib's open-subset
manifold structure), whose `univ` is `F.univ` and whose `cover` is `F.cover`. Connectedness of
`𝓗₃` is an instance argument; it is the statement `g32m_domain_connectedSpace`.
Source: G32 v0.16, Subsection 2.1 and Theorem 7.2; the fields of `G32TransferDatum`. -/
def g32m_transferFields (F : g32m_UniversalFamily) [ConnectedSpace g32m_Domain]
    (R : g32m_StageFields F) : G32TransferDatum where
  S := R.S
  fiber := R.fiber
  fiber_polarized := R.fiber_polarized
  fiber_disc := R.fiber_disc
  fiber_alg := R.fiber_alg
  M := g32m_Domain
  univ := F.univ
  dominant := R.dominant
  spread := R.spread
  cover := F.cover
  transport := R.transport

/-- The bridge fills `univ` and `cover` from stage 1 and nothing else. -/
example (F : g32m_UniversalFamily) [ConnectedSpace g32m_Domain] (R : g32m_StageFields F) :
    (g32m_transferFields F R).univ = F.univ ∧ (g32m_transferFields F R).fiber = R.fiber :=
  ⟨rfl, rfl⟩

end HodgeLean.Papers
