module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyPlumbingDatumDefs
public import HodgeLean.Foundations.Program.RelativeFrameOperatorDefs

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
open Set Manifold
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas

namespace HodgeLean.Foundations.Program.HurwitzFamilyPlumbingAssembly

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ} {f : ∀ b, C b → OnePoint ℂ}
    {σ : X → OnePoint ℂ} {p : E → Fin r → ℂ}

/-- Displacement of each marked branch value. -/
def familyPlumbingShift {m : ℕ} (p : E → Fin r → ℂ) (centre : E)
    (idx : Fin m → Fin r) (u : E) (k : Fin m) : ℂ :=
  p u (idx k) - p centre (idx k)

theorem familyPlumbingShift_apply {m : ℕ} (p : E → Fin r → ℂ) (centre : E)
    (idx : Fin m → Fin r) (u : E) (k : Fin m) :
    familyPlumbingShift p centre idx u k = p u (idx k) - p centre (idx k) := rfl

variable [TopologicalSpace B]

/-- Total-space domain obtained by transporting the reference chart source.
Source: Kodaira, *Complex Manifolds and Deformation of Complex Structures* (1986), §2.1
(family chart domains, citation not checked against the text). -/
def familyPlumbingOuterSource {V : Set B} {c : B}
    (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V}) (chart : OpenPartialHomeomorph (C c) ℂ) :
    Set X :=
  {x | ∃ hx : π x ∈ V, (Φ.symm ⟨x, hx⟩).2 ∈ chart.source}

theorem mem_familyPlumbingOuterSource {V : Set B} {c : B}
    (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V}) (chart : OpenPartialHomeomorph (C c) ℂ)
    (x : X) (hx : π x ∈ V) :
    x ∈ familyPlumbingOuterSource Φ chart ↔ (Φ.symm ⟨x, hx⟩).2 ∈ chart.source :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩

/-- Reference coordinate transported to the total space.
Source: Kodaira, *Complex Manifolds and Deformation of Complex Structures* (1986), §2.1
(family chart coordinates, citation not checked against the text). -/
def familyPlumbingOuterCoordinate {V : Set B} {c : B}
    (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V}) (chart : OpenPartialHomeomorph (C c) ℂ) :
    X → ℂ := fun x ↦ @dite _ (π x ∈ V) (Classical.propDecidable _)
    (fun hx ↦ chart (Φ.symm ⟨x, hx⟩).2) (fun _ ↦ 0)

theorem familyPlumbingOuterCoordinate_apply {V : Set B} {c : B}
    (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V}) (chart : OpenPartialHomeomorph (C c) ℂ)
    (x : X) (hx : π x ∈ V) :
    familyPlumbingOuterCoordinate Φ chart x = chart (Φ.symm ⟨x, hx⟩).2 :=
  dif_pos hx

end HodgeLean.Foundations.Program.HurwitzFamilyPlumbingAssembly
