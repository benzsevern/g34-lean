module

public import HodgeLean.Foundations.Program.RelativeTorusThetaCoverProofs

/-! # Relative theta cover

Implication from a flat normalized marking to forward and inverse charts for the relative torus cover.
The local coordinate construction is the consumer.
-/

@[expose] public section

noncomputable section

open Manifold
open AlgebraicGeometry.ComplexProjectiveSpace
open scoped BigOperators ContDiff TensorProduct Topology

namespace HodgeLean.Foundations.Program

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type} [TopologicalSpace B] [ChartedSpace E B]

namespace RelativeTorusThetaCover

/-- Restrict the normalized cover to a holomorphic local homeomorphism at a given lift.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §1.1 and §4.2, and the atlas in RelativeTorusTotalSpace. -/
theorem normalized_cover_forward
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    (g : ℕ)
    (fr : ∀ x : B, b2f_Frame E L F g x)
    (U : TopologicalSpace.Opens B)
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (hU : IsSimplyConnected (U : Set B))
    (hFlat : ∀ (b₁ b₂ : U) (v : (Fin g → ℤ) × (Fin g → ℤ)),
        L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (P.marking b₁ v) =
          P.marking b₂ v) :
    letI := b2f_cs hT.holomorphic fr
    ∀ p : U × (Fin g → ℂ),
      ∃ e : OpenPartialHomeomorph (U × (Fin g → ℂ)) (b2_totalSpace L F),
        p ∈ e.source ∧ Set.EqOn e (b2_thetaCover L F U P.coord) e.source ∧
        ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, E × (Fin g → ℂ)) ω e e.source :=
  normalized_cover_forward_aux L F Q hT g fr U P hU hFlat

/-- Read the inverse of a normalized cover restriction in the total-space atlas.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §1.1 and §4.2, and the atlas in RelativeTorusTotalSpace. -/
theorem normalized_cover_inverse
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    (g : ℕ)
    (fr : ∀ x : B, b2f_Frame E L F g x)
    (U : TopologicalSpace.Opens B)
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (hU : IsSimplyConnected (U : Set B))
    (hFlat : ∀ (b₁ b₂ : U) (v : (Fin g → ℤ) × (Fin g → ℤ)),
        L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (P.marking b₁ v) =
          P.marking b₂ v)
    (e : OpenPartialHomeomorph (U × (Fin g → ℂ)) (b2_totalSpace L F))
    (he : Set.EqOn e (b2_thetaCover L F U P.coord) e.source) :
    letI := b2f_cs hT.holomorphic fr
    ContMDiffOn 𝓘(ℂ, E × (Fin g → ℂ)) (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) ω e.symm e.target :=
  normalized_cover_inverse_aux L F Q hT g fr U P hU hFlat e he

end RelativeTorusThetaCover

end HodgeLean.Foundations.Program
