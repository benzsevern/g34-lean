module

public import HodgeLean.Foundations.AnalyticGermRemmertStein
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryCommonFrames

@[expose] public section


/-!
# Joint extension of bounded compact-dual chart coordinates

This uses the existing several-variable hypersurface extension theorem.
The remaining geometric issue for B1 is to put the actual untwist in a
single bounded chart; that bound is not asserted here.
-/

noncomputable section
open Filter Topology

namespace HodgeLean.Foundations.Program

/-- Bounded matrix coefficients extend jointly across an analytic divisor,
with the same bounds and with uniqueness on the whole open set.
Source: Gunning--Rossi, Analytic Functions of Several Complex Variables,
III.C, Riemann extension theorem; Schmid, Invent. Math. 22 (1973),
(8.34)--(8.35), p. 291, for its role in compact-dual coordinates. -/
theorem boundary_bounded_chart_extension (d r s : ℕ)
    (U : Set (Fin (d + 1) → ℂ)) (hU : IsOpen U)
    (δ : (Fin (d + 1) → ℂ) → ℂ) (hδ : AnalyticOnNhd ℂ δ U)
    (hnz : ∀ x ∈ U, ¬ (δ =ᶠ[𝓝 x] fun _ ↦ 0))
    (f : (Fin (d + 1) → ℂ) → Matrix (Fin s) (Fin r) ℂ)
    (hf : ∀ k i, AnalyticOnNhd ℂ (fun u ↦ f u k i) (U \ {u | δ u = 0}))
    (C : Matrix (Fin s) (Fin r) ℝ)
    (hb : ∀ k i, ∀ u ∈ U \ {u | δ u = 0}, ‖f u k i‖ ≤ C k i) :
    ∃ G : (Fin (d + 1) → ℂ) → Matrix (Fin s) (Fin r) ℂ,
      (∀ k i, AnalyticOnNhd ℂ (fun u ↦ G u k i) U) ∧
      Set.EqOn G f (U \ {u | δ u = 0}) ∧
      (∀ k i, ∀ u ∈ U, ‖G u k i‖ ≤ C k i) ∧
      ∀ G' : (Fin (d + 1) → ℂ) → Matrix (Fin s) (Fin r) ℂ,
        (∀ k i, ContinuousOn (fun u ↦ G' u k i) U) →
        Set.EqOn G' f (U \ {u | δ u = 0}) → Set.EqOn G' G U := by
  classical
  have h := fun k i ↦ HodgeLean.Foundations.adim8_hypersurface_extension d U hU δ
    (fun u ↦ f u k i) hδ hnz (hf k i) (C k i) (hb k i)
  choose G hG heq hbound huniq using h
  refine ⟨fun u k i ↦ G k i u, hG, ?_, hbound, ?_⟩
  · intro u hu
    funext k i
    exact heq k i hu
  · intro G' hG' heq' u hu
    funext k i
    exact huniq k i (fun u ↦ G' u k i) (hG' k i)
      (fun u hu ↦ congrFun (congrFun (heq' hu) k) i) hu

/-- The graph frame of a compact-dual matrix chart. Its first coordinates
are the fixed standard basis, so its rank cannot drop at the boundary.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5. -/
def boundary_graphFrame {r s : ℕ} (A : Matrix (Fin s) (Fin r) ℂ)
    (i : Fin r) : Fin r ⊕ Fin s → ℂ :=
  Sum.elim (Pi.single i 1) (fun k ↦ A k i)

/-- Graph frames remain independent for every extended chart value.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5. -/
theorem boundary_graphFrame_independent {r s : ℕ} (A : Matrix (Fin s) (Fin r) ℂ) :
    LinearIndependent ℂ (boundary_graphFrame A) := by
  let p : (Fin r ⊕ Fin s → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    LinearMap.pi fun j ↦ LinearMap.proj (Sum.inl j)
  apply LinearIndependent.of_comp p
  change LinearIndependent ℂ (fun i ↦ Pi.single i (1 : ℂ))
  have heq : (fun i : Fin r ↦ Pi.single i (1 : ℂ)) = Pi.basisFun ℂ (Fin r) := by
    funext i
    exact (Pi.basisFun_apply ℂ (Fin r) i).symm
  rw [heq]
  exact (Pi.basisFun ℂ (Fin r)).linearIndependent

/-- B2: the extended graph has the original frame rank.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5. -/
theorem boundary_graphFrame_finrank {r s : ℕ} (A : Matrix (Fin s) (Fin r) ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (boundary_graphFrame A))) = r :=
  boundary_frame_finrank (boundary_graphFrame_independent A)

/-- The jointly extended compact-dual chart supplies a holomorphic frame
with unchanged rank, including at all points of the missing divisor.
Source: Gunning--Rossi, Analytic Functions of Several Complex Variables,
III.C; Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5. -/
theorem boundary_bounded_chart_frame_extension (d r s : ℕ)
    (U : Set (Fin (d + 1) → ℂ)) (hU : IsOpen U)
    (δ : (Fin (d + 1) → ℂ) → ℂ) (hδ : AnalyticOnNhd ℂ δ U)
    (hnz : ∀ x ∈ U, ¬ (δ =ᶠ[𝓝 x] fun _ ↦ 0))
    (f : (Fin (d + 1) → ℂ) → Matrix (Fin s) (Fin r) ℂ)
    (hf : ∀ k i, AnalyticOnNhd ℂ (fun u ↦ f u k i) (U \ {u | δ u = 0}))
    (C : Matrix (Fin s) (Fin r) ℝ)
    (hb : ∀ k i, ∀ u ∈ U \ {u | δ u = 0}, ‖f u k i‖ ≤ C k i) :
    ∃ σ : Fin r → (Fin (d + 1) → ℂ) → (Fin r ⊕ Fin s → ℂ),
      (∀ i, AnalyticOnNhd ℂ (σ i) U) ∧
      (∀ u, LinearIndependent ℂ (fun i ↦ σ i u)) ∧
      (∀ u ∈ U \ {u | δ u = 0}, ∀ i, σ i u = boundary_graphFrame (f u) i) := by
  obtain ⟨G, hG, heq, -, -⟩ :=
    boundary_bounded_chart_extension d r s U hU δ hδ hnz f hf C hb
  refine ⟨fun i u ↦ boundary_graphFrame (G u) i, ?_, ?_, ?_⟩
  · intro i
    apply AnalyticOnNhd.pi
    rintro (j | k)
    · exact analyticOnNhd_const
    · exact hG k i
  · intro u
    exact boundary_graphFrame_independent (G u)
  · intro u hu i
    exact congrArg (fun A ↦ boundary_graphFrame A i) (heq hu)

end HodgeLean.Foundations.Program
