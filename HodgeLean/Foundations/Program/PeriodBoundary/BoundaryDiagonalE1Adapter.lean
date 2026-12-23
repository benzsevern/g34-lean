module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryDiagonalMonodromy
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryDiagonalLimit

@[expose] public section

/-! # The diagonal E1 adapter with the actual simultaneous untwist -/
noncomputable section
open Filter Topology
open scoped UpperHalfPlane
namespace HodgeLean.Foundations.Program

/-- The actual simultaneous untwist restricts to E1's untwist, with positive exponential
and the same rational reference fibre. The manuscript's negative exponential uses the
negative of these logarithms under its retained marking.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
theorem boundary_diagonal_untwisted {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) (z₀ z : ℍ)
    (hu : ∀ j, IsNilpotent ((boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap - 1))
    (p : ℤ) :
    boundary_untwisted V (fun _ ↦ z₀) (fun _ ↦ z) p =
      e1_untwisted (boundary_diagonalVHS V hw h0) z₀ z p := by
  unfold boundary_untwisted
  rw [boundary_diagonal_period V hw h0 z₀ z p]
  unfold e1_untwisted e1_twist
  have he : (∑ j, (z : ℂ) •
      (e1_monodromyLog (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap).baseChange ℂ) =
      (z : ℂ) • (e1_N (boundary_diagonalVHS V hw h0) z₀).baseChange ℂ := by
    have hN := congrArg (fun N ↦ (z : ℂ) • N.baseChange ℂ)
      (boundary_diagonal_N V hw h0 z₀ hu)
    have hs : (∑ j, e1_monodromyLog
        (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap).baseChange ℂ =
        ∑ j, (e1_monodromyLog
          (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap).baseChange ℂ :=
      map_sum (Module.End.baseChangeHom ℚ ℂ _) _ _
    have hsmul : (z : ℂ) • (∑ j, (e1_monodromyLog
        (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap).baseChange ℂ) =
        ∑ j, (z : ℂ) • (e1_monodromyLog
          (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap).baseChange ℂ := Finset.smul_sum
    exact (hsmul.symm.trans (congrArg (fun N ↦ (z : ℂ) • N) hs).symm).trans hN.symm
  exact congrArg (fun N ↦ (e1_periodMap (boundary_diagonalVHS V hw h0) z₀ z p).map
    (e1_expNil N)) he

/-- A lattice preserved by all coordinate monodromies is preserved by diagonal transport.
Finite generation and rational spanning are the same properties on the retained fibre.
Source: Schmid, Invent. Math. 22 (1973), §4 (integral local system).
-/
theorem boundary_diagonal_lattice {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) (z₀ : ℍ)
    (Λ : Submodule ℤ (V.L.fiber (boundary_cover n (fun _ ↦ z₀))))
    (hfg : Λ.FG) (hspan : Submodule.span ℚ (Λ : Set (V.L.fiber (boundary_cover n (fun _ ↦ z₀)))) = ⊤)
    (hmap : ∀ j x, x ∈ Λ → boundary_monodromy V (fun _ ↦ z₀) j x ∈ Λ) :
    e1_IsIntegralLattice (e1_T (boundary_diagonalVHS V hw h0) z₀) Λ := by
  refine ⟨hfg, hspan, ?_⟩
  have hp : ∀ l : List (Module.End ℚ (V.L.fiber (boundary_cover n (fun _ ↦ z₀)))),
      (∀ A ∈ l, ∀ x ∈ Λ, A x ∈ Λ) → ∀ x ∈ Λ, l.prod x ∈ Λ := by
    intro l hl x hx
    induction l with
    | nil => exact hx
    | cons A l ih =>
      change A (l.prod x) ∈ Λ
      exact hl A (List.mem_cons_self ..) _
        (ih (fun B hB ↦ hl B (List.mem_cons_of_mem A hB)))
  have ht := boundary_diagonal_T V hw h0 z₀
  intro x hx
  have hm := hp (List.ofFn fun j : Fin n ↦
    (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap) (by
      intro A hA y hy
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
      exact hmap j y hy) x hx
  exact (congrArg (fun T ↦ T x) ht) ▸ hm

/-- B3's frame comparison now follows from the actual simultaneous frame equation;
no separately chosen diagonal filtration is required.
Source: Schmid, Invent. Math. 22 (1973), (4.12); diagonal restriction.
-/
theorem boundary_diagonal_frame_comparison {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) (z₀ : ℍ)
    (hu : ∀ j, IsNilpotent ((boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap - 1))
    {Y : Type*} {r : ℕ} (σ : Fin r → Y → V.L.cFiber (boundary_cover n (fun _ ↦ z₀)))
    (u : ℍ → Y)
    (hframe : ∀ᶠ z in UpperHalfPlane.atImInfty,
      boundary_untwisted V (fun _ ↦ z₀) (fun _ ↦ z) 1 =
        Submodule.span ℂ (Set.range fun i ↦ σ i (u z))) :
    ∀ᶠ z in UpperHalfPlane.atImInfty,
      e1_untwisted (boundary_diagonalVHS V hw h0) z₀ z 1 =
        Submodule.span ℂ (Set.range fun i ↦ σ i (u z)) := by
  filter_upwards [hframe] with z hz
  exact (boundary_diagonal_untwisted V hw h0 z₀ z hu 1).symm.trans hz

end HodgeLean.Foundations.Program
