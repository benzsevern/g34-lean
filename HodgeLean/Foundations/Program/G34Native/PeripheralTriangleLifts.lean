module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBaseCells
public import HodgeLean.Foundations.Program.G34Native.BranchedTriangleCells

@[expose] public section

/-! # Normalized triangles over a peripheral sphere decomposition -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

namespace PeripheralBaseCells
variable {r : ℕ} {b : Fin r → OnePoint ℂ}
  {y : {z : OnePoint ℂ // z ∉ Set.range b}}
  {γ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y}
  (B : PeripheralBaseCells b y γ)

theorem triangle_zero (τ : hg2_Tri Unit r) :
    B.base.tri τ (StdSimplex.single 0) = (y : OnePoint ℂ) := by
  have h := congrArg (fun f : C(unitInterval, OnePoint ℂ) => f 0) (B.base.faces τ).2.2
  rw [(hg5_face_vertex _).1] at h
  rcases τ with ⟨i, u⟩ | ⟨i, u⟩ <;> cases u <;>
    exact h.trans ((B.base.ends _).1.trans B.first_vertex)

theorem triangle_branch (i : Fin r) (u : Unit) :
    B.base.tri (Sum.inl (i, u)) (StdSimplex.single 1) = b i ∧
    B.base.tri (Sum.inr (i, u)) (StdSimplex.single 1) = b i := by
  have he (τ : hg2_Tri Unit r) (hτ : hg2_face2 τ = Sum.inl (i, u)) :
      B.base.tri τ (StdSimplex.single 1) = b i := by
    have h := congrArg (fun f : C(unitInterval, OnePoint ℂ) => f 1)
      (B.base.faces τ).2.2
    rw [(hg5_face_vertex _).2.1, hτ] at h
    cases u
    exact h.trans ((B.base.ends _).2.trans (B.branch_vertex i))
  exact ⟨he _ rfl, he _ rfl⟩

theorem triangle_two (τ : hg2_Tri Unit r) :
    B.base.tri τ (StdSimplex.single 2) = (B.other : OnePoint ℂ) := by
  have h := congrArg (fun f : C(unitInterval, OnePoint ℂ) => f 1) (B.base.faces τ).2.1
  rw [(hg5_face_vertex _).2.2.2.1] at h
  rcases τ with ⟨i, u⟩ | ⟨i, u⟩ <;> cases u <;>
    simpa only [hg2_face1, hg2_tgt, mul_inv_rev, mul_one, inv_one, one_mul] using
      h.trans ((B.base.ends _).2.trans B.other_vertex)

theorem branch_mem_skeleton : Set.range b ⊆ hg8_skel1 B.base := by
  rintro _ ⟨i, rfl⟩
  exact Or.inl ⟨Sum.inr (Sum.inr ⟨i, QuotientGroup.mk (1 : Unit)⟩),
    B.branch_vertex i⟩

end PeripheralBaseCells
end HodgeLean.Foundations.Program.G34Native
