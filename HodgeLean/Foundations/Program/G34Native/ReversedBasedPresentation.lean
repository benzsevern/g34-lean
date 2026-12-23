module

public import HodgeLean.Foundations.Program.G34Native.NielsenCurveCovers

@[expose] public section

/-! # Reindexing the based sphere presentation -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Reversing the finite index order reverses its list.
Source: Lean `List.finRange_reverse`. -/
theorem based_ofFn_rev {A : Type*} {r : ℕ} (v : Fin r → A) :
    List.ofFn (fun j => v j.rev) = (List.ofFn v).reverse := by
  have h := congrArg (List.map v) (List.finRange_reverse (n := r))
  simpa only [List.finRange, List.map_reverse, List.map_ofFn, Function.comp_def] using h.symm

/-- The reversed-product presentation has exactly the original universal property
with its branch indices reversed.
Source: Hatcher, Algebraic Topology, §1.2; reindexing a group presentation. -/
theorem based_presentation_reverse {A : Type} [Group A] {r : ℕ}
    (γ : Fin r → A) (hp : (List.ofFn γ).prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (γ j) = v j) :
    (List.ofFn (fun j => γ j.rev)).reverse.prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).reverse.prod = 1 →
        ∃! φ : A →* H, ∀ j, φ (γ j.rev) = v j) := by
  constructor
  · rw [based_ofFn_rev, List.reverse_reverse]
    exact hp
  · intro H _ v hv
    obtain ⟨φ, hφ, huniq⟩ := hu H (fun j => v j.rev) (by rw [based_ofFn_rev]; exact hv)
    refine ⟨φ, ?_, ?_⟩
    · intro j
      simpa only [Fin.rev_rev] using hφ j.rev
    · intro ψ hψ
      apply huniq
      intro j
      simpa only [Fin.rev_rev] using hψ j.rev

#print axioms based_ofFn_rev
#print axioms based_presentation_reverse
end HodgeLean.Foundations.Program.G34Native
