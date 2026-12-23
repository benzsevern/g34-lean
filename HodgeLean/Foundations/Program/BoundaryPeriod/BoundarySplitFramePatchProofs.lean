module
-- shake: keep-all

public import Mathlib.LinearAlgebra.Prod

public section

namespace HodgeLean.Foundations.Program

theorem boundary_splitFrame_patch_aux {K M X : Type*}
    [Field K] [AddCommGroup M] [Module K M]
    (Eplus Eminus : Submodule K M) (hdisj : Disjoint Eplus Eminus)
    (H L R : X → Submodule K M) (S : Set X)
    (hL : ∀ x ∈ S, L x ≤ Eplus) (hR : ∀ x ∈ S, R x ≤ Eminus)
    (hSplit : Set.EqOn H (fun x ↦ L x ⊔ R x) S) :
    Set.EqOn (fun x ↦ H x ⊓ Eplus) L S ∧
      Set.EqOn (fun x ↦ H x ⊓ Eminus) R S := by
  have leftIntersection (E F P Q : Submodule K M) (hd : Disjoint E F)
      (hp : P ≤ E) (hq : Q ≤ F) : (P ⊔ Q) ⊓ E = P := by
    rw [sup_inf_assoc_of_le Q hp, (hd.symm.mono_left hq).eq_bot, sup_bot_eq]
  constructor
  · intro x hx
    change H x ⊓ Eplus = L x
    rw [hSplit hx]
    exact leftIntersection Eplus Eminus (L x) (R x) hdisj (hL x hx) (hR x hx)
  · intro x hx
    change H x ⊓ Eminus = R x
    have hSup : H x = L x ⊔ R x := hSplit hx
    rw [hSup, sup_comm (L x) (R x)]
    exact leftIntersection Eminus Eplus (R x) (L x) hdisj.symm (hR x hx) (hL x hx)

#print axioms boundary_splitFrame_patch_aux

end HodgeLean.Foundations.Program
