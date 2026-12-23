module
-- shake: keep-all

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundarySplitFramePatch

@[expose] public section

namespace HodgeLean.Foundations.Program

theorem boundary_retained_range_of_split_aux {K M V : Type*}
    [Field K] [AddCommGroup M] [Module K M] [AddCommGroup V] [Module K V]
    (Eplus Eminus : Submodule K M) (mark : V ≃ₗ[K] Eplus)
    (H R : Submodule K M) (P L : Submodule K V)
    (hdisj : Disjoint Eplus Eminus) (hR : R ≤ Eminus)
    (hSplit : H = L.map (Eplus.subtype ∘ₗ mark.toLinearMap) ⊔ R)
    (hMark : P.map (Eplus.subtype ∘ₗ mark.toLinearMap) = H ⊓ Eplus) :
    P = L := by
  let i : V →ₗ[K] M := Eplus.subtype ∘ₗ mark.toLinearMap
  have hL : L.map i ≤ Eplus := by
    rintro _ ⟨v, _, rfl⟩
    exact (mark v).property
  have hIntersection : H ⊓ Eplus = L.map i :=
    (boundary_splitFrame_patch Eplus Eminus hdisj
      (fun _ : Unit ↦ H) (fun _ ↦ L.map i) (fun _ ↦ R) Set.univ
      (fun _ _ ↦ hL) (fun _ _ ↦ hR) (fun _ _ ↦ hSplit)).1
      (Set.mem_univ ())
  have hi : Function.Injective i := Eplus.subtype_injective.comp mark.injective
  exact Submodule.map_injective_of_injective hi (hMark.trans hIntersection)

#print axioms boundary_retained_range_of_split_aux

end HodgeLean.Foundations.Program
