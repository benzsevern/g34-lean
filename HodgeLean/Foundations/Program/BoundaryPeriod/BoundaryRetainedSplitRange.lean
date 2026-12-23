module
-- shake: keep-all

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryRetainedSplitRangeProofs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Implication from a split-frame equality and a comparison in the same marking
to the retained coordinate range. -/

@[expose] public section

namespace HodgeLean.Foundations.Program

/-- Recover the retained left range by comparing the two planes in the same marked summand.
Source: G34 v1.5, Lemmas 8.1–8.3 and proof of Proposition 8.5; the linear-algebra
step uses `boundary_splitFrame_patch` and `Submodule.map_injective_of_injective`. -/
theorem boundary_retained_range_of_split {K M V : Type*}
    [Field K] [AddCommGroup M] [Module K M] [AddCommGroup V] [Module K V]
    (Eplus Eminus : Submodule K M) (mark : V ≃ₗ[K] Eplus)
    (H R : Submodule K M) (P L : Submodule K V)
    (hdisj : Disjoint Eplus Eminus) (hR : R ≤ Eminus)
    (hSplit : H = L.map (Eplus.subtype ∘ₗ mark.toLinearMap) ⊔ R)
    (hMark : P.map (Eplus.subtype ∘ₗ mark.toLinearMap) = H ⊓ Eplus) :
    P = L :=
  boundary_retained_range_of_split_aux Eplus Eminus mark H R P L hdisj hR hSplit hMark

example {K M V : Type*}
    [Field K] [AddCommGroup M] [Module K M] [AddCommGroup V] [Module K V]
    (Eplus Eminus : Submodule K M) (mark : V ≃ₗ[K] Eplus)
    (H R : Submodule K M) (P L : Submodule K V)
    (hdisj : Disjoint Eplus Eminus) (hR : R ≤ Eminus)
    (hSplit : H = L.map (Eplus.subtype ∘ₗ mark.toLinearMap) ⊔ R)
    (hMark : P.map (Eplus.subtype ∘ₗ mark.toLinearMap) = H ⊓ Eplus) :
    P = L :=
  boundary_retained_range_of_split Eplus Eminus mark H R P L hdisj hR hSplit hMark

private abbrev Row := ℚ × ℚ

private def sampleFrame (slope : ℚ) : ℚ →ₗ[ℚ] Row :=
  ((-1 : ℚ) • LinearMap.id).prod (slope • LinearMap.id)

-- Recover the column (3, -6) from the ambient split and separately from the signed frame.
example :
    let i := LinearMap.inl ℚ Row ℚ
    let R := LinearMap.range (LinearMap.inr ℚ Row ℚ)
    let H := (LinearMap.graph ((-2 : ℚ) • LinearMap.id)).map i ⊔ R
    let P := (H ⊓ LinearMap.range i).comap i
    ((3, -6) : Row) ∈ P ∧ ((3, -6) : Row) ∈ LinearMap.range (sampleFrame 2) ∧
      ((3, 6) : Row) ∉ P ∧ ((3, 6) : Row) ∉ LinearMap.range (sampleFrame 2) := by
  dsimp only
  let i := LinearMap.inl ℚ Row ℚ
  let R := LinearMap.range (LinearMap.inr ℚ Row ℚ)
  let G := LinearMap.graph ((-2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
  have hg : ((3, -6) : Row) ∈ G := by
    apply (LinearMap.mem_graph_iff _ _).mpr
    norm_num [LinearMap.smul_apply, smul_eq_mul]
  refine ⟨⟨Submodule.mem_sup.mpr ⟨i (3, -6), ⟨(3, -6), hg, rfl⟩,
    0, R.zero_mem, add_zero _⟩, ⟨(3, -6), rfl⟩⟩, ?_, ?_, ?_⟩
  · refine ⟨-3, ?_⟩
    change ((-1 : ℚ) * (-3), (2 : ℚ) * (-3)) = (3, -6)
    norm_num
  · intro h
    obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, rfl⟩, heq⟩ := Submodule.mem_sup.mp h.1
    have hproj := congrArg Prod.fst heq
    change p + 0 = (3, 6) at hproj
    rw [add_zero] at hproj
    subst p
    have hwrong := (LinearMap.mem_graph_iff _ _).mp hp
    norm_num [LinearMap.smul_apply, smul_eq_mul] at hwrong
  · rintro ⟨v, hv⟩
    have hh := congrArg Prod.fst hv
    have ht := congrArg Prod.snd hv
    change (-1 : ℚ) * v = 3 at hh
    change (2 : ℚ) * v = 6 at ht
    linarith

end HodgeLean.Foundations.Program
