module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedExponentialWinding

@[expose] public section

/-! Endpoint evaluation of winding using literal continuous normalized logarithmic lifts. -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The winding of any loop equals the endpoint difference of every normalized logarithmic lift.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorems 11.30–11.31. -/
theorem normalizedExpWinding_lift
    (γ : Path (normalizedExpCover 0) (normalizedExpCover 0))
    (f : C(unitInterval, ℂ)) (hf : normalizedExpCover ∘ f = γ) :
    ((normalizedExpWindingIso (.of (.mk γ))).toAdd : ℂ) = f 1 - f 0 := by
  have h₀ : normalizedExpCover (f 0) = normalizedExpCover 0 :=
    (congrFun hf 0).trans γ.source
  have h₁ : normalizedExpCover (f 1) = normalizedExpCover 0 :=
    (congrFun hf 1).trans γ.target
  have he : Complex.exp ((2 * Real.pi * Complex.I) * f 1) =
      Complex.exp ((2 * Real.pi * Complex.I) * f 0) := congrArg Subtype.val (h₁.trans h₀.symm)
  obtain ⟨n, hn⟩ := (normalizedExp_eq_iff (f 1) (f 0)).mp he
  let d : AddSubgroup.zmultiples (1 : ℂ) := ⟨(n : ℂ), n, by simp⟩
  have hd := normalizedExpCover_isAddQuotient.fundamentalGroupToMulOpposite_apply_mk_eq
    (e := ⟨f 0, h₀⟩) (γ := γ) (g := Multiplicative.ofAdd d) (Γ := f) hf rfl (by
      change f 1 = (n : ℂ) + f 0
      simpa only [add_comm] using hn)
  have hd' : normalizedExpCover_isAddQuotient.fundamentalGroupEquiv ⟨f 0, h₀⟩
      (.of (.mk γ)) = MulOpposite.op (Multiplicative.ofAdd d) := hd
  have hbase := normalizedExpCover_isAddQuotient.fundamentalGroupEquiv_eq
    (x := normalizedExpCover 0) ⟨0, rfl⟩ ⟨f 0, h₀⟩
  have hw : normalizedExpWindingIso (.of (.mk γ)) = Multiplicative.ofAdd n := by
    simp only [normalizedExpWindingIso, MulEquiv.trans_apply, hbase, hd']
    change Multiplicative.ofAdd (AddSubgroup.zmultiplesEquivInt
      (one_ne_zero : (1 : ℂ) ≠ 0) d) = Multiplicative.ofAdd n
    have hdn : d = ⟨n • (1 : ℂ), n, rfl⟩ := by apply Subtype.ext; simp [d]
    rw [hdn, AddSubgroup.zmultiplesEquivInt_apply_zsmul]
  rw [hw]
  change (n : ℂ) = f 1 - f 0
  linear_combination -hn

#print axioms normalizedExpWinding_lift
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
