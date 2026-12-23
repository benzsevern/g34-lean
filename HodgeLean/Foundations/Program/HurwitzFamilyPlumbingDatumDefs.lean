module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyAtlas

/-! The fibre homeomorphisms of a trivialisation over an open set of the base, the plumbing
homeomorphisms `h_t : C c ≃ₜ C t`. -/

public section

noncomputable section

namespace HodgeLean.Foundations.Program.HurwitzFamilyAtlas

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}}

/-- **The fibre of a trivialisation.** For a homeomorphism `Φ : V × C c ≃ₜ π⁻¹(V)` over `V`
(`π (Φ (t, y)) = t`) and `t ∈ V`, the homeomorphism `C c ≃ₜ C t`, `y ↦ e_t⁻¹ (Φ (t, y))`: the
plumbing homeomorphism `h_t` of unit i.3.
Source: Mathlib `Homeomorph`; the trivialisation of unit i.2b. -/
def plumbingFibreMap {V : Set B} {c : B} (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V})
    (hΦπ : ∀ q, π (Φ q).val = q.1.val) (t : V) : C c ≃ₜ C t := by
  let toFibre (y : C c) : {x // π x = t} := ⟨(Φ (t, y)).val, hΦπ (t, y)⟩
  let fromFibre (z : C t) : {x // π x ∈ V} :=
    ⟨(e t z).val, (e t z).property.symm ▸ t.property⟩
  refine
    { toFun := fun y => (e t).symm (toFibre y)
      invFun := fun z => (Φ.symm (fromFibre z)).2
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro y
    have h : fromFibre ((e t).symm (toFibre y)) = Φ (t, y) := by
      apply Subtype.ext
      change (e t ((e t).symm (toFibre y))).val = (toFibre y).val
      exact congrArg (fun x : {x : X // π x = t} => x.val)
        ((e t).apply_symm_apply (toFibre y))
    exact congrArg Prod.snd ((congrArg Φ.symm h).trans (Φ.symm_apply_apply (t, y)))
  · intro z
    let q := Φ.symm (fromFibre z)
    have hΦq : Φ q = fromFibre z := Φ.apply_symm_apply (fromFibre z)
    have hq : q.1 = t := Subtype.ext <| calc
      q.1.val = π (Φ q).val := (hΦπ q).symm
      _ = π (fromFibre z).val := congrArg (fun x => π x.val) hΦq
      _ = t.val := (e t z).property
    have h : toFibre q.2 = e t z := by
      apply Subtype.ext
      change (Φ (t, q.2)).val = (fromFibre z).val
      have hpair : (t, q.2) = q := Prod.ext hq.symm rfl
      exact congrArg (fun x : {x : X // π x ∈ V} => x.val)
        ((congrArg Φ hpair).trans hΦq)
    exact (congrArg (e t).symm h).trans ((e t).symm_apply_apply z)
  · exact (e t).symm.continuous.comp
      ((continuous_subtype_val.comp (Φ.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _)
  · exact continuous_snd.comp (Φ.symm.continuous.comp
      ((continuous_subtype_val.comp (e t).continuous).subtype_mk _))

/-- The characterising property of `plumbingFibreMap`: `e_t (h_t y) = Φ (t, y)` in the total
space. -/
theorem plumbingFibreMap_val {V : Set B} {c : B} (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V})
    (hΦπ : ∀ q, π (Φ q).val = q.1.val) (t : V) (y : C c) :
    (e t (plumbingFibreMap (e := e) Φ hΦπ t y)).val = (Φ (t, y)).val := by
  change (e t ((e t).symm ⟨(Φ (t, y)).val, hΦπ (t, y)⟩)).val = _
  rw [Homeomorph.apply_symm_apply]

/-- The inverse of `plumbingFibreMap` is the second component of `Φ⁻¹`. -/
theorem plumbingFibreMap_symm {V : Set B} {c : B} (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V})
    (hΦπ : ∀ q, π (Φ q).val = q.1.val) (t : V) (z : C t) :
    (plumbingFibreMap (e := e) Φ hΦπ t).symm z =
      (Φ.symm ⟨(e t z).val, by rw [(e t z).property]; exact t.property⟩).2 := by
  unfold plumbingFibreMap
  rfl

/-- `h_t⁻¹ ∘ h_t` is the identity, and `h_t` lands in the fibre over `t` at the point `Φ (t, y)`. -/
example {V : Set B} {c : B} (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V})
    (hΦπ : ∀ q, π (Φ q).val = q.1.val) (t : V) (y : C c) :
    (plumbingFibreMap (e := e) Φ hΦπ t).symm (plumbingFibreMap (e := e) Φ hΦπ t y) = y ∧
      π (e t (plumbingFibreMap (e := e) Φ hΦπ t y)).val = t.val :=
  ⟨Homeomorph.symm_apply_apply _ y, (e t _).property⟩

#print axioms plumbingFibreMap
#print axioms plumbingFibreMap_val
#print axioms plumbingFibreMap_symm

end HodgeLean.Foundations.Program.HurwitzFamilyAtlas
