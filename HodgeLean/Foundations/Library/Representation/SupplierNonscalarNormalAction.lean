module

public import HodgeLean.Foundations.Library.Representation.SupplierNilpotentNormalAbelian
public import HodgeLean.Foundations.Library.Representation.SupplierSimpleEndomorphisms

/-! Selecting a normal subgroup with commuting nonscalar action without faithfulness. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- A higher-dimensional simple nilpotent action has a normal subgroup with commuting
 action operators and at least one nonscalar action operator.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16
(apply the normal-subgroup argument to the image of the action). -/
theorem supplier_nilpotent_nonscalar_normal_action {k G : Type*}
    [Field k] [IsAlgClosed k] [Group G] [Group.IsNilpotent G]
    (V : FDRep k G) [Simple V] (hd : Module.finrank k V ≠ 1) :
    ∃ A : Subgroup G, A.Normal ∧
      (∀ a b : A, Commute (V.ρ (a : G)) (V.ρ (b : G))) ∧
      ∃ a : A, ¬ ∃ c : k, V.ρ (a : G) = c • LinearMap.id := by
  classical
  let q : G →* (Module.End k V)ˣ := Representation.asGroupHom V.ρ
  let Q := q.range
  let f : G →* Q := q.rangeRestrict
  have hf : Function.Surjective f := q.rangeRestrict_surjective
  have hval (g : G) : (((f g : Q) : (Module.End k V)ˣ) : Module.End k V) = V.ρ g :=
    Representation.asGroupHom_apply V.ρ g
  let _ : Group.IsNilpotent Q := Group.nilpotent_of_surjective f hf
  have hQ : ¬ IsMulCommutative Q := by
    intro hc
    let _ : IsMulCommutative Q := hc
    apply hd
    apply supplier_simple_rank_one_of_commuting_action V
    intro g h
    change V.ρ g * V.ρ h = V.ρ h * V.ρ g
    have he := congrArg (fun z : Q => ((z : (Module.End k V)ˣ) : Module.End k V))
      (mul_comm' (f g) (f h))
    simpa only [Subgroup.coe_mul, Units.val_mul, hval] using he
  obtain ⟨B, hBn, hBc, hBnc⟩ := supplier_nilpotent_normal_abelian hQ
  let _ : B.Normal := hBn
  let _ : IsMulCommutative B := hBc
  let A := B.comap f
  have hAc (a b : A) : Commute (V.ρ (a : G)) (V.ρ (b : G)) := by
    let a' : B := ⟨f (a : G), a.property⟩
    let b' : B := ⟨f (b : G), b.property⟩
    have he := congrArg (fun z : B => (((z : Q) : (Module.End k V)ˣ) : Module.End k V))
      (mul_comm' a' b')
    change V.ρ (a : G) * V.ρ (b : G) = V.ρ (b : G) * V.ρ (a : G)
    simpa only [a', b', Subgroup.coe_mul, Units.val_mul, hval] using he
  obtain ⟨b, hb, hbnc⟩ : ∃ b : Q, b ∈ B ∧ b ∉ Subgroup.center Q := by
    by_contra h
    apply hBnc
    intro b hb
    by_contra hc
    exact h ⟨b, hb, hc⟩
  obtain ⟨g, hgb⟩ := hf b
  have hgA : g ∈ A := by change f g ∈ B; rw [hgb]; exact hb
  refine ⟨A, inferInstance, hAc, ⟨g, hgA⟩, ?_⟩
  rintro ⟨c, hc⟩
  change V.ρ g = c • LinearMap.id at hc
  apply hbnc
  apply Subgroup.mem_center_iff.mpr
  intro y
  rw [← hgb]
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul, hval, hc]
  change ((y : (Module.End k V)ˣ) : Module.End k V) ∘ₗ (c • LinearMap.id) =
    (c • LinearMap.id) ∘ₗ ((y : (Module.End k V)ˣ) : Module.End k V)
  rw [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp]

end HodgeLean.Foundations.Program.G34Native
