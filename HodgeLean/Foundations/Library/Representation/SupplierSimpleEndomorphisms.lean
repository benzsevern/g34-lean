module

public import HodgeLean.Foundations.Library.Representation.SupplierLinearBrauer

/-! Endomorphism tools for the elementary-group monomiality argument. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- Categorical morphisms of finite-dimensional representations are linearly equivalent
 to the intertwining maps of their underlying actions.
Source: Mathlib, FDRep.forget₂HomLinearEquiv and Rep.homLinearEquiv. -/
def supplierFDRepHomIntertwining {k G : Type*} [Field k] [Monoid G]
    (V W : FDRep k G) : (V ⟶ W) ≃ₗ[k] Representation.IntertwiningMap V.ρ W.ρ := by
  let F := forget₂ (FDRep k G) (Rep k G)
  exact (FDRep.forget₂HomLinearEquiv V W).symm.trans
    (Rep.homLinearEquiv (F.obj V) (F.obj W))

/-- The intertwining endomorphisms of a simple representation form a line.
Source: Serre, Linear Representations of Finite Groups, §2.2, Schur's lemma;
Mathlib, CategoryTheory.finrank_endomorphism_simple_eq_one. -/
theorem supplier_simple_intertwining_finrank {k G : Type*} [Field k] [IsAlgClosed k]
    [Monoid G] (V : FDRep k G) [Simple V] :
    Module.finrank k (Representation.IntertwiningMap V.ρ V.ρ) = 1 := by
  exact (supplierFDRepHomIntertwining V V).finrank_eq.symm.trans
    (finrank_endomorphism_simple_eq_one k V)

/-- Every intertwining endomorphism of a simple representation is scalar.
Source: Serre, Linear Representations of Finite Groups, §2.2, Schur's lemma. -/
theorem supplier_simple_intertwining_scalar {k G : Type*} [Field k] [IsAlgClosed k]
    [Monoid G] (V : FDRep k G) [Simple V]
    (f : Representation.IntertwiningMap V.ρ V.ρ) :
    ∃ c : k, f = c • Representation.IntertwiningMap.id V.ρ := by
  have hid : Representation.IntertwiningMap.id V.ρ ≠ 0 := by
    intro hz
    have hv (x : V) : x = 0 :=
      congrArg (fun F : Representation.IntertwiningMap V.ρ V.ρ => F x) hz
    let _ : Subsingleton V := ⟨fun x y => (hv x).trans (hv y).symm⟩
    let _ : Subsingleton (Representation.IntertwiningMap V.ρ V.ρ) :=
      ⟨fun F F' => Representation.IntertwiningMap.ext
        (LinearMap.ext fun x => Subsingleton.elim _ _)⟩
    have hd := supplier_simple_intertwining_finrank V
    rw [Module.finrank_zero_of_subsingleton] at hd
    exact Nat.zero_ne_one hd
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hid).mp
    (supplier_simple_intertwining_finrank V) f
  exact ⟨c, hc.symm⟩

/-- A simple representation on which every action is scalar has dimension one.
Source: Serre, Linear Representations of Finite Groups, §2.2, Schur's lemma. -/
theorem supplier_simple_rank_one_of_scalar {k G : Type*} [Field k] [IsAlgClosed k]
    [Monoid G] (V : FDRep k G) [Simple V]
    (hscalar : ∀ g, ∃ c : k, V.ρ g = c • LinearMap.id) :
    Module.finrank k V = 1 := by
  let e : Representation.IntertwiningMap V.ρ V.ρ ≃ₗ[k] Module.End k V :=
    { toFun := Representation.IntertwiningMap.toLinearMap
      invFun := fun f => ⟨f, fun g => by
        obtain ⟨c, hc⟩ := hscalar g
        rw [hc, LinearMap.comp_smul, LinearMap.smul_comp,
          LinearMap.comp_id, LinearMap.id_comp]⟩
      left_inv := fun f => by ext x; rfl
      right_inv := fun f => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hd := e.finrank_eq
  rw [supplier_simple_intertwining_finrank, Module.finrank_linearMap] at hd
  nlinarith

/-- A simple action with commuting action operators has dimension one.
Source: Serre, Linear Representations of Finite Groups, §2.2, Schur's lemma. -/
theorem supplier_simple_rank_one_of_commuting_action {k G : Type*} [Field k] [IsAlgClosed k]
    [Monoid G] (V : FDRep k G) [Simple V]
    (hcomm : ∀ g h : G, Commute (V.ρ g) (V.ρ h)) : Module.finrank k V = 1 := by
  apply supplier_simple_rank_one_of_scalar V
  intro g
  let f : Representation.IntertwiningMap V.ρ V.ρ := ⟨V.ρ g, fun h => (hcomm g h).eq⟩
  obtain ⟨c, hc⟩ := supplier_simple_intertwining_scalar V f
  exact ⟨c, congrArg Representation.IntertwiningMap.toLinearMap hc⟩

/-- A simple representation of a commutative monoid over an algebraically closed field
 has dimension one.
Source: Serre, Linear Representations of Finite Groups, §3.1, Theorem 9;
Schur's lemma applies to each commuting action operator. -/
theorem supplier_simple_rank_one_of_commutative {k G : Type*} [Field k] [IsAlgClosed k]
    [Monoid G] [IsMulCommutative G] (V : FDRep k G) [Simple V] :
    Module.finrank k V = 1 := by
  apply supplier_simple_rank_one_of_commuting_action V
  intro g h
  change V.ρ g * V.ρ h = V.ρ h * V.ρ g
  rw [← map_mul, ← map_mul, mul_comm']

end HodgeLean.Foundations.Program.G34Native
