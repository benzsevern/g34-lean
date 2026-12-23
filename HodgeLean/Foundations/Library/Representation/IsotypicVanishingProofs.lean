module

public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-! # Proof obligations for `IsotypicVanishing`

One target per statement of the specification `IsotypicVanishing`: Maschke's theorem as a
supremum of irreducible subrepresentations, the transfer of a vanishing group-ring element along
a nonzero intertwining map out of an irreducible representation, Schur's lemma for a central
element, and the vanishing of a group-ring element on the part cut out by a group-ring element
that kills every irreducible representation not mapping to two given ones. Mathlib only; no
geometry.
-/

noncomputable section

namespace HodgeLean.Foundations.Representation.IsotypicVanishing

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]

open scoped MonoidAlgebra

/-- Membership in a subrepresentation is membership in its underlying submodule. -/
theorem mem_subrepresentation_iff {ρ : Representation k G V} (W : Subrepresentation ρ) (v : V) :
    v ∈ W ↔ v ∈ W.toSubmodule :=
  Iff.rfl

/-- The order on subrepresentations is the order on underlying submodules. -/
theorem subrepresentation_le_iff {ρ : Representation k G V} (W W' : Subrepresentation ρ) :
    W ≤ W' ↔ W.toSubmodule ≤ W'.toSubmodule :=
  Iff.rfl

/-- The subrepresentations of `W.toRepresentation` are the subrepresentations of `ρ` below `W`. -/
def subrepresentationIicOrderIso (ρ : Representation k G V) (W : Subrepresentation ρ) :
    Subrepresentation W.toRepresentation ≃o Set.Iic W where
  toFun U := ⟨⟨U.toSubmodule.map W.toSubmodule.subtype, by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨W.toRepresentation g x, U.apply_mem_toSubmodule g hx, rfl⟩⟩, by
      refine (subrepresentation_le_iff _ _).2 fun v hv => ?_
      obtain ⟨x, -, rfl⟩ := Submodule.mem_map.1 hv
      exact x.2⟩
  invFun U := ⟨U.1.toSubmodule.comap W.toSubmodule.subtype, fun g _ hv =>
      U.1.apply_mem_toSubmodule g hv⟩
  left_inv U :=
    Subrepresentation.ext (Submodule.comap_map_eq_of_injective W.toSubmodule.injective_subtype _)
  right_inv U := Subtype.ext (Subrepresentation.ext (by
      change Submodule.map W.toSubmodule.subtype
        (Submodule.comap W.toSubmodule.subtype U.1.toSubmodule) = U.1.toSubmodule
      rw [Submodule.map_comap_subtype]
      exact inf_eq_right.mpr ((subrepresentation_le_iff _ _).1 U.2)))
  map_rel_iff' {U U'} := by
    change Submodule.map W.toSubmodule.subtype U.toSubmodule ≤
        Submodule.map W.toSubmodule.subtype U'.toSubmodule ↔ U.toSubmodule ≤ U'.toSubmodule
    exact Submodule.map_le_map_iff_of_injective W.toSubmodule.injective_subtype _ _

/-- An atom of the lattice of subrepresentations is an irreducible representation. -/
theorem isIrreducible_of_isAtom {ρ : Representation k G V} {W : Subrepresentation ρ}
    (hW : IsAtom W) : W.toRepresentation.IsIrreducible :=
  (subrepresentationIicOrderIso ρ W).isSimpleOrder_iff.2 (Set.isSimpleOrder_Iic_iff_isAtom.2 hW)

/-- A group-ring element acting on a subrepresentation acts as on the ambient representation. -/
theorem coe_sum_toRepresentation_apply [Fintype G] (ρ : Representation k G V)
    (W : Subrepresentation ρ) (c : G → k) (x : W.toSubmodule) :
    (((∑ g, c g • W.toRepresentation g) x : W.toSubmodule) : V) = (∑ g, c g • ρ g) (x : V) := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul]
  rfl

theorem iSup_irreducible_subrepresentations_aux [Fintype G]
    (hG : (Fintype.card G : k) ≠ 0) (ρ : Representation k G V) :
    ⨆ (W : Subrepresentation ρ) (_ : W.toRepresentation.IsIrreducible), W.toSubmodule = ⊤ := by
  have : NeZero (Nat.card G : k) := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  refine eq_top_iff.2 fun v _ => ?_
  have hv : ∀ w : ρ.asModule, w ∈ ⨆ m : {m : Submodule k[G] ρ.asModule // IsSimpleModule k[G] m},
      m.1 := fun w => by
    have htop := IsSemisimpleModule.sSup_simples_eq_top k[G] ρ.asModule
    rw [sSup_eq_iSup'] at htop
    rw [show (⨆ m : {m : Submodule k[G] ρ.asModule // IsSimpleModule k[G] m}, m.1) = ⊤
      from htop]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun w : ρ.asModule => (w : V) ∈
    ⨆ (W : Subrepresentation ρ) (_ : W.toRepresentation.IsIrreducible), W.toSubmodule) (hv v)
    ?_ (Submodule.zero_mem _) (fun _ _ hx hy => Submodule.add_mem _ hx hy)
  intro m w hw
  have hatom : IsAtom (Subrepresentation.ofSubmodule' m.1) :=
    ((Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).symm.isAtom_iff m.1).2
      (isSimpleModule_iff_isAtom.1 m.2)
  exact (le_iSup₂ (f := fun (W : Subrepresentation ρ) (_ : W.toRepresentation.IsIrreducible) =>
    W.toSubmodule) (Subrepresentation.ofSubmodule' m.1) (isIrreducible_of_isAtom hatom)) hw

theorem groupRing_eq_zero_of_intertwiningMap_aux [Fintype G] {W : Type} [AddCommGroup W]
    [Module k W] (τ : Representation k G W) (ρ : Representation k G V) [τ.IsIrreducible]
    (f : Representation.IntertwiningMap τ ρ) (hf : f ≠ 0) (a : G → k)
    (ha : ∑ g, a g • ρ g = 0) :
    ∑ g, a g • τ g = 0 := by
  have hinj : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  refine LinearMap.ext fun w => hinj ?_
  have h := congrArg (fun T : V →ₗ[k] V => T (f w)) ha
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h ⊢
  rw [map_zero, map_sum]
  simp only [map_smul, Representation.IntertwiningMap.isIntertwining]
  exact h

theorem central_scalar_of_irreducible_aux [IsAlgClosed k] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] (c : G) (hc : ∀ g, c * g = g * c) :
    ∃ t : k, ρ c = t • LinearMap.id := by
  let φ : Representation.IntertwiningMap ρ ρ := ⟨ρ c, fun g => by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, hc]⟩
  obtain ⟨t, ht⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 φ
  refine ⟨t, LinearMap.ext fun v => ?_⟩
  have h := congrArg (fun ψ : Representation.IntertwiningMap ρ ρ => ψ v) ht
  simp only [Representation.IntertwiningMap.algebraMap_apply,
    Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.coe_one,
    id_eq] at h
  rw [LinearMap.smul_apply, LinearMap.id_apply]
  exact h.symm

theorem groupRing_comp_eq_zero_of_kills_other_aux [Fintype G] {M W W' : Type}
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (σ : Representation ℂ G M) (ρ : Representation ℂ G W) (ρ' : Representation ℂ G W')
    (e a : G → ℂ)
    (he : ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (τ : Representation ℂ G U), τ.IsIrreducible →
        (∀ f : Representation.IntertwiningMap τ ρ, f = 0) →
        (∀ f : Representation.IntertwiningMap τ ρ', f = 0) →
        ∑ g, e g • τ g = 0)
    (ha : ∑ g, a g • ρ g = 0) (ha' : ∑ g, a g • ρ' g = 0) :
    (∑ g, e g • σ g) ∘ₗ (∑ g, a g • σ g) = 0 := by
  have hsum := iSup_irreducible_subrepresentations_aux (k := ℂ)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) σ
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← hsum]
  refine iSup₂_le fun S hS => ?_
  have := hS
  intro v hv
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  have hA : (∑ g, a g • σ g) v = ((∑ g, a g • S.toRepresentation g) ⟨v, hv⟩ : S.toSubmodule) :=
    (coe_sum_toRepresentation_apply σ S a ⟨v, hv⟩).symm
  by_cases h1 : ∃ f : Representation.IntertwiningMap S.toRepresentation ρ, f ≠ 0
  · obtain ⟨f, hf⟩ := h1
    rw [hA, groupRing_eq_zero_of_intertwiningMap_aux S.toRepresentation ρ f hf a ha]
    simp
  by_cases h2 : ∃ f : Representation.IntertwiningMap S.toRepresentation ρ', f ≠ 0
  · obtain ⟨f, hf⟩ := h2
    rw [hA, groupRing_eq_zero_of_intertwiningMap_aux S.toRepresentation ρ' f hf a ha']
    simp
  push Not at h1 h2
  rw [hA, ← coe_sum_toRepresentation_apply σ S e,
    he S.toSubmodule S.toRepresentation hS h1 h2]
  simp

end HodgeLean.Foundations.Representation.IsotypicVanishing
