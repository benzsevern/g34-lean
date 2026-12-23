module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.Nat.Totient

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.EigenspacePowerSum

/-!
# The dimension of a sum of eigenspaces at distinct primitive powers

For an endomorphism `f` of a finite-dimensional vector space and a primitive `m`-th root `ζ`,
the eigenspaces of `f` at the powers `ζ^t`, `t ∈ (ℤ/m)ˣ`, are independent (distinct
eigenvalues), so the supremum over any set `S` of exponents whose eigenspaces all have
dimension `d` has dimension `|S| · d`. The exponent set that omits one unit has `φ(m) − 1`
elements. Claimed: these two counts, for every field, space, endomorphism and exponent set.
Not claimed: any eigenspace dimension (it is an input).
-/

open Module

/-- Independent submodules: the dimension of a finite supremum is the sum of the dimensions.
Source: Mathlib `Submodule.finrank_sup_add_finrank_inf_eq` and `iSupIndep.disjoint_biSup`. -/
theorem finrank_biSup_of_iSupIndep {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {p : ι → Submodule K V} (hp : iSupIndep p) (s : Finset ι) :
    finrank K ↥(⨆ i ∈ s, p i) = ∑ i ∈ s, finrank K ↥(p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih]
    have hdis : Disjoint (p a) (⨆ i ∈ (s : Set ι), p i) :=
      hp.disjoint_biSup (by simpa using ha)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ i ∈ s, p i)
    rw [show p a ⊓ ⨆ i ∈ s, p i = ⊥ from hdis.eq_bot, finrank_bot, add_zero] at h
    exact h

/-- Eigenspaces at the values of an injective family of scalars, each of dimension `d`: their
supremum has dimension `card ι · d`.
Source: Mathlib `Module.End.eigenspaces_iSupIndep` (eigenspaces at distinct eigenvalues are
independent) and `finrank_biSup_of_iSupIndep`. -/
theorem finrank_iSup_eigenspace_of_injective {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype ι] (f : Module.End K V) (μ : ι → K)
    (hμ : Function.Injective μ) (d : ℕ) (hd : ∀ i, finrank K ↥(f.eigenspace (μ i)) = d) :
    finrank K ↥(⨆ i, f.eigenspace (μ i)) = Fintype.card ι * d := by
  have hind : iSupIndep fun i => f.eigenspace (μ i) :=
    (Module.End.eigenspaces_iSupIndep f).comp hμ
  have hu : (⨆ i ∈ (Finset.univ : Finset ι), f.eigenspace (μ i)) = ⨆ i, f.eigenspace (μ i) :=
    iSup_congr fun i => iSup_pos (Finset.mem_univ i)
  have h := finrank_biSup_of_iSupIndep hind Finset.univ
  rw [hu] at h
  rw [h, Finset.sum_congr rfl fun i _ => hd i, Finset.sum_const, smul_eq_mul, Finset.card_univ]

/-- The powers `ζ^t`, `t ∈ (ℤ/m)ˣ`, of a primitive `m`-th root are pairwise distinct.
Source: Mathlib `IsPrimitiveRoot.pow_inj` and `ZMod.val_lt`. -/
theorem pow_unit_val_injective {K : Type*} [Field K] {m : ℕ} [NeZero m] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) :
    Function.Injective fun t : (ZMod m)ˣ => ζ ^ (t : ZMod m).val := by
  intro a b hab
  exact Units.ext (ZMod.val_injective m (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hab))

/-- **The eigenspace count.** For a primitive `m`-th root `ζ` and any set of exponents `p ⊆ (ℤ/m)ˣ`
at which `f` has eigenspaces of dimension `d`, the supremum of these eigenspaces has dimension
`|p| · d`. Source: G34 v1.5, §4.2, Proposition 4.6, Spaces, classes and degrees (`Z_i` has degree
`(φ(m_i) − 1) h_i`, the eigenspaces `V_{i,t}` each of dimension `h_i`), TeX line 288 of
weil-qsqrt3-v1.5.tex (checked against source); Mathlib `Module.End.eigenspaces_iSupIndep`. -/
theorem finrank_iSup_eigenspace_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) {m : ℕ} [NeZero m] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (p : (ZMod m)ˣ → Prop) [Fintype {t // p t}] (d : ℕ)
    (hd : ∀ t : {t // p t}, finrank K ↥(f.eigenspace (ζ ^ (t.val : ZMod m).val)) = d) :
    finrank K ↥(⨆ t : {t // p t}, f.eigenspace (ζ ^ (t.val : ZMod m).val)) =
      Fintype.card {t // p t} * d :=
  finrank_iSup_eigenspace_of_injective f (fun t : {t // p t} => ζ ^ (t.val : ZMod m).val)
    ((pow_unit_val_injective hζ).comp Subtype.val_injective) d hd

/-- The units of `ℤ/m` other than one fixed unit number `φ(m) − 1`.
Source: Mathlib `ZMod.card_units_eq_totient`, `Fintype.card_subtype_compl` and
`Fintype.card_subtype_eq`. -/
theorem card_units_ne {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) :
    Fintype.card {t : (ZMod m)ˣ // (t : ZMod m) ≠ (u : ZMod m)} = m.totient - 1 := by
  classical
  have h : ∀ t : (ZMod m)ˣ, (t : ZMod m) ≠ (u : ZMod m) ↔ ¬ t = u := fun t =>
    not_congr Units.ext_iff.symm
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h), Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, ZMod.card_units_eq_totient]

/-- The same count for an omitted value given as an element of `ℤ/m` that is a unit.
Source: `card_units_ne`. -/
theorem card_units_ne_of_isUnit {m : ℕ} [NeZero m] (c : ZMod m) (hc : IsUnit c)
    [Fintype {t : (ZMod m)ˣ // (t : ZMod m) ≠ c}] :
    Fintype.card {t : (ZMod m)ˣ // (t : ZMod m) ≠ c} = m.totient - 1 := by
  obtain ⟨u, rfl⟩ := hc
  convert card_units_ne u

/-- The eigenspace count at the exponent set omitting one unit: dimension `(φ(m) − 1) · d`.
Source: `finrank_iSup_eigenspace_pow` and `card_units_ne`. -/
theorem finrank_iSup_eigenspace_pow_ne {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) {m : ℕ} [NeZero m] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (u : (ZMod m)ˣ) (d : ℕ)
    (hd : ∀ t : (ZMod m)ˣ, finrank K ↥(f.eigenspace (ζ ^ (t : ZMod m).val)) = d) :
    finrank K ↥(⨆ t : {t : (ZMod m)ˣ // (t : ZMod m) ≠ (u : ZMod m)},
        f.eigenspace (ζ ^ (t.val : ZMod m).val)) = (m.totient - 1) * d := by
  classical
  rw [finrank_iSup_eigenspace_pow f hζ _ d (fun t => hd t.val), card_units_ne]

/-- The same count over all units: dimension `φ(m) · d`.
Source: `finrank_iSup_eigenspace_of_injective` and `ZMod.card_units_eq_totient`. -/
theorem finrank_iSup_eigenspace_pow_units {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) {m : ℕ} [NeZero m] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (d : ℕ)
    (hd : ∀ t : (ZMod m)ˣ, finrank K ↥(f.eigenspace (ζ ^ (t : ZMod m).val)) = d) :
    finrank K ↥(⨆ t : (ZMod m)ˣ, f.eigenspace (ζ ^ (t : ZMod m).val)) = m.totient * d := by
  rw [finrank_iSup_eigenspace_of_injective f _ (pow_unit_val_injective hζ) d hd,
    ZMod.card_units_eq_totient]

#print axioms finrank_biSup_of_iSupIndep
#print axioms finrank_iSup_eigenspace_of_injective
#print axioms pow_unit_val_injective
#print axioms finrank_iSup_eigenspace_pow
#print axioms card_units_ne
#print axioms card_units_ne_of_isUnit
#print axioms finrank_iSup_eigenspace_pow_ne
#print axioms finrank_iSup_eigenspace_pow_units

end HodgeLean.Foundations.EigenspacePowerSum
