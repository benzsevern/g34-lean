module

public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.WedgeComplementFrame

/-!
# The wedge with the top vector of a subspace

Let `W` be a subspace of a vector space `M` with a basis `e` of `m` vectors, and let
`ω_W = e₁ ∧ ⋯ ∧ e_m ∈ ⋀^m M`. For a subspace `V` and a class `x` in the image of `⋀^n V`:

* if `V ≤ W` and `n ≥ 1`, then `ω_W ∧ x = 0` (`wedge_basis_eq_zero_of_le`): the wedge is a sum
  of wedges of `m + n` vectors of the `m`-dimensional space `W`;
* if `W` and `V` are disjoint, `m + n = dim M` and `x ≠ 0`, then `ω_W ∧ x ≠ 0`
  (`wedge_basis_ne_zero_of_disjoint`): `V` then has dimension `n`, `⋀^n V` is a line spanned by
  the wedge of a basis of `V`, and the determinant of the basis `(e, basis of V)` of `M` takes
  the value `1` on `ω_W ∧ (that wedge)`.

These are the two components of the per-factor pairing of G34 v1.5, Proposition 4.6, Step 3
(`v_{i,t} ∪ Z_i = 0` for `t ≠ t_i`, and `≠ 0` for `t = t_i`), in exterior-algebra form, for any
field. Claimed: the statements of this module for every field, space and pair of subspaces.
-/

open Module

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The wedge of two decomposable vectors is the decomposable vector of the concatenation.
Source: Mathlib `ExteriorAlgebra.ιMulti_mul_ιMulti`. -/
theorem wedge_ιMulti (m n : ℕ) (a : Fin m → M) (b : Fin n → M) :
    exteriorPower.wedge K M m n (exteriorPower.ιMulti K m a) (exteriorPower.ιMulti K n b) =
      exteriorPower.ιMulti K (m + n) (Fin.append a b) := by
  apply Subtype.ext
  change ExteriorAlgebra.ιMulti K m a * ExteriorAlgebra.ιMulti K n b = _
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
  rfl

/-- The vectors of a basis of a subspace span that subspace in the ambient space.
Source: Mathlib `Module.Basis.span_eq`, `Submodule.span_image`. -/
theorem span_range_subtype_basis {ι : Type*} (W : Submodule K M) (e : Module.Basis ι K W) :
    Submodule.span K (Set.range (W.subtype ∘ e)) = W := by
  rw [Set.range_comp, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- A linear map out of `⋀^n M` that vanishes on the wedges of `n` vectors of `V` vanishes on
the image of `⋀^n V`.
Source: Mathlib `exteriorPower.linearMap_ext`, `exteriorPower.map_apply_ιMulti`. -/
theorem map_range_eq_zero {N : Type*} [AddCommGroup N] [Module K N] (n : ℕ)
    (V : Submodule K M) (L : ⋀[K]^n M →ₗ[K] N)
    (h : ∀ c : Fin n → V, L (exteriorPower.ιMulti K n (V.subtype ∘ c)) = 0) (x : ⋀[K]^n M)
    (hx : x ∈ LinearMap.range (exteriorPower.map n V.subtype)) : L x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  have hL : L ∘ₗ exteriorPower.map n V.subtype = 0 := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun c => ?_)
    rw [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
      h c, LinearMap.compAlternatingMap_apply, LinearMap.zero_apply]
  exact LinearMap.congr_fun hL y

/-- **Vanishing component.** If `V ≤ W` and `n ≥ 1`, the wedge of the top vector of a basis of
`W` with any class in the image of `⋀^n V` is zero.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines 306-310:
`v_{i,t} ∪ Z_i = 0` for `t ≠ t_i`); Mathlib `AlternatingMap.map_linearDependent`,
`finrank_span_eq_card`. -/
theorem wedge_basis_eq_zero_of_le {m n : ℕ} (hn : 0 < n) (W : Submodule K M)
    (e : Module.Basis (Fin m) K W) (V : Submodule K M) (hV : V ≤ W) (x : ⋀[K]^n M)
    (hx : x ∈ LinearMap.range (exteriorPower.map n V.subtype)) :
    exteriorPower.wedge K M m n (exteriorPower.ιMulti K m (fun i => (e i : M))) x = 0 := by
  show exteriorPower.wedge K M m n (exteriorPower.ιMulti K m (W.subtype ∘ e)) x = 0
  refine map_range_eq_zero n V _ (fun c => ?_) x hx
  rw [wedge_ιMulti]
  refine AlternatingMap.map_linearDependent _ _ fun hli => ?_
  have hle : Submodule.span K (Set.range (Fin.append (W.subtype ∘ e) (V.subtype ∘ c))) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (e i).2
    | right i =>
      rw [Fin.append_right]
      exact hV (c i).2
  haveI : Module.Finite K W := Module.Finite.of_basis e
  have h1 := finrank_span_eq_card hli
  have h2 := Submodule.finrank_mono hle
  have hWm : finrank K W = m := by rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  rw [Fintype.card_fin] at h1
  omega

/-- **Nonvanishing component.** If `W` and `V` are disjoint and `m + n = dim M`, the wedge of the
top vector of a basis of `W` with any nonzero class in the image of `⋀^n V` is nonzero.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines 306-310: the cup
with `Z_i` is nonzero on the line `det V_{t_i}`); Mathlib `exteriorPower.finrank_eq`,
`Module.Basis.det_self`, `LinearIndependent.sum_type`. -/
theorem wedge_basis_ne_zero_of_disjoint [FiniteDimensional K M] {m n : ℕ}
    (W : Submodule K M) (e : Module.Basis (Fin m) K W) (V : Submodule K M)
    (hdisj : Disjoint W V) (hdim : m + n = finrank K M) (x : ⋀[K]^n M)
    (hx : x ∈ LinearMap.range (exteriorPower.map n V.subtype)) (hx0 : x ≠ 0) :
    exteriorPower.wedge K M m n (exteriorPower.ιMulti K m (fun i => (e i : M))) x ≠ 0 := by
  show exteriorPower.wedge K M m n (exteriorPower.ιMulti K m (W.subtype ∘ e)) x ≠ 0
  have hWm : finrank K W = m := by rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W V
  rw [hdisj.eq_bot, finrank_bot, add_zero, hWm] at hsum
  have hle := Submodule.finrank_le (W ⊔ V)
  rcases Nat.lt_or_ge (finrank K V) n with hlt | hge
  · exfalso
    apply hx0
    have h0 := map_range_eq_zero n V LinearMap.id (fun c => by
      rw [LinearMap.id_apply]
      refine AlternatingMap.map_linearDependent _ _ fun hli => ?_
      have hc := (LinearIndependent.of_comp V.subtype hli).fintype_card_le_finrank
      rw [Fintype.card_fin] at hc
      omega) x hx
    rwa [LinearMap.id_apply] at h0
  · have hVn : finrank K V = n := by omega
    let eV : Module.Basis (Fin n) K V := Module.finBasisOfFinrankEq K V hVn
    let f : Fin (m + n) → M := Fin.append (W.subtype ∘ e) (V.subtype ∘ eV)
    have hf : LinearIndependent K f := by
      have h1 : LinearIndependent K (W.subtype ∘ e) :=
        e.linearIndependent.map' W.subtype W.ker_subtype
      have h2 : LinearIndependent K (V.subtype ∘ eV) :=
        eV.linearIndependent.map' V.subtype V.ker_subtype
      have hd : Disjoint (Submodule.span K (Set.range (W.subtype ∘ e)))
          (Submodule.span K (Set.range (V.subtype ∘ eV))) := by
        rw [span_range_subtype_basis W e, span_range_subtype_basis V eV]
        exact hdisj
      have hs := (h1.sum_type h2 hd).comp _ finSumFinEquiv.symm.injective
      have heq : f = Sum.elim (W.subtype ∘ e) (V.subtype ∘ eV) ∘ finSumFinEquiv.symm := by
        funext i
        induction i using Fin.addCases with
        | left i =>
          simp only [f, Fin.append_left, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
            Sum.elim_inl]
        | right i =>
          simp only [f, Fin.append_right, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd,
            Sum.elim_inr]
      rw [heq]
      exact hs
    let B : Module.Basis (Fin (m + n)) K M :=
      basisOfLinearIndependentOfCardEqFinrank' f hf (by rw [Fintype.card_fin, hdim])
    let φ : ⋀[K]^(m + n) M →ₗ[K] K := exteriorPower.alternatingMapLinearEquiv B.det
    let ψ : ⋀[K]^n V →ₗ[K] K :=
      φ ∘ₗ exteriorPower.wedge K M m n (exteriorPower.ιMulti K m (W.subtype ∘ e)) ∘ₗ
        exteriorPower.map n V.subtype
    have hψ : ψ (exteriorPower.ιMulti K n eV) = 1 := by
      have hB : (B : Fin (m + n) → M) = f := coe_basisOfLinearIndependentOfCardEqFinrank' f hf _
      have hdet := B.det_self
      rw [hB] at hdet
      change φ (exteriorPower.wedge K M m n (exteriorPower.ιMulti K m (W.subtype ∘ e))
        (exteriorPower.map n V.subtype (exteriorPower.ιMulti K n eV))) = 1
      rw [exteriorPower.map_apply_ιMulti, wedge_ιMulti]
      exact (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _).trans hdet
    have hne : exteriorPower.ιMulti K n eV ≠ 0 := by
      intro h
      rw [h, map_zero] at hψ
      exact zero_ne_one hψ
    have h1 : finrank K (⋀[K]^n V) = 1 := by
      rw [exteriorPower.finrank_eq, hVn, Nat.choose_self]
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).mp h1 y
    intro hzero
    have hψy : ψ y = 0 := by
      change φ (exteriorPower.wedge K M m n (exteriorPower.ιMulti K m (W.subtype ∘ e))
        (exteriorPower.map n V.subtype y)) = 0
      rw [hzero, map_zero]
    rw [← hc, map_smul, hψ, smul_eq_mul, mul_one] at hψy
    apply hx0
    rw [← hc, hψy, zero_smul, map_zero]

/-- For a subspace `V` of dimension `n`, the image of `⋀^n V` in `⋀^n M` is not zero.
Source: Mathlib `exteriorPower.finrank_eq`, `exteriorPower.map_injective_field`. -/
theorem range_map_ne_bot [FiniteDimensional K M] {n : ℕ} (V : Submodule K M)
    (hV : finrank K V = n) : LinearMap.range (exteriorPower.map n V.subtype) ≠ ⊥ := by
  have h1 : finrank K (⋀[K]^n V) = 1 := by
    rw [exteriorPower.finrank_eq, hV, Nat.choose_self]
  have hy : ∃ y : ⋀[K]^n V, y ≠ 0 := by
    by_contra h
    push_neg at h
    haveI : Subsingleton (⋀[K]^n V) := ⟨fun a b => by rw [h a, h b]⟩
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  obtain ⟨y, hy⟩ := hy
  refine (Submodule.ne_bot_iff _).2 ⟨exteriorPower.map n V.subtype y, ⟨y, rfl⟩, fun h => hy ?_⟩
  exact exteriorPower.map_injective_field V.injective_subtype (h.trans (map_zero _).symm)

#print axioms wedge_ιMulti
#print axioms span_range_subtype_basis
#print axioms map_range_eq_zero
#print axioms wedge_basis_eq_zero_of_le
#print axioms wedge_basis_ne_zero_of_disjoint
#print axioms range_map_ne_bot

end HodgeLean.Foundations.WedgeComplementFrame
