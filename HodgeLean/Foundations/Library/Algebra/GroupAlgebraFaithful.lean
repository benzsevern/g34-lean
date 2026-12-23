module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Maschke

public section

/-!
# the irreducible complex representations separate `ℚ[G]`

PAPER: weil-qsqrt3-v1.5.tex §4, def:pt l.187-190 and the proof of lem:weiltype l.202 (the
σ-multiplicity `Hom_{K[G]}(V_σ, H_1)` is read off one rank-one idempotent of `ℚ[G]`). The
faithfulness of `ℚ[G]` on the sum of its irreducible complex representations, used to test
identities in `ℚ[G]` one irreducible representation at a time.

Route: the image `y` of `x` in `ℂ[G]` acts by zero on every simple left ideal `S` of `ℂ[G]`
(`S` is an irreducible representation through `Representation.ofModule'`), the simple left ideals
span `ℂ[G]` (Maschke: `ℂ[G]` is semisimple), so `y = y · 1 = 0`, and `x = 0` coefficientwise.
-/

namespace HodgeLean.Foundations.Library.GroupAlgebraFaithful

/-- The action of `g` through `Representation.ofModule'` is the action of
`MonoidAlgebra.of k G g`. -/
theorem ofModule'_apply {k G M : Type} [CommSemiring k] [Monoid G] [AddCommMonoid M] [Module k M]
    [Module (MonoidAlgebra k G) M] [IsScalarTower k (MonoidAlgebra k G) M] (g : G) (m : M) :
    Representation.ofModule' (k := k) (G := G) M g m = MonoidAlgebra.of k G g • m := by
  rw [Representation.ofModule', MonoidAlgebra.lift_symm_apply, Algebra.lsmul_apply,
    MonoidAlgebra.of_apply]

/-- A simple `k[G]`-module with a compatible `k`-structure is an irreducible representation through
`Representation.ofModule'` (the variant of Mathlib's `isSimpleModule_iff_irreducible_ofModule`
on the module itself rather than on the type synonym `RestrictScalars`).
Source: Mathlib `Subrepresentation.submoduleSubrepresentationOrderIso` (same order isomorphism). -/
theorem isIrreducible_ofModule' {k G M : Type} [Field k] [Monoid G] [AddCommGroup M] [Module k M]
    [Module (MonoidAlgebra k G) M] [IsScalarTower k (MonoidAlgebra k G) M]
    (hM : IsSimpleModule (MonoidAlgebra k G) M) :
    (Representation.ofModule' (k := k) (G := G) M).IsIrreducible := by
  let e : Submodule (MonoidAlgebra k G) M ≃o
      Subrepresentation (Representation.ofModule' (k := k) (G := G) M) :=
    { toFun := fun N ↦ ⟨N.restrictScalars k, fun g ⦃v⦄ hv ↦ by
          rw [ofModule'_apply]
          exact N.smul_mem _ hv⟩
      invFun := fun σ ↦
        { carrier := σ.toSubmodule
          add_mem' := σ.toSubmodule.add_mem
          zero_mem' := σ.toSubmodule.zero_mem
          smul_mem' := fun c m hm ↦ by
            induction c using MonoidAlgebra.induction_linear with
            | zero => rw [zero_smul]; exact σ.toSubmodule.zero_mem
            | add x y hx hy => rw [add_smul]; exact σ.toSubmodule.add_mem hx hy
            | single g a =>
              rw [← mul_one a, ← smul_eq_mul, ← MonoidAlgebra.smul_single, smul_assoc]
              refine σ.toSubmodule.smul_mem a ?_
              have hg := σ.apply_mem_toSubmodule g hm
              rwa [ofModule'_apply, MonoidAlgebra.of_apply] at hg }
      left_inv := fun N ↦ Submodule.ext fun _ ↦ Iff.rfl
      right_inv := fun σ ↦ Subrepresentation.ext (Submodule.ext fun _ ↦ Iff.rfl)
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff.mp ((isSimpleModule_iff _ _).mp hM)

/-- An element `x` of `ℚ[G]` (`G` finite) that acts by zero on every irreducible complex
representation of `G` is zero. Source: Serre, *Linear Representations of Finite Groups*, GTM 42,
Springer (1977), §6.1, Prop. 10 (`ℂ[G] ≅ ∏ End(W_i)` over the irreducible representations `W_i`;
citation not checked against the text); Mathlib `IsSemisimpleModule.sSup_simples_eq_top` and
Maschke's theorem (`Mathlib.RepresentationTheory.Maschke`). -/
theorem MonoidAlgebra.eq_zero_of_forall_irreducible {G : Type} [Group G] [Fintype G]
    (x : MonoidAlgebra ℚ G)
    (h : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ G W), τ.IsIrreducible → ∑ g, ((x.coeff g : ℚ) : ℂ) • τ g = 0) :
    x = 0 := by
  classical
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hsimple : ∀ S : Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G),
      IsSimpleModule (MonoidAlgebra ℂ G) S → ∀ s ∈ S,
        (∑ g, ((x.coeff g : ℚ) : ℂ) • MonoidAlgebra.of ℂ G g) * s = 0 := by
    intro S hS s hs
    have : FiniteDimensional ℂ S :=
      Module.Finite.of_injective (S.subtype.restrictScalars ℂ) Subtype.val_injective
    have h0 := h S (Representation.ofModule' (k := ℂ) (G := G) S) (isIrreducible_ofModule' hS)
    have h2 := LinearMap.congr_fun h0 ⟨s, hs⟩
    rw [LinearMap.sum_apply, LinearMap.zero_apply] at h2
    have h3 := congrArg Subtype.val h2
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at h3
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun g _ ↦ ?_) h3
    rw [LinearMap.smul_apply, ofModule'_apply, Submodule.coe_smul_of_tower, Submodule.coe_smul,
      smul_eq_mul, smul_mul_assoc]
  have hy : (∑ g, ((x.coeff g : ℚ) : ℂ) • MonoidAlgebra.of ℂ G g) = 0 := by
    have htop : (1 : MonoidAlgebra ℂ G) ∈
        ⨆ S : {S : Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G) |
          IsSimpleModule (MonoidAlgebra ℂ G) S}, S.1 := by
      rw [← sSup_eq_iSup',
        IsSemisimpleModule.sSup_simples_eq_top (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G)]
      exact Submodule.mem_top
    have h1 := Submodule.iSup_induction _
      (motive := fun m ↦ (∑ g, ((x.coeff g : ℚ) : ℂ) • MonoidAlgebra.of ℂ G g) * m = 0) htop
      (fun S s hs ↦ hsimple S.1 S.2 s hs) (mul_zero _)
      (fun a b ha hb ↦ by rw [mul_add, ha, hb, add_zero])
    rwa [mul_one] at h1
  have hcoeff : x.coeff = 0 := by
    ext g
    have hg := congrArg (fun z : MonoidAlgebra ℂ G ↦ z.coeff g) hy
    simpa [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply] using hg
  exact MonoidAlgebra.coeffEquiv.injective (hcoeff.trans MonoidAlgebra.coeff_zero.symm)

end HodgeLean.Foundations.Library.GroupAlgebraFaithful
