module

public import HodgeLean.Foundations.Program.CyclotomicWeilDefs
public import HodgeLean.Foundations.Program.CyclotomicWeilLinear
public import HodgeLean.Foundations.Program.PrymSelectedRealizationCyclotomicInterfaces

@[expose] public section

/-! # Cyclotomic coordinates from an operator killed by `Φ_m`, and Galois twists

Two generic facts about the free cyclotomic coordinates of `CyclotomicWeilDefs`.

1. **Existence** (`cyc_exists_coords_of_cyclotomic`). Let `T` be a `ℚ`-linear endomorphism of a
   finite-dimensional `ℚ`-space `V` with `Φ_m(T) = 0` and `dim_ℚ V = φ(m) · n`. Then `V` carries
   coordinates `e : V ≃ₗ[ℚ] (Fin n → ℚ(ζ_m))` in which the chosen primitive root `ζ_m` acts as
   `T`. Route: `g32y_cyclotomic_action` gives the `ℚ`-algebra map `ρ : ℚ(ζ_m) → End V` with
   `ρ ζ_m = T`, `g32y_cyclotomic_coordinates` gives coordinates of some rank `h` in which every
   `a` acts as `ρ a`, and the tower law with `cyc_finrank_field` gives `h = n`.
2. **Galois twist** (`cyc_twist`). Composing coordinates with a field automorphism `σ` moves the
   scalar action along `σ` (`cyc_scalar_twist`), permutes the primitive eigenspaces
   (`cyc_eigenspace_twist`) and leaves the rational Weil wedges, the class space and
   `cyc_Algebraic` unchanged (`cyc_wedges_twist`, `cyc_Algebraic_twist_iff`). So a coordinate
   convention that sends `ζ_m` to `T` can be traded for one that sends any primitive power
   `ζ_m^u` to `T` without changing the Weil classes (`cyc_exists_twist_coords`).

Claimed: these statements for every finite-dimensional rational space, operator and `m > 0`.
Not claimed: anything about a specific operator or variety.
-/

noncomputable section
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry ComplexPoint
open HodgeLean.RealDefs

namespace HodgeLean.Foundations

set_option maxHeartbeats 400000 in
/-- **Cyclotomic coordinates.** A rational operator killed by the `m`-th cyclotomic polynomial on a
space of dimension `φ(m) · n` is the action of the chosen primitive root in some free
`ℚ(ζ_m)`-coordinates of rank `n`. Source: S. Lang, *Algebra*, revised 3rd ed. (GTM 211, Springer,
2002), Ch. VI, §3, Theorem 3.1 (irreducibility of `Φ_m` over `ℚ`), and Ch. III, §5 (vector spaces
over a field have bases), citation not checked against the text; the module structure is restriction
of scalars along `ℚ(ζ_m) → End V` (`g32y_cyclotomic_action`, `g32y_cyclotomic_coordinates`), and the
rank is fixed by `cyc_finrank_field`. -/
theorem cyc_exists_coords_of_cyclotomic {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] {m n : ℕ} [NeZero m] (T : Module.End ℚ V)
    (hT : Polynomial.aeval T (Polynomial.cyclotomic m ℚ) = 0)
    (hdim : Module.finrank ℚ V = m.totient * n) :
    ∃ e : V ≃ₗ[ℚ] (Fin n → cyc_Field m),
      cyc_scalar e (IsCyclotomicExtension.zeta m ℚ (cyc_Field m)) = T := by
  obtain ⟨ρ, hρ⟩ := HodgeLean.Foundations.Program.g32y_cyclotomic_action T hT
  obtain ⟨h, e, he⟩ := HodgeLean.Foundations.Program.g32y_cyclotomic_coordinates ρ
  have hh : h * m.totient = m.totient * n := by
    rw [← hdim, e.finrank_eq, Module.finrank_pi_fintype ℚ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, cyc_finrank_field (m := m)]
  have hn : h = n := by
    rw [Nat.mul_comm] at hh
    exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (NeZero.pos m)) hh
  subst hn
  exact ⟨e, (he _).trans hρ⟩

/-- In coordinates where `ζ_m` acts as `T`, every power `ζ_m^k` acts as `T^k`.
Source: `cyc_rep` is a `ℚ`-algebra map. -/
theorem cyc_scalar_zeta_pow {V : Type*} [AddCommGroup V] [Module ℚ V] {m h : ℕ} [NeZero m]
    (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) (T : Module.End ℚ V)
    (he : cyc_scalar e (IsCyclotomicExtension.zeta m ℚ (cyc_Field m)) = T) (k : ℕ) :
    cyc_scalar e (IsCyclotomicExtension.zeta m ℚ (cyc_Field m) ^ k) = T ^ k := by
  change cyc_rep e (IsCyclotomicExtension.zeta m ℚ (cyc_Field m) ^ k) = T ^ k
  rw [map_pow]
  change cyc_scalar e (IsCyclotomicExtension.zeta m ℚ (cyc_Field m)) ^ k = T ^ k
  rw [he]

/-- The coordinates `e` followed by a field automorphism `σ` in every coordinate.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (the spaces `V_t` are indexed by the embeddings
`t` of `F_χ`, line 228); Galois conjugation of coordinates. -/
def cyc_twist {V : Type*} [AddCommGroup V] [Module ℚ V] {m h : ℕ}
    (σ : cyc_Field m ≃ₐ[ℚ] cyc_Field m) (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) :
    V ≃ₗ[ℚ] (Fin h → cyc_Field m) :=
  e.trans (LinearEquiv.piCongrRight fun _ => σ.toLinearEquiv)

/-- The twisted coordinates of `v` are the `σ`-conjugates of its coordinates.
Source: `cyc_twist` unfolded. -/
theorem cyc_twist_apply {V : Type*} [AddCommGroup V] [Module ℚ V] {m h : ℕ}
    (σ : cyc_Field m ≃ₐ[ℚ] cyc_Field m) (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) (v : V)
    (i : Fin h) : cyc_twist σ e v i = σ (e v i) := rfl

/-- Twisting by the identity automorphism leaves the coordinates unchanged. -/
example {V : Type*} [AddCommGroup V] [Module ℚ V] {m h : ℕ}
    (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) (v : V) :
    cyc_twist (AlgEquiv.refl : cyc_Field m ≃ₐ[ℚ] cyc_Field m) e v = e v := rfl

/-- In twisted coordinates, `σ a` acts as `a` did.
Source: `cyc_twist`; `σ` is multiplicative. -/
theorem cyc_scalar_twist {V : Type*} [AddCommGroup V] [Module ℚ V] {m h : ℕ}
    (σ : cyc_Field m ≃ₐ[ℚ] cyc_Field m) (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m))
    (a : cyc_Field m) : cyc_scalar (cyc_twist σ e) (σ a) = cyc_scalar e a := by
  refine LinearMap.ext fun v => (cyc_twist σ e).injective ?_
  change cyc_twist σ e ((cyc_twist σ e).symm fun i => σ a * cyc_twist σ e v i) =
    cyc_twist σ e (e.symm fun i => a * e v i)
  rw [LinearEquiv.apply_symm_apply]
  funext i
  change σ a * σ (e v i) = σ (e (e.symm fun i => a * e v i) i)
  rw [LinearEquiv.apply_symm_apply, map_mul]

/-- Twisting by `σ` moves the primitive eigenspace at `t` to the one at `t ∘ σ`.
Source: `cyc_scalar_twist`; reindexing the infimum along the bijection `σ`. -/
theorem cyc_eigenspace_twist {V : Type*} [AddCommGroup V] [Module ℚ V] {m h : ℕ}
    (σ : cyc_Field m ≃ₐ[ℚ] cyc_Field m) (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m))
    (t : cyc_Field m →ₐ[ℚ] ℂ) :
    cyc_eigenspace (cyc_twist σ e) t = cyc_eigenspace e (t.comp σ.toAlgHom) := by
  apply le_antisymm
  · refine le_iInf fun a => ?_
    have h1 : cyc_eigenspace (cyc_twist σ e) t ≤ Module.End.eigenspace
        ((cyc_scalar (cyc_twist σ e) (σ a)).baseChange ℂ) (t (σ a)) := iInf_le _ (σ a)
    rw [cyc_scalar_twist] at h1
    exact h1
  · refine le_iInf fun b => ?_
    have h1 : cyc_eigenspace e (t.comp σ.toAlgHom) ≤ Module.End.eigenspace
        ((cyc_scalar e (σ.symm b)).baseChange ℂ) ((t.comp σ.toAlgHom) (σ.symm b)) :=
      iInf_le _ (σ.symm b)
    have ht : (t.comp σ.toAlgHom) (σ.symm b) = t b := by
      change t (σ (σ.symm b)) = t b
      rw [σ.apply_symm_apply]
    have hs : cyc_scalar e (σ.symm b) = cyc_scalar (cyc_twist σ e) b := by
      rw [← cyc_scalar_twist σ e (σ.symm b), σ.apply_symm_apply]
    rw [ht, hs] at h1
    exact h1

/-- Twisting by `σ` moves the determinant line at `t` to the one at `t ∘ σ`.
Source: `cyc_eigenspace_twist`. -/
theorem cyc_line_twist {V : Type*} [AddCommGroup V] [Module ℚ V] {m h : ℕ}
    (σ : cyc_Field m ≃ₐ[ℚ] cyc_Field m) (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m))
    (t : cyc_Field m →ₐ[ℚ] ℂ) :
    cyc_line (cyc_twist σ e) t = cyc_line e (t.comp σ.toAlgHom) := by
  unfold cyc_line
  rw [cyc_eigenspace_twist]

/-- The sum of the primitive determinant lines does not depend on a Galois twist.
Source: `cyc_line_twist`; `t ↦ t ∘ σ` is a bijection of the embeddings. -/
theorem cyc_topLines_twist {V : Type*} [AddCommGroup V] [Module ℚ V] {m h : ℕ}
    (σ : cyc_Field m ≃ₐ[ℚ] cyc_Field m) (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) :
    cyc_topLines (cyc_twist σ e) = cyc_topLines e := by
  have hsurj : Function.Surjective fun t : cyc_Field m →ₐ[ℚ] ℂ => t.comp σ.toAlgHom :=
    fun t => ⟨t.comp σ.symm.toAlgHom, AlgHom.ext fun x => by
      change t (σ.symm (σ x)) = t x
      rw [σ.symm_apply_apply]⟩
  calc cyc_topLines (cyc_twist σ e)
      = ⨆ t : cyc_Field m →ₐ[ℚ] ℂ, cyc_line e (t.comp σ.toAlgHom) :=
        iSup_congr (cyc_line_twist σ e)
    _ = ⨆ t : cyc_Field m →ₐ[ℚ] ℂ, cyc_line e t := hsurj.iSup_comp (cyc_line e)

/-- The rational Weil wedges do not depend on a Galois twist.
Source: `cyc_topLines_twist`. -/
theorem cyc_wedges_twist {V : Type*} [AddCommGroup V] [Module ℚ V] {m h : ℕ}
    (σ : cyc_Field m ≃ₐ[ℚ] cyc_Field m) (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) :
    cyc_wedges (cyc_twist σ e) = cyc_wedges e := by
  unfold cyc_wedges
  rw [cyc_topLines_twist]

/-- Algebraicity of the cyclotomic Weil classes does not depend on a Galois twist.
Source: `cyc_wedges_twist`. -/
theorem cyc_Algebraic_twist_iff {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (μ : CupProduct X) {m k : ℕ} (σ : cyc_Field m ≃ₐ[ℚ] cyc_Field m)
    (e : HQ X 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field m)) :
    cyc_Algebraic μ (cyc_twist σ e) ↔ cyc_Algebraic μ e := by
  unfold cyc_Algebraic cyc_classSpace
  rw [cyc_wedges_twist]

/-- **Convention change.** If `ζ_m` acts as `T` in `e`, then for every unit `u` mod `m` there are
coordinates with the same rational Weil wedges in which `ζ_m^u` acts as `T`.
Source: `cyc_scalar_twist`, `cyc_wedges_twist`; Mathlib `IsCyclotomicExtension.autEquivPow`
(`Gal(ℚ(ζ_m)/ℚ) ≅ (ℤ/m)ˣ`). -/
theorem cyc_exists_twist_coords {V : Type*} [AddCommGroup V] [Module ℚ V] {m h : ℕ} [NeZero m]
    (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) (T : Module.End ℚ V)
    (he : cyc_scalar e (IsCyclotomicExtension.zeta m ℚ (cyc_Field m)) = T) (u : (ZMod m)ˣ) :
    ∃ e' : V ≃ₗ[ℚ] (Fin h → cyc_Field m),
      cyc_scalar e' (IsCyclotomicExtension.zeta m ℚ (cyc_Field m) ^ (u : ZMod m).val) = T ∧
        cyc_wedges e' = cyc_wedges e := by
  let σ : cyc_Field m ≃ₐ[ℚ] cyc_Field m := (IsCyclotomicExtension.autEquivPow (cyc_Field m)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))).symm u
  have hσ : σ (IsCyclotomicExtension.zeta m ℚ (cyc_Field m)) =
      IsCyclotomicExtension.zeta m ℚ (cyc_Field m) ^ (u : ZMod m).val :=
    IsCyclotomicExtension.autEquivPow_symm_apply_zeta (cyc_Field m)
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)) u
  refine ⟨cyc_twist σ e, ?_, cyc_wedges_twist σ e⟩
  rw [← hσ, cyc_scalar_twist, he]

/-- **Normalisation at another generator.** If `ζ_m` acts as `T` in `e`, then for every unit `u`
mod `m` there are coordinates with the same rational Weil wedges in which `ζ_m` acts as `T^u`.
Source: `cyc_scalar_twist`, `cyc_scalar_zeta_pow`, `cyc_wedges_twist`; Mathlib
`IsCyclotomicExtension.autEquivPow`. -/
theorem cyc_exists_coords_pow {V : Type*} [AddCommGroup V] [Module ℚ V] {m h : ℕ} [NeZero m]
    (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) (T : Module.End ℚ V)
    (he : cyc_scalar e (IsCyclotomicExtension.zeta m ℚ (cyc_Field m)) = T) (u : (ZMod m)ˣ) :
    ∃ e' : V ≃ₗ[ℚ] (Fin h → cyc_Field m),
      cyc_scalar e' (IsCyclotomicExtension.zeta m ℚ (cyc_Field m)) = T ^ (u : ZMod m).val ∧
        cyc_wedges e' = cyc_wedges e := by
  let σ : cyc_Field m ≃ₐ[ℚ] cyc_Field m := (IsCyclotomicExtension.autEquivPow (cyc_Field m)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))).symm u
  have hσ : σ (IsCyclotomicExtension.zeta m ℚ (cyc_Field m)) =
      IsCyclotomicExtension.zeta m ℚ (cyc_Field m) ^ (u : ZMod m).val :=
    IsCyclotomicExtension.autEquivPow_symm_apply_zeta (cyc_Field m)
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)) u
  refine ⟨cyc_twist σ.symm e, ?_, cyc_wedges_twist σ.symm e⟩
  have h1 := cyc_scalar_twist σ.symm e (σ (IsCyclotomicExtension.zeta m ℚ (cyc_Field m)))
  rw [σ.symm_apply_apply, hσ, cyc_scalar_zeta_pow e T he] at h1
  exact h1

#print axioms cyc_exists_coords_of_cyclotomic
#print axioms cyc_scalar_twist
#print axioms cyc_wedges_twist
#print axioms cyc_Algebraic_twist_iff
#print axioms cyc_exists_twist_coords
#print axioms cyc_exists_coords_pow

end HodgeLean.Foundations
