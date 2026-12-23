module

public import HodgeLean.Foundations.Program.CyclotomicWeilDefs
public import HodgeLean.Foundations.Program.CyclotomicWeilLinear

@[expose] public section

/-! # Components of a rational cyclotomic determinant wedge on the determinant lines

Let `V` be a finite-dimensional `ℚ`-space with free coordinates `e : V ≃ₗ[ℚ] (Fin h → ℚ(ζ_m))`,
`0 < h`. The scalar extension of the rational Weil wedges `cyc_wedges e` is the sum of the
determinant lines `det V_t = cyc_line e t`, one for each embedding `t : ℚ(ζ_m) → ℂ`
(`cyc_descent_eq`), and the lines are independent (`cyc_line_iSupIndep`).

1. **Every component is nonzero**. A nonzero rational wedge `w ∈ cyc_wedges e`
   decomposes as `w ⊗ 1 = ∑_t c_t` with `c_t ∈ det V_t`, and every such decomposition has
   `c_t ≠ 0` for EVERY embedding `t`. The content is `cyc_projection_ne_zero` (main): the
   complexification of `w` lies in no sum of the other lines, because the rational subspace of
   wedges whose `t`-component vanishes is `ℚ(ζ_m)`-stable and so is `0` or everything (the
   rational shadow of "Galois permutes the lines transitively and fixes rational vectors").
2. **Generator form** (`cyc_eigenspace_eq_generator`): the simultaneous eigenspace of `t` is the
   eigenspace of the complexified action of `ζ_m` at `t ζ_m`.
3. **Unit indexing** (`cyc_rootEmbedding`, `cyc_rootEmbedding_bijective`): for a primitive `m`-th
   root `r ∈ ℂ`, the embeddings are indexed bijectively by the units `u` mod `m` through
   `ζ_m ↦ r ^ u`.
4. **Non-vacuity** (`cyc_wedges_exists_ne_zero`): for `0 < h` a nonzero rational wedge exists.
5. **Operator form** (`cyc_wedge_unit_components`): if `ζ_m` acts as `T`, the decomposition runs
   over the eigenspaces of `T_ℂ` at the powers `r ^ u`, every component nonzero.

Claimed: these statements for every finite-dimensional rational space, coordinates, `m ≠ 0` and
`0 < h`. Not claimed: anything about a specific operator or variety.
-/

noncomputable section
open scoped TensorProduct

namespace HodgeLean.Foundations

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {m h : ℕ}

/-- **R6 (every component of a rational wedge is nonzero).** A nonzero rational cyclotomic
determinant wedge decomposes along the determinant lines `det V_t`, and in every such
decomposition the component on every embedding line is nonzero.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, `W_F(P) ⊗ ℂ = ⊕_t det V_t` (line 230), and §4.2,
Proposition 4.6, Step 3 (line 309: a nonzero class in the one-dimensional `F`-space has nonzero
component under every embedding), checked against source; `cyc_projection_ne_zero`,
`Submodule.mem_iSup_iff_exists_finsupp`. -/
theorem cyc_wedge_components [NeZero m] [Module.Finite ℚ V] (hh : 0 < h)
    (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) {w : ⋀[ℚ]^h V} (hw : w ∈ cyc_wedges e)
    (hw0 : w ≠ 0) :
    (∃ c : (cyc_Field m →ₐ[ℚ] ℂ) → ⋀[ℂ]^h (ℂ ⊗[ℚ] V),
        (∀ t, c t ∈ cyc_line e t) ∧ HodgeBlocks.complexifyWedge h w = ∑ t, c t) ∧
      ∀ c : (cyc_Field m →ₐ[ℚ] ℂ) → ⋀[ℂ]^h (ℂ ⊗[ℚ] V),
        (∀ t, c t ∈ cyc_line e t) → HodgeBlocks.complexifyWedge h w = ∑ t, c t →
          ∀ t, c t ≠ 0 := by
  classical
  refine ⟨?_, fun c hc hsum t ht => ?_⟩
  · have hw' : HodgeBlocks.complexifyWedge h w ∈ ⨆ t, cyc_line e t := hw
    obtain ⟨f, hf, hfs⟩ := (Submodule.mem_iSup_iff_exists_finsupp (cyc_line e) _).1 hw'
    refine ⟨fun t => f t, hf, ?_⟩
    rw [← hfs, Finsupp.sum_fintype _ _ fun _ => rfl]
  · apply cyc_projection_ne_zero hh e hw hw0 t
    rw [hsum]
    refine Submodule.sum_mem _ fun s _ => ?_
    by_cases hs : s = t
    · subst hs
      rw [ht]
      exact Submodule.zero_mem _
    · exact (le_iSup₂ (f := fun s (_ : s ≠ t) => cyc_line e s) s hs) (hc s)

/-- The simultaneous eigenspace of an embedding `τ` is the eigenspace of the complexified action
of the chosen primitive root `ζ_m` at `τ ζ_m`.
Source: `ζ_m` generates `ℚ(ζ_m)` (Mathlib `IsCyclotomicExtension.adjoin_primitive_root_eq_top`);
`a2a_eigenspace_gen_le`. -/
theorem cyc_eigenspace_eq_generator [NeZero m] (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m))
    (τ : cyc_Field m →ₐ[ℚ] ℂ) :
    cyc_eigenspace e τ = Module.End.eigenspace
      ((cyc_scalar e (IsCyclotomicExtension.zeta m ℚ (cyc_Field m))).baseChange ℂ)
      (τ (IsCyclotomicExtension.zeta m ℚ (cyc_Field m))) :=
  le_antisymm (iInf_le _ _) (a2a_eigenspace_gen_le (cyc_rep e)
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top
      (IsCyclotomicExtension.zeta_spec m ℚ (cyc_Field m))) τ)

/-- The embedding of `ℚ(ζ_m)` into `ℂ` sending `ζ_m` to `r ^ u`, for a primitive `m`-th root `r`
and a unit `u` mod `m`.
Source: Mathlib `IsPrimitiveRoot.embeddingsEquivPrimitiveRoots` (embeddings of `ℚ(ζ_m)` are
primitive roots), `IsPrimitiveRoot.pow_of_coprime`. -/
def cyc_rootEmbedding [NeZero m] {r : ℂ} (hr : IsPrimitiveRoot r m) (u : (ZMod m)ˣ) :
    cyc_Field m →ₐ[ℚ] ℂ :=
  ((IsCyclotomicExtension.zeta_spec m ℚ (cyc_Field m)).embeddingsEquivPrimitiveRoots ℂ
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))).symm
    ⟨r ^ (u : ZMod m).val, (mem_primitiveRoots (NeZero.pos m)).2
      (hr.pow_of_coprime _ (ZMod.val_coe_unit_coprime u))⟩

/-- `cyc_rootEmbedding` sends `ζ_m` to `r ^ u`.
Source: Mathlib `IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe`. -/
theorem cyc_rootEmbedding_zeta [NeZero m] {r : ℂ} (hr : IsPrimitiveRoot r m) (u : (ZMod m)ˣ) :
    cyc_rootEmbedding hr u (IsCyclotomicExtension.zeta m ℚ (cyc_Field m)) =
      r ^ (u : ZMod m).val := by
  have h1 := congrArg Subtype.val (Equiv.apply_symm_apply
    ((IsCyclotomicExtension.zeta_spec m ℚ (cyc_Field m)).embeddingsEquivPrimitiveRoots ℂ
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)))
    ⟨r ^ (u : ZMod m).val, (mem_primitiveRoots (NeZero.pos m)).2
      (hr.pow_of_coprime _ (ZMod.val_coe_unit_coprime u))⟩)
  rw [IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe] at h1
  exact h1

/-- At the unit `1` mod `3`, `cyc_rootEmbedding` sends `ζ_3` to `r ^ 1`. -/
example {r : ℂ} (hr : IsPrimitiveRoot r 3) :
    cyc_rootEmbedding hr 1 (IsCyclotomicExtension.zeta 3 ℚ (cyc_Field 3)) =
      r ^ ((1 : (ZMod 3)ˣ) : ZMod 3).val :=
  cyc_rootEmbedding_zeta hr 1

/-- Different units give different embeddings.
Source: `cyc_rootEmbedding_zeta`; Mathlib `IsPrimitiveRoot.pow_inj`. -/
theorem cyc_rootEmbedding_injective [NeZero m] {r : ℂ} (hr : IsPrimitiveRoot r m) :
    Function.Injective (cyc_rootEmbedding hr) := by
  intro u v huv
  have h1 : r ^ (u : ZMod m).val = r ^ (v : ZMod m).val := by
    rw [← cyc_rootEmbedding_zeta hr u, ← cyc_rootEmbedding_zeta hr v, huv]
  exact Units.ext (ZMod.val_injective m (hr.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h1))

/-- The units mod `m` index the embeddings of `ℚ(ζ_m)` into `ℂ` bijectively.
Source: `cyc_rootEmbedding_injective`; both sets have `φ(m)` elements (Mathlib
`ZMod.card_units_eq_totient`, `AlgHom.card`, `cyc_finrank_field`). -/
theorem cyc_rootEmbedding_bijective [NeZero m] {r : ℂ} (hr : IsPrimitiveRoot r m) :
    Function.Bijective (cyc_rootEmbedding hr) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨cyc_rootEmbedding_injective hr, ?_⟩
  rw [ZMod.card_units_eq_totient, AlgHom.card ℚ (cyc_Field m) ℂ, cyc_finrank_field]

/-- The determinant line of `cyc_rootEmbedding hr u` is the top wedge of the eigenspace of the
complexified operator `T` at `r ^ u`, when `ζ_m` acts as `T`.
Source: `cyc_eigenspace_eq_generator`, `cyc_rootEmbedding_zeta`. -/
theorem cyc_line_rootEmbedding [NeZero m] (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m))
    (T : Module.End ℚ V) (he : cyc_scalar e (IsCyclotomicExtension.zeta m ℚ (cyc_Field m)) = T)
    {r : ℂ} (hr : IsPrimitiveRoot r m) (u : (ZMod m)ˣ) :
    cyc_line e (cyc_rootEmbedding hr u) = LinearMap.range (exteriorPower.map h
      (Module.End.eigenspace (T.baseChange ℂ) (r ^ (u : ZMod m).val)).subtype) := by
  unfold cyc_line
  rw [cyc_eigenspace_eq_generator, cyc_rootEmbedding_zeta, he]

/-- **Operator form of R6.** If `ζ_m` acts as `T` and `r` is a primitive `m`-th root in `ℂ`, a
nonzero rational wedge decomposes over the top wedges of the eigenspaces of `T_ℂ` at the powers
`r ^ u`, `u` a unit mod `m`, with every component nonzero.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (line 230) and §4.2, Proposition 4.6, Step 3
(line 309), checked against source; `cyc_wedge_components`, `cyc_line_rootEmbedding`,
`cyc_rootEmbedding_bijective`. -/
theorem cyc_wedge_unit_components [NeZero m] [Module.Finite ℚ V] (hh : 0 < h)
    (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) (T : Module.End ℚ V)
    (he : cyc_scalar e (IsCyclotomicExtension.zeta m ℚ (cyc_Field m)) = T)
    {r : ℂ} (hr : IsPrimitiveRoot r m) {w : ⋀[ℚ]^h V} (hw : w ∈ cyc_wedges e) (hw0 : w ≠ 0) :
    ∃ c : (ZMod m)ˣ → ⋀[ℂ]^h (ℂ ⊗[ℚ] V),
      (∀ u : (ZMod m)ˣ, c u ∈ LinearMap.range (exteriorPower.map h
        (Module.End.eigenspace (T.baseChange ℂ) (r ^ (u : ZMod m).val)).subtype)) ∧
      HodgeBlocks.complexifyWedge h w = ∑ u, c u ∧ ∀ u, c u ≠ 0 := by
  obtain ⟨⟨c, hc, hsum⟩, hne⟩ := cyc_wedge_components hh e hw hw0
  refine ⟨fun u => c (cyc_rootEmbedding hr u), fun u => ?_, ?_, fun u => hne c hc hsum _⟩
  · rw [← cyc_line_rootEmbedding e T he hr u]
    exact hc _
  · rw [hsum]
    exact ((cyc_rootEmbedding_bijective hr).sum_comp c).symm

/-- For `0 < h` the rational Weil wedges contain a nonzero vector: their rank is the number
`φ(m) > 0` of embeddings.
Source: `cyc_finrank_wedges_eq`, `cyc_finrank_topLines`; Mathlib
`Submodule.exists_mem_ne_zero_of_ne_bot`. -/
theorem cyc_wedges_exists_ne_zero [NeZero m] [Module.Finite ℚ V] (hh : 0 < h)
    (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) : ∃ w ∈ cyc_wedges e, w ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro hbot
  have h1 := cyc_finrank_wedges_eq e
  rw [cyc_finrank_topLines hh, hbot, finrank_bot] at h1
  exact Module.finrank_pos.ne' h1.symm

#print axioms cyc_wedge_components
#print axioms cyc_eigenspace_eq_generator
#print axioms cyc_rootEmbedding_bijective
#print axioms cyc_line_rootEmbedding
#print axioms cyc_wedge_unit_components
#print axioms cyc_wedges_exists_ne_zero

end HodgeLean.Foundations
