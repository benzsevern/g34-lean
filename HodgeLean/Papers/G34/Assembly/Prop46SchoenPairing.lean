module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46SchoenDefs

/-!
# Eigenline comparison and the per-factor pairing for the marked Schoen input

In the same import environment as `Prop46SchoenDefs`:

* `topLines_le`: for deck-compatible coordinates every primitive determinant line lies in a
  determinant line of the canonical frame.
* `realize_complexify`: the realization of a complexified rational wedge is its complexified cup
  class.
* `cupC_sum_ne_zero`: a generic component lemma.
* `factor_pairing`: P-2 and the P-3 content give the per-factor top cup of the factor tail with
  the cup class of a nonzero rational Weil wedge.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

set_option quotPrecheck false in
local notation "Q₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  (markedComplementQuotient s j).Q)
set_option quotPrecheck false in
local notation "m₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  ((OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).m.totient - 1) *
    rank s (markedOrderedComplementEquiv j).1)
set_option quotPrecheck false in
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1
set_option quotPrecheck false in
local notation "order(" j ")" => (OrderedSupplierRank.chart (row(j))).m

namespace Prop46

namespace SchoenPairing

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- F0': for deck-compatible coordinates, the primitive determinant lines lie in the sum of the
determinant lines of the canonical frame's eigenspaces. Each embedding `τ` sends `ζ_m` to a
primitive root, which is `root j ^ u` for a unit `u`; the simultaneous eigenspace of `τ` lies in
the eigenspace of the deck action at `τ ζ_m`. -/
public theorem topLines_le (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))))
    (he : cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
      markedComplementDeckAction s j (canonicalGenerator j)) :
    cyc_topLines e ≤ ⨆ t : (ZMod (order(j)))ˣ, schoenDetLine s j t := by
  refine iSup_le fun τ => ?_
  have hζ := IsCyclotomicExtension.zeta_spec (order(j)) ℚ (cyc_Field (order(j)))
  have hτ : IsPrimitiveRoot (τ (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))))
      (order(j)) := hζ.map_of_injective τ.toRingHom.injective
  have hroot : IsPrimitiveRoot (canonicalSignedFrame.root j) (order(j)) :=
    canonicalSignedFrame.primitive j
  obtain ⟨i, hi, hpow⟩ := hroot.eq_pow_of_pow_eq_one hτ.pow_eq_one
  have hcop : i.Coprime (order(j)) := by
    refine (hroot.pow_iff_coprime (NeZero.pos _) i).1 ?_
    rw [hpow]
    exact hτ
  have hu : canonicalSignedFrame.root j ^ (ZMod.unitOfCoprime i hcop).val.val =
      τ (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hi, hpow]
  have hact : canonicalSignedFrame.action s j =
      (markedComplementDeckAction s j (canonicalGenerator j)).baseChange ℂ := rfl
  have hle : cyc_eigenspace e τ ≤ (canonicalSignedFrame.action s j).eigenspace
      (canonicalSignedFrame.root j ^ (ZMod.unitOfCoprime i hcop).val.val) := by
    rw [hu, hact, ← he]
    exact iInf_le _ _
  refine le_trans ?_ (le_iSup _ (ZMod.unitOfCoprime i hcop))
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx
  refine LinearMap.mem_range.2 ⟨exteriorPower.map _ (Submodule.inclusion hle) y, ?_⟩
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, Submodule.subtype_comp_inclusion]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The realization of a complexified rational wedge is the complexified cup class. -/
public theorem realize_complexify (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (n : ℕ) (w : ⋀[ℚ]^n (HQ (Q₀ s j).X 1)) :
    schoenRealize s j n (HodgeBlocks.complexifyWedge n w) =
      (1 : ℂ) ⊗ₜ[ℚ] (cupProductOf (Q₀ s j).X).cupWedgeMap n w := by
  letI := (torusCohomology_cupProductOf (Q₀ s j).X).finite
  rw [schoenRealize, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv_tmul, LinearEquiv.symm_apply_apply,
    LinearMap.baseChange_tmul]

/-- A linear map that vanishes on the realizations of every component but one, and is nonzero
on the realization of that one, is nonzero on the realization of the sum. -/
public theorem map_sum_ne_zero {M N P : Type*} {_ : AddCommMonoid M} {_ : Module ℂ M}
    {_ : AddCommMonoid N} {_ : Module ℂ N} {_ : AddCommMonoid P} {_ : Module ℂ P}
    (f : N →ₗ[ℂ] P) (R : M →ₗ[ℂ] N) {Idx : Type*} {_ : Fintype Idx}
    (L : Idx → Submodule ℂ M) (i₀ : Idx) (c : Idx → M)
    (hc : ∀ t, c t ∈ L t) (hc₀ : c i₀ ≠ 0)
    (hzero : ∀ t, t ≠ i₀ → ∀ v ∈ L t, f (R v) = 0)
    (hne : ∀ v ∈ L i₀, v ≠ 0 → f (R v) ≠ 0) :
    f (R (∑ t, c t)) ≠ 0 := by
  rw [map_sum, map_sum, Finset.sum_eq_single i₀ (fun t _ ht => hzero t ht _ (hc t))
    (fun h => absurd (Finset.mem_univ _) h)]
  exact hne _ (hc _) hc₀

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- P-2 and the P-3 content give the per-factor top cup of the factor tail with the cup class of
a nonzero rational Weil wedge for deck-compatible coordinates. -/
public theorem factor_pairing (h2 : SchoenFactorTailPairing) (h3 : SchoenSignedComponent)
    (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))))
    (he : cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
      markedComplementDeckAction s j (canonicalGenerator j))
    (w : ⋀[ℚ]^(2 * (rank s (row(j)) / 2)) (HQ (Q₀ s j).X 1)) (hw : w ∈ cyc_wedges e)
    (hw0 : w ≠ 0)
    (hv : m₀ s j + 2 * (rank s (row(j)) / 2) = 2 * TopologicalSpace.dim (Q₀ s j).X.left) :
    schoenFactorPairing s j hv
      ((1 : ℂ) ⊗ₜ[ℚ] (cupProductOf (Q₀ s j).X).cupWedgeMap _ w) ≠ 0 := by
  obtain ⟨c, hc, hsum, hc0⟩ := h3 s j e he w hw hw0
  obtain ⟨hzero, hne⟩ := h2 s j hv
  rw [← realize_complexify s j _ w, hsum]
  refine map_sum_ne_zero _ _ _ _ c hc hc0 hzero hne

end SchoenPairing

end Prop46

end HodgeLean.Foundations.Program.G34Native
