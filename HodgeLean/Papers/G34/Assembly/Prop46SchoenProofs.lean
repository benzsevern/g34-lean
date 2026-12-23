module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46SchoenPairing
public import HodgeLean.Foundations.Program.CyclotomicWeil
public import HodgeLean.Foundations.Program.G32AssemblyInterfaces
import all HodgeLean.Papers.G34.Assembly.Prop46

/-!
# The marked Schoen input and the Step 3 units of Proposition 4.6 (proofs)

Steps of the Y-2 bridge: the reduction of the full cyclotomic form to `MarkedSchoenInput`
(`markedSchoenInput_of_full_aux`, behind the public `MarkedSchoenInput.of_full`), the Weil
membership of a rational Weil wedge's cup class, the cast lemmas, and the algebraicity of the
external product. -/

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

namespace SchoenProofs

/-- The Schoen degree `2 * (rank / 2)` is the rank. -/
public theorem schoenDegree (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) :
    2 * (rank s (row(j)) / 2) = rank s (row(j)) :=
  Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (marked_retained_rank_mod_two s (row(j))))

/-- The Schoen degree is positive. -/
public theorem schoenDegree_pos (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) :
    0 < 2 * (rank s (row(j)) / 2) := by
  rw [schoenDegree]
  exact row_rank_pos s j

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The full cyclotomic form of Lemma 4.4 at the selected quotients gives `MarkedSchoenInput`. -/
public theorem markedSchoenInput_of_full_aux
    (hfull : ∀ (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
      (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j)))),
      cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
        markedComplementDeckAction s j (canonicalGenerator j) →
      cyc_Algebraic (cupProductOf (Q₀ s j).X) e) :
    MarkedSchoenInput := by
  refine ⟨fun s j e he => ?_⟩
  letI := (torusCohomology_cupProductOf (Q₀ s j).X).finite
  have hn : cyc_wedges e ≠ ⊥ := by
    intro hh
    have hr := cyc_rational_rank (OrderedSupplierRank.chart (row(j))).three_le
      (schoenDegree_pos s j) e
    rw [hh, finrank_bot] at hr
    have := Nat.totient_pos.mpr (NeZero.pos (order(j)))
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨w, hw, hw0, hfull s j e he (Submodule.mem_map.mpr ⟨w, hw, rfl⟩)⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- A rational Weil wedge for deck-compatible coordinates has its complexified cup class in the
sum of the frame eigenspace wedge classes. -/
public theorem weil_mem (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))))
    (he : cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
      markedComplementDeckAction s j (canonicalGenerator j))
    (w : ⋀[ℚ]^(2 * (rank s (row(j)) / 2)) (HQ (Q₀ s j).X 1)) (hw : w ∈ cyc_wedges e) :
    (1 : ℂ) ⊗ₜ[ℚ] (cupProductOf (Q₀ s j).X).cupWedgeMap _ w ∈
      ⨆ t : (ZMod (order(j)))ˣ, g32p_wedgeClasses (Q₀ s j).X
        ((canonicalSignedFrame.action s j).eigenspace (canonicalSignedFrame.root j ^ t.val.val))
        (2 * (rank s (row(j)) / 2)) := by
  rw [← SchoenPairing.realize_complexify]
  have h1 : HodgeBlocks.complexifyWedge _ w ∈ ⨆ t : (ZMod (order(j)))ˣ, schoenDetLine s j t :=
    SchoenPairing.topLines_le s j e he hw
  have h2 := Submodule.mem_map_of_mem (f := schoenRealize s j (2 * (rank s (row(j)) / 2))) h1
  rw [Submodule.map_iSup] at h2
  exact h2

/-- Transport the Weil membership along a degree equality. -/
public theorem weil_cast (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    {n n' : ℕ} (h : n = n') (b : HQ (Q₀ s j).X n)
    (hb : (1 : ℂ) ⊗ₜ[ℚ] b ∈ ⨆ t : (ZMod (order(j)))ˣ, g32p_wedgeClasses (Q₀ s j).X
        ((canonicalSignedFrame.action s j).eigenspace (canonicalSignedFrame.root j ^ t.val.val))
        n) :
    (1 : ℂ) ⊗ₜ[ℚ] HQ.castEquiv (Q₀ s j).X h b ∈ ⨆ t : (ZMod (order(j)))ˣ,
      g32p_wedgeClasses (Q₀ s j).X
        ((canonicalSignedFrame.action s j).eigenspace (canonicalSignedFrame.root j ^ t.val.val))
        n' := by
  subst h
  exact hb

/-- A degree cast followed by its inverse is the identity. -/
public theorem cast_cast (X : Over (Spec ↧ℂ)) {m n : ℕ} (h : m = n) (h' : n = m)
    (a : HQ X m) : HQ.castEquiv X h' (HQ.castEquiv X h a) = a := by
  subst n
  rfl

/-- A degree cast on the right factor of a complex cup product. -/
public theorem cupC_cast_right (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (cup : CupProduct X) {a n n' N : ℕ} (h : n = n')
    (hv : a + n' = N) (hv' : a + n = N) (Z : ℂ ⊗[ℚ] HQ X a) (b : HQ X n) :
    cup.cupC hv Z ((1 : ℂ) ⊗ₜ[ℚ] HQ.castEquiv X h b) = cup.cupC hv' Z ((1 : ℂ) ⊗ₜ[ℚ] b) := by
  subst h
  rfl

/-- The per-factor degree identity `m₀ + rank = 2 dim`. -/
public theorem factor_dim (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) :
    m₀ s j + rank s (row(j)) = 2 * TopologicalSpace.dim (Q₀ s j).X.left := by
  have hd := markedComplementQuotient_dim s j
  have hφ : 0 < (order(j)).totient := Nat.totient_pos.mpr (NeZero.pos _)
  beta_reduce
  rw [hd, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hφ]

section ExternalAlgebraic

attribute [local irreducible] markedComplementQuotient

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Individually algebraic rational factors have an algebraic external product in the
contraction degree (the algebraicity step of `SchoenFactors.toSchoenDual`, with the factors
given directly). -/
public theorem external_algebraic (s : PrintedCoverIndex)
    (factor : ∀ j, HQ (Q₀ s j).X (rank s (row(j))))
    (degree : (∑ j, rank s (row(j))) = 2 * (complementDimension s - tailHalfDegree s))
    (algebraic : ∀ j, HQ.castEquiv (Q₀ s j).X
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (marked_retained_rank_mod_two s (row(j))))).symm
        (factor j) ∈ algebraicCycleClassSpan (Q₀ s j).X (rank s (row(j)) / 2)) :
    HQ.castEquiv (complementProduct s).X degree
        (rationalExternal (Q₀ s) (fun j => rank s (row(j))) factor) ∈
      algebraicCycleClassSpan (complementProduct s).X
        (complementDimension s - tailHalfDegree s) := by
  let p (j : Fin markedOrderedComplementCount) := rank s (row(j))
  let q (j : Fin markedOrderedComplementCount) := p j / 2
  have eqDegree (j : Fin markedOrderedComplementCount) : p j = 2 * q j :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (marked_retained_rank_mod_two s (row(j))))).symm
  have hs : (∑ j, p j) = 2 * ∑ j, q j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => eqDegree j
  have hq : (∑ j, q j) = complementDimension s - tailHalfDegree s := by
    have hd := degree
    change (∑ j, p j) = _ at hd
    omega
  have hpull (j : Fin markedOrderedComplementCount) :
      HQ.castEquiv (complementProduct s).X (eqDegree j)
        (homPullback (cfd_proj _ (fun i => (Q₀ s i).X) j) (p j) (factor j)) ∈
        algebraicCycleClassSpan (complementProduct s).X (q j) := by
    let proj := cfd_proj _ (fun i => (Q₀ s i).X) j
    have hcast (n l : ℕ) (h : n = l) (v : HQ (Q₀ s j).X n) :
        HQ.castEquiv (complementProduct s).X h (homPullback proj n v) =
          homPullback proj l (HQ.castEquiv (Q₀ s j).X h v) := by
      subst l
      rfl
    rw [hcast]
    exact ordered_proj_pullback_algebraic (Q₀ s) j (q j)
      (HQ.castEquiv (Q₀ s j).X (eqDegree j) (factor j)) (algebraic j)
  have ha := cupInOrder_algebraic (complementProduct s).X
    (cupProductOf (complementProduct s).X)
    (hc9k_cycleClassMultiplicative (complementProduct s).X) p q eqDegree _ hpull hs
  have transport (n n' : ℕ) (h : n = n') (v : HQ (complementProduct s).X (∑ j, p j))
      (e : (∑ j, p j) = 2 * n) (e' : (∑ j, p j) = 2 * n')
      (hv : HQ.castEquiv (complementProduct s).X e v ∈
        algebraicCycleClassSpan (complementProduct s).X n) :
      HQ.castEquiv (complementProduct s).X e' v ∈
        algebraicCycleClassSpan (complementProduct s).X n' := by
    subst n'
    exact hv
  exact transport _ _ hq _ hs degree ha

end ExternalAlgebraic

end SchoenProofs

end Prop46

end HodgeLean.Foundations.Program.G34Native
