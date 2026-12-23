module

public import HodgeLean.Foundations.Motives.CorrespondenceDefs
public import HodgeLean.Adapters.NormalConeB3Height

@[expose] public section

/-! # Dimension projections for cycles
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Retain the coefficients in one dimension. -/
def dimensionProjection (X : Scheme) (k : ℕ) :
    AlgebraicCycle X ℚ →+ AlgebraicCycle X ℚ where
  toFun c := by
    classical
    exact {
      toFun := fun x => if Order.height x = k then c x else 0
      supportWithinDomain' := fun _ _ => Set.mem_univ _
      supportLocallyFiniteWithinDomain' := by
        intro z hz
        obtain ⟨t, ht, hf⟩ := c.supportLocallyFiniteWithinDomain' z hz
        exact ⟨t, ht, hf.subset (by
          intro x hx
          refine ⟨hx.1, ?_⟩
          change c x ≠ 0
          have hh : (if Order.height x = k then c x else 0) ≠ 0 := hx.2
          split_ifs at hh with h
          · exact hh
          · exact (hh rfl).elim)⟩ }
  map_zero' := by
    classical
    ext x
    change (if Order.height x = k then (0 : ℚ) else 0) = 0
    exact ite_self _
  map_add' c d := by
    classical
    ext x
    change (if Order.height x = k then c x + d x else 0) =
      (if Order.height x = k then c x else 0) +
      (if Order.height x = k then d x else 0)
    split_ifs <;> simp only [add_zero]

@[simp] theorem dimensionProjection_apply (X : Scheme) (k : ℕ)
    (c : AlgebraicCycle X ℚ) (x : X) :
    dimensionProjection X k c x = if Order.height x = k then c x else 0 := rfl

theorem dimensionProjection_of_dim (X : Scheme) (k j : ℕ)
    (c : AlgebraicCycle X ℚ) (hc : c ∈ a2_dimCycles X ℚ j) :
    dimensionProjection X k c = if j = k then c else 0 := by
  classical
  ext x
  by_cases hj : j = k
  · subst j
    simp only [ite_eq_left rfl, dimensionProjection_apply]
    split_ifs with h
    · rfl
    · exact (not_not.mp (mt (hc x) h)).symm
  · simp only [ite_eq_right hj, dimensionProjection_apply]
    by_cases h : c x = 0
    · simp only [h, ite_self, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
    · have hx := hc x h
      have hk : Order.height x ≠ k := by
        rw [hx]
        exact_mod_cast hj
      simp only [ite_eq_right hk, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]

theorem dimensionProjection_ratAll (X : Over (Spec ↧ℂ))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (k : ℕ)
    (c : AlgebraicCycle X.left ℚ) (hc : c ∈ a3i_ratAll X.left) :
    dimensionProjection X.left k c ∈ a2_ratEquivDim X.left ℚ k := by
  refine AddSubgroup.iSup_induction (fun j => a2_ratEquivDim X.left ℚ j)
    (C := fun c => dimensionProjection X.left k c ∈ a2_ratEquivDim X.left ℚ k)
    hc (fun j c hc => ?_) ?_ (fun c d hc hd => ?_)
  · rw [dimensionProjection_of_dim X.left k j c (a2_ratEquivDim_le_dimCycles X ℚ j hc)]
    split_ifs with h
    · subst j; exact hc
    · exact zero_mem _
  · rw [map_zero]; exact zero_mem _
  · rw [map_add]; exact add_mem hc hd

theorem height_add_coheight_eq_dimension (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (x : X.left) :
    Order.height x + Order.coheight x = TopologicalSpace.dim X.left := by
  have hdim : TopologicalSpace.dim X.left = (Order.height (genericPoint X.left)).toNat := by
    rw [TopologicalSpace.dim_eq_krullDim, ← Order.height_top_eq_krullDim]
    rfl
  rw [hdim]
  exact a3b3_height_add_coheight X.hom x

theorem codimCycles_le_dimensionCycles (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (n p : ℕ)
    (hX : TopologicalSpace.dim X.left = n) (hp : p ≤ n) :
    a3i_codimCycles X.left ℚ p ≤ a2_dimCycles X.left ℚ (n - p) := by
  intro c hc x hx
  have h := height_add_coheight_eq_dimension X x
  rw [hc x hx, hX] at h
  have hn : (n : ℕ∞) = (n - p : ℕ) + (p : ℕ) := by
    norm_cast
    omega
  rw [hn] at h
  exact WithTop.add_right_cancel (ENat.natCast_ne_top p) h

theorem ratAll_on_codimension (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n p : ℕ)
    (hX : TopologicalSpace.dim X.left = n) (hp : p ≤ n)
    (c : AlgebraicCycle X.left ℚ) (hc : c ∈ a3i_codimCycles X.left ℚ p) :
    c ∈ a3i_ratAll X.left ↔ c ∈ a2_ratEquivDim X.left ℚ (n - p) := by
  constructor
  · intro h
    have hd := dimensionProjection_ratAll X (n - p) c h
    rw [dimensionProjection_of_dim X.left (n - p) (n - p) c
      (codimCycles_le_dimensionCycles X n p hX hp hc), ite_eq_left rfl] at hd
    exact hd
  · intro h
    exact (le_iSup (fun j => a2_ratEquivDim X.left ℚ j) (n - p)) h

end HodgeLean.Foundations.Motives
