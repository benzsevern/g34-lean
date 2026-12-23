module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardFiniteModelStems
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardInfinityStemTransport
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardGapBoundaryComparison
public import HodgeLean.Foundations.Program.G34Native.PeripheralNestedLoopTransport
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardOuterModelBoundary
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardModelTransport
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardFiniteFixedCircle
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardInfinityFixedCircle
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalFixedDisks
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedStemAction
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardBaseCells
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedInverse
public import HodgeLean.Foundations.Program.G34Native.PeripheralStemHomotopyCancellation
public import HodgeLean.Foundations.Program.G34Native.PeripheralInverseCrossingFormula
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardUniversal
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalConstruction
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalBoundaryPath

@[expose] public section

/-! # Circle representatives and annular crossing calculations -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Retained paths and circles for the literal standard tuple, in the fixed region
of the actual interval twist.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1 and §9.1. -/
structure PeripheralStandardIntervalCircles (n : ℕ)
    (a b : Fin (n + 1)) where
  point : Fin (n + 2) →
    {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)}
  fixed : ∀ i, (peripheralStandardIntervalTwist n a b).punctured (point i) = point i
  stem : ∀ i, Path (peripheralStandardBase n) (point i)
  circle : ∀ i, Path (point i) (point i)
  circle_fixed : ∀ i t,
    (peripheralStandardIntervalTwist n a b).sphere (circle i t : OnePoint ℂ) = circle i t
  represents : ∀ i, FundamentalGroup.fromPath
    ⟦(stem i).trans ((circle i).trans (stem i).symm)⟧ = peripheralStandardTuple n i

/-- Choose peripheral circles inside the fixed regions of the standard annulus,
retaining their stems and their literal standard classes.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1 and §9.1. -/
theorem peripheral_standard_interval_circles_aux {n : ℕ} (hn : 1 ≤ n)
    (a b : Fin (n + 1)) (hab : a ≤ b) :
    Nonempty (PeripheralStandardIntervalCircles n a b) := by
  have hrep (i : Fin (n + 2)) :
      ∃ (z : {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)})
        (k : Path (peripheralStandardBase n) z) (c : Path z z),
        (∀ t, (peripheralStandardIntervalTwist n a b).sphere (c t : OnePoint ℂ) = c t) ∧
        FundamentalGroup.fromPath ⟦k.trans (c.trans k.symm)⟧ = peripheralStandardTuple n i :=
    Fin.lastCases (peripheral_standard_infinity_fixed_circle n a b)
      (fun j => peripheral_standard_finite_fixed_circle n a b j) i
  choose z k c hc hδ using hrep
  refine ⟨{
    point := z
    stem := k
    circle := c
    circle_fixed := hc
    represents := hδ
    fixed := ?_ }⟩
  intro i
  apply Subtype.ext
  change (peripheralStandardIntervalTwist n a b).sphere (z i : OnePoint ℂ) = z i
  simpa only [Path.source] using hc i 0

/-- The same radial orientation is used for every interval. -/
def peripheralStandardSignedIntervalTwist (n : ℕ) (a b : Fin (n + 1))
    (negative : Bool) :
    PeripheralBasedHomeomorph (peripheralStandardBranch n) (peripheralStandardBase n) :=
  if negative then (peripheralStandardIntervalTwist n a b).symm
    else peripheralStandardIntervalTwist n a b

/-- Every point fixed by a twist is fixed by its inverse as well. -/
theorem peripheral_standard_interval_signed_fixed (n : ℕ) (a b : Fin (n + 1))
    (negative : Bool) (z : OnePoint ℂ)
    (hz : (peripheralStandardIntervalTwist n a b).sphere z = z) :
    (peripheralStandardSignedIntervalTwist n a b negative).sphere z = z := by
  cases negative
  · exact hz
  · apply (peripheralStandardIntervalTwist n a b).sphere.injective
    exact ((peripheralStandardIntervalTwist n a b).sphere.apply_symm_apply z).trans hz.symm

/-- Fixed-circle representatives retain their endpoints for either radial orientation. -/
theorem PeripheralStandardIntervalCircles.signed_fixed {n : ℕ} {a b : Fin (n + 1)}
    (C : PeripheralStandardIntervalCircles n a b) (negative : Bool) (i : Fin (n + 2)) :
    (peripheralStandardSignedIntervalTwist n a b negative).punctured (C.point i) =
      C.point i := by
  apply Subtype.ext
  apply peripheral_standard_interval_signed_fixed
  exact congrArg Subtype.val (C.fixed i)

/-- The induced-action formulation retains the exact stem-difference expression
for every fixed-circle representative in either orientation. -/
theorem PeripheralStandardIntervalCircles.signed_induced_stem_circle
    {n : ℕ} {a b : Fin (n + 1)}
    (C : PeripheralStandardIntervalCircles n a b) (negative : Bool) (i : Fin (n + 2)) :
    let E := peripheralStandardSignedIntervalTwist n a b negative
    E.induced (peripheralStandardTuple n i) =
      (FundamentalGroup.fromPath
        ⟦(((C.stem i).map E.punctured.continuous).cast E.punctured_base.symm
          (C.signed_fixed negative i).symm).trans (C.stem i).symm⟧)⁻¹ *
      peripheralStandardTuple n i *
      FundamentalGroup.fromPath
        ⟦(((C.stem i).map E.punctured.continuous).cast E.punctured_base.symm
          (C.signed_fixed negative i).symm).trans (C.stem i).symm⟧ := by
  let E := peripheralStandardSignedIntervalTwist n a b negative
  have hc : ∀ t, E.sphere (C.circle i t : OnePoint ℂ) = C.circle i t := by
    intro t
    exact peripheral_standard_interval_signed_fixed n a b negative _ (C.circle_fixed i t)
  have h := E.induced_stem_circle (C.signed_fixed negative i) (C.stem i) (C.circle i) hc
  rw [C.represents i] at h
  exact h

/-- Compatible fixed-circle representatives for the explicit positive outer-radius
model, with the base-transport loop retained before its geometric boundary.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1, §§9.1–9.2. -/
theorem peripheral_standard_model_compatible_stems_aux {n : ℕ} (hn : 1 ≤ n)
    (a b : Fin (n + 1)) (hab : a ≤ b) :
    ∃ C : PeripheralStandardIntervalCircles n a b,
      ∀ i : Fin (n + 2),
        (((C.stem i).map (peripheralStandardIntervalTwist n a b).punctured.continuous).cast
          (peripheralStandardIntervalTwist n a b).punctured_base.symm
          (C.fixed i).symm).Homotopic
          ((if a.castSucc ≤ i ∧ i ≤ b.castSucc then
            (peripheralStandardModelOuterLoop n a b).trans
              (peripheralStandardTransportedModelBoundary a b hab)
            else peripheralStandardModelOuterLoop n a b).trans (C.stem i)) := by
  have hdata (i : Fin (n + 2)) :
      ∃ (z : {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)})
        (hz : (peripheralStandardIntervalTwist n a b).punctured z = z)
        (k : Path (peripheralStandardBase n) z) (c : Path z z),
        (∀ t, (peripheralStandardIntervalTwist n a b).sphere (c t : OnePoint ℂ) = c t) ∧
        FundamentalGroup.fromPath ⟦k.trans (c.trans k.symm)⟧ = peripheralStandardTuple n i ∧
        ((k.map (peripheralStandardIntervalTwist n a b).punctured.continuous).cast
          (peripheralStandardIntervalTwist n a b).punctured_base.symm hz.symm).Homotopic
          ((if a.castSucc ≤ i ∧ i ≤ b.castSucc then
            (peripheralStandardModelOuterLoop n a b).trans (peripheralStandardTransportedModelBoundary a b hab)
            else peripheralStandardModelOuterLoop n a b).trans k) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine ⟨peripheralStandardInfinityModelPoint n,
        peripheral_standard_infinity_model_point_fixed n a b,
        (peripheralStandardExteriorBasePath n).trans (peripheralStandardInfinityModelStem n),
        peripheralStandardInfinityModelCircle n,
        peripheral_standard_infinity_model_circle_fixed n a b,
        peripheral_standard_infinity_model_represents n, ?_⟩
      have hi : ¬(a.castSucc ≤ Fin.last (n + 1) ∧ Fin.last (n + 1) ≤ b.castSucc) := by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last]
        omega
      simpa only [if_neg hi] using peripheral_standard_infinity_stem_transport n a b
    · refine ⟨peripheralStandardSmallPoint n j, peripheral_standard_small_point_fixed n a b j,
        peripheralStandardFiniteModelStem a b hab j, peripheralStandardSmallCircle n j,
        peripheral_standard_small_circle_fixed n a b j,
        peripheral_standard_finite_model_represents a b hab j, ?_⟩
      simpa only [Fin.castSucc_le_castSucc_iff] using
        peripheral_standard_finite_model_stem_transport a b hab j
  choose z hz k c hc hrep hh using hdata
  let C : PeripheralStandardIntervalCircles n a b := {
    point := z
    fixed := hz
    stem := k
    circle := c
    circle_fixed := hc
    represents := hrep }
  exact ⟨C, hh⟩

/-- The one positive outer block circle represents the literal two-cut boundary,
including the final regular cut when the block reaches the last finite mark.
Source: Hatcher, Algebraic Topology, §1.1–1.2; Farb–Margalit,
A Primer on Mapping Class Groups, §§9.1–9.2. -/
theorem peripheral_standard_model_boundary_homotopy_aux {n : ℕ} (hn : 1 ≤ n)
    (a b : Fin (n + 1)) (hab : a ≤ b) :
    (peripheralStandardTransportedModelBoundary a b hab).Homotopic
      ((peripheralStandardPath n a.castSucc).trans
        (peripheralStandardPath n b.succ).symm) := by
  have hm := peripheral_standard_model_outer_radius a b hab
  exact (peripheral_nested_loop_transport (peripheralStandardExteriorBasePath n)
    (peripheralStandardModelApproach n a b _ hm.1 hm.2.1 hm.2.2)
    (peripheralStandardGapCircle n a b _ hm.1.le hm.2.1 hm.2.2)).trans
      (peripheral_standard_gap_boundary_comparison a b hab _ hm.1 hm.2.1 hm.2.2)

/-- Annular crossing differences have one common outer factor and retain the
literal interval word on precisely the interior labels.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1, §§9.1–9.2. -/
theorem peripheral_standard_positive_stem_difference_aux {n : ℕ} (hn : 1 ≤ n)
    (a b : Fin (n + 1)) (hab : a ≤ b) :
    ∃ (C : PeripheralStandardIntervalCircles n a b)
      (g : FundamentalGroup
        ((Set.range (peripheralStandardBranch n))ᶜ : Set (OnePoint ℂ))
        (peripheralStandardBase n)),
      ∀ i : Fin (n + 2),
        FundamentalGroup.fromPath
          ⟦(((C.stem i).map (peripheralStandardIntervalTwist n a b).punctured.continuous).cast
            (peripheralStandardIntervalTwist n a b).punctured_base.symm
            (C.fixed i).symm).trans (C.stem i).symm⟧ =
          (if a.castSucc ≤ i ∧ i ≤ b.castSucc then
            peripheralIntervalProduct (peripheralStandardTuple n) a.castSucc b.castSucc
            else 1) * g := by
  obtain ⟨C, hC⟩ := peripheral_standard_model_compatible_stems_aux hn a b hab
  have hB : FundamentalGroup.fromPath
      ⟦peripheralStandardTransportedModelBoundary a b hab⟧ =
      peripheralIntervalProduct (peripheralStandardTuple n) a.castSucc b.castSucc := by
    rw [Quotient.sound (peripheral_standard_model_boundary_homotopy_aux hn a b hab)]
    exact (peripheral_standard_interval_boundary_path n a b hab).symm
  refine ⟨C, FundamentalGroup.fromPath ⟦peripheralStandardModelOuterLoop n a b⟧, ?_⟩
  intro i
  rw [peripheral_stem_prefix_difference (C.stem i) _ _ (hC i)]
  split_ifs with hi
  · rw [peripheral_loop_prefix_product, hB]
  · rw [one_mul]

/-- Standard representatives can be chosen so that each mapped stem differs
by the same outer loop, followed on interior labels by the interval boundary.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1, §§9.1–9.2. -/
theorem peripheral_standard_positive_stem_homotopy_aux {n : ℕ} (hn : 1 ≤ n)
    (a b : Fin (n + 1)) (hab : a ≤ b) :
    ∃ (C : PeripheralStandardIntervalCircles n a b)
      (u : Path (peripheralStandardBase n) (peripheralStandardBase n)),
      ∀ i : Fin (n + 2),
        (((C.stem i).map (peripheralStandardIntervalTwist n a b).punctured.continuous).cast
          (peripheralStandardIntervalTwist n a b).punctured_base.symm
          (C.fixed i).symm).Homotopic
          ((if a.castSucc ≤ i ∧ i ≤ b.castSucc then
            u.trans ((peripheralStandardPath n a.castSucc).trans
              (peripheralStandardPath n b.succ).symm) else u).trans (C.stem i)) := by
  obtain ⟨C, g, hg⟩ := peripheral_standard_positive_stem_difference_aux hn a b hab
  obtain ⟨u, hu⟩ := Quotient.exists_rep g.asHom
  have hu' : FundamentalGroup.fromPath ⟦u⟧ = g := by
    apply CategoryTheory.End.ext
    exact hu
  refine ⟨C, u, ?_⟩
  intro i
  apply peripheral_stem_homotopy_of_difference
  rw [hg i]
  split_ifs with hi
  · rw [peripheral_loop_prefix_product, hu',
      ← peripheral_standard_interval_boundary_path n a b hab]
  · rw [hu', one_mul]

/-- Prefix cancellation gives the inverse-boundary formula for the positive
radial sphere map, retaining a single outer factor. -/
theorem peripheral_standard_positive_crossing {n : ℕ} (hn : 1 ≤ n)
    (a b : Fin (n + 1)) (hab : a ≤ b) :
    ∃ g, ∀ i : Fin (n + 2),
      (peripheralStandardIntervalTwist n a b).induced (peripheralStandardTuple n i) =
        g⁻¹ * (if a.castSucc ≤ i ∧ i ≤ b.castSucc then
          (peripheralIntervalProduct (peripheralStandardTuple n) a.castSucc b.castSucc)⁻¹ *
            peripheralStandardTuple n i *
            peripheralIntervalProduct (peripheralStandardTuple n) a.castSucc b.castSucc
          else peripheralStandardTuple n i) * g := by
  obtain ⟨C, u, h⟩ := peripheral_standard_positive_stem_homotopy_aux hn a b hab
  refine ⟨FundamentalGroup.fromPath ⟦u⟧, ?_⟩
  intro i
  have hd := peripheral_stem_prefix_difference (C.stem i) _ _ (h i)
  have he := (peripheralStandardIntervalTwist n a b).induced_stem_circle
    (C.fixed i) (C.stem i) (C.circle i) (C.circle_fixed i)
  rw [C.represents i] at he
  rw [he]
  erw [hd]
  split_ifs with hi
  · rw [peripheral_loop_prefix_product, ← peripheral_standard_interval_boundary_path n a b hab]
    group
  · rfl

/-- The annular crossing calculation on retained stems, with one common factor.
The equality is invariant under changing representatives of the same peripheral class.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1, §§9.1–9.2;
Theorem 8.8 supplies the surrounding outer-action interpretation. -/
theorem peripheral_standard_interval_crossing_aux {n : ℕ} (hn : 1 ≤ n)
    (s : PeripheralIntervalAction (peripheralStandardTuple n))
    (hr : s.right < Fin.last (n + 1))
    (a b : Fin (n + 1)) (ha : a.castSucc = s.left) (hb : b.castSucc = s.right)
    (C : PeripheralStandardIntervalCircles n a b) :
    let E := peripheralStandardSignedIntervalTwist n a b s.negative
    ∃ g : FundamentalGroup
      ((Set.range (peripheralStandardBranch n))ᶜ : Set (OnePoint ℂ))
      (peripheralStandardBase n),
      ∀ i : Fin (n + 2),
        E.induced (peripheralStandardTuple n i) =
          g⁻¹ * (if s.left ≤ i ∧ i ≤ s.right then
            (if s.negative then
              peripheralIntervalProduct (peripheralStandardTuple n) s.left s.right
              else (peripheralIntervalProduct (peripheralStandardTuple n) s.left s.right)⁻¹) *
              peripheralStandardTuple n i *
              (if s.negative then
                peripheralIntervalProduct (peripheralStandardTuple n) s.left s.right
                else (peripheralIntervalProduct (peripheralStandardTuple n) s.left s.right)⁻¹)⁻¹
            else peripheralStandardTuple n i) * g := by
  obtain ⟨g, hg⟩ := peripheral_standard_positive_crossing hn a b
    (by simpa only [← ha, ← hb, Fin.castSucc_le_castSucc_iff] using s.ordered)
  have hg' : ∀ i, (peripheralStandardIntervalTwist n a b).induced
      (peripheralStandardTuple n i) = g⁻¹ *
        (if s.left ≤ i ∧ i ≤ s.right then
          (peripheralIntervalProduct (peripheralStandardTuple n) s.left s.right)⁻¹ *
            peripheralStandardTuple n i *
            peripheralIntervalProduct (peripheralStandardTuple n) s.left s.right
          else peripheralStandardTuple n i) * g := by
    simpa only [ha, hb] using hg
  cases hs : s.negative
  · refine ⟨g, ?_⟩
    simpa only [peripheralStandardSignedIntervalTwist, hs, Bool.false_eq_true,
      ite_false, inv_inv] using hg'
  · obtain ⟨t, htL, htR, htN⟩ := peripheral_interval_action_exists
      (peripheralStandardTuple n) (peripheral_standard_tuple_product n)
      (peripheral_standard_universal_of_free_finite n (peripheral_standard_finite_universal n))
      s.left s.right s.ordered false
    obtain ⟨h, hh⟩ := peripheral_inverse_crossing_formula
      (peripheralStandardTuple n) (peripheral_standard_tuple_product n)
      (peripheral_standard_universal_of_free_finite n (peripheral_standard_finite_universal n))
      t htN (peripheralStandardIntervalTwist n a b) g
      (by simpa only [htL, htR] using hg')
    refine ⟨h, ?_⟩
    simpa only [peripheralStandardSignedIntervalTwist, hs, ite_true, htL, htR] using hh

end HodgeLean.Foundations.Program.G34Native
