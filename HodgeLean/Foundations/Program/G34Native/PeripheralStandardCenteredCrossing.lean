module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardAnnulusGap
public import HodgeLean.Foundations.Program.G34Native.PeripheralAnnulusCrossingPath
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalTwist

@[expose] public section

/-! # Centered crossings mapped into the full standard punctured sphere -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Translation back to the standard sphere avoids every finite mark and infinity. -/
def peripheralStandardCenteredInclusion (n : ℕ) (a b : Fin (n + 1)) :
    C({z : ℂ // z ∉ Set.range (fun j : Fin (n + 1) =>
        (peripheralStandardMark n j : ℂ) - peripheralStandardIntervalCenter n a b)},
      {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)}) where
  toFun z := ⟨((z.val + peripheralStandardIntervalCenter n a b : ℂ) : OnePoint ℂ), by
    rintro ⟨j, hj⟩
    by_cases h : j.val < n + 1
    · rw [peripheralStandardBranch, dif_pos h] at hj
      apply z.property
      refine ⟨⟨j.val, h⟩, ?_⟩
      have he := OnePoint.coe_injective hj
      change (peripheralStandardMark n ⟨j.val, h⟩ : ℂ) -
        peripheralStandardIntervalCenter n a b = z.val
      rw [he]
      ring
    · rw [peripheralStandardBranch, dif_neg h] at hj
      exact OnePoint.coe_ne_infty _ hj.symm⟩
  continuous_toFun := (OnePoint.continuous_coe.comp
    (continuous_subtype_val.add_const _)).subtype_mk _

/-- A centered annular crossing retains its homotopy in the full complement,
including avoidance of the puncture at infinity and all exterior marks.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1, annular twists;
Hatcher, Algebraic Topology, §1.1, mapping path homotopies. -/
theorem peripheral_standard_centered_crossing (n : ℕ) (a b : Fin (n + 1))
    {x y : {z : ℂ // z ∉ Set.range (fun j : Fin (n + 1) =>
      (peripheralStandardMark n j : ℂ) - peripheralStandardIntervalCenter n a b)}}
    (p : Path x y)
    (hp : ∀ u,
      peripheralIntervalInner (peripheralStandardIntervalRadius a b)
          (peripheralStandardIntervalBaseRadius n a b) ≤ ‖(p u : ℂ)‖ ∧
      ‖(p u : ℂ)‖ ≤ peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
          (peripheralStandardIntervalBaseRadius n a b))
    (hx : peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b) ≤ ‖(x : ℂ)‖)
    (hy : ‖(y : ℂ)‖ ≤ peripheralIntervalInner (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b)) :
    let J := peripheralStandardCenteredInclusion n a b
    ∃ (q : Path (J x) (J y)) (c : Path (J y) (J y)),
      (∀ u, (q u : OnePoint ℂ) =
        (peripheralStandardIntervalTwist n a b).sphere (J (p u))) ∧
      (∀ t, (c t : OnePoint ℂ) =
        ((Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) *
          (y : ℂ) + peripheralStandardIntervalCenter n a b : ℂ) : OnePoint ℂ)) ∧
      ((p.map J.continuous).trans c).Homotopic q := by
  let J := peripheralStandardCenteredInclusion n a b
  obtain ⟨q, c, hq, hc, hh⟩ := peripheral_annulus_crossing_path
    (Set.range (fun j : Fin (n + 1) =>
      (peripheralStandardMark n j : ℂ) - peripheralStandardIntervalCenter n a b))
    (peripheral_interval_radii (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b)).2.1
    (peripheral_standard_annulus_mark_set n a b)
    p hp hx hy
  refine ⟨q.map J.continuous, c.map J.continuous, ?_, ?_, ?_⟩
  · intro u
    apply (peripheralStandardIntervalCoordinate n a b).injective
    rw [peripheral_standard_interval_twist_coordinate]
    change (((q u : ℂ) + peripheralStandardIntervalCenter n a b -
      peripheralStandardIntervalCenter n a b : ℂ) : OnePoint ℂ) =
      peripheralRadialSphere _ _
        (((p u : ℂ) + peripheralStandardIntervalCenter n a b -
          peripheralStandardIntervalCenter n a b : ℂ) : OnePoint ℂ)
    simp only [add_sub_cancel_right]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) (hq u)
  · intro t
    change (((c t : ℂ) + peripheralStandardIntervalCenter n a b : ℂ) : OnePoint ℂ) = _
    rw [hc t]
  · simpa only [Path.map_trans] using hh.map J

#print axioms peripheralStandardCenteredInclusion
#print axioms peripheral_standard_centered_crossing
end HodgeLean.Foundations.Program.G34Native
