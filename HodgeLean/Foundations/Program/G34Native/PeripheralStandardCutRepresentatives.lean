module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardCutCoordinates
public import HodgeLean.Foundations.Program.G34Native.PeripheralCutReplacement

@[expose] public section

/-! # Geometric cut representatives of the actual adjacent standard arcs -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The finite adjacent-arc classes in the negative affine coordinate. -/
def peripheralStandardAffineTuple (n : ℕ) :
    Fin (n + 1) → FundamentalGroup
      {z : ℂ // z ∉ Set.range (peripheralStandardAffineMark n)} (peripheralStandardAffineBase n) :=
  fun i => FundamentalGroup.fromPath
    ⟦(peripheralStandardAffinePath n i.castSucc).trans (peripheralStandardAffinePath n i.succ).symm⟧

/-- The inverse adjacent-arc class has actual left-to-right cut representatives,
with initial paths in the downward slit domain and middle path in the isolated strip. -/
theorem peripheral_standard_cut_representatives (n : ℕ) (i : Fin (n + 1)) :
    ∃ (p q : {z : ℂ // z ∉ Set.range (peripheralStandardAffineMark n)})
      (α : Path (peripheralStandardAffineBase n) p) (d : Path p q)
      (β : Path q (peripheralStandardAffineBase n)),
      (∀ t b, b ∈ Set.range (peripheralStandardAffineMark n) →
        (α t : ℂ).re = b.re → (α t : ℂ).im < b.im) ∧
      (∀ t, |(d t : ℂ).re - (peripheralStandardAffineMark n i).re| < 3 / 4 ∧
        (peripheralStandardAffineMark n i).im < (d t : ℂ).im) ∧
      (∀ t b, b ∈ Set.range (peripheralStandardAffineMark n) →
        (β t : ℂ).re = b.re → (β t : ℂ).im < b.im) ∧
      (p : ℂ).re < (peripheralStandardAffineMark n i).re ∧
      (peripheralStandardAffineMark n i).re < (q : ℂ).re ∧
      FundamentalGroup.fromPath ⟦(α.trans d).trans β⟧ = (peripheralStandardAffineTuple n i)⁻¹ := by
  let P := peripheralStandardAffinePath n i.succ
  let Q := peripheralStandardAffinePath n i.castSucc
  let u := peripheralStandardCutTime n
  obtain ⟨lP, uP, hlP, huP, hP⟩ := peripheral_split_path P u
  obtain ⟨lQ, uQ, hlQ, huQ, hQ⟩ := peripheral_split_path Q u
  rcases peripheral_standard_cut_endpoints n i with ⟨hRim, hLim, hRpos, hRlt, hLgt, hLneg⟩
  have hp : |(P u : ℂ).re - (peripheralStandardAffineMark n i).re| < 3 / 4 ∧
      (peripheralStandardAffineMark n i).im < (P u : ℂ).im := by
    rw [peripheral_standard_affine_mark_im]
    exact ⟨abs_lt.mpr ⟨hLgt, by linarith⟩, hLim⟩
  have hq : |(Q u : ℂ).re - (peripheralStandardAffineMark n i).re| < 3 / 4 ∧
      (peripheralStandardAffineMark n i).im < (Q u : ℂ).im := by
    rw [peripheral_standard_affine_mark_im]
    exact ⟨abs_lt.mpr ⟨by linarith, hRlt⟩, hRim⟩
  obtain ⟨d, hd⟩ := peripheral_upper_strip_path
    (Set.range (peripheralStandardAffineMark n)) (Set.finite_range _)
    (peripheralStandardAffineMark n i) (3 / 4) (by norm_num)
    (peripheral_standard_affine_strip_isolates n i) (P u) (Q u) hp hq
  have hPu (t : unitInterval) : 0 < (uP t : ℂ).im := by
    obtain ⟨s, hs, hval⟩ := huP t
    rw [hval]
    change 0 < (peripheralStandardAffinePath n i.succ s : ℂ).im
    rw [peripheral_standard_affine_path_im]
    have hs' : (u : ℝ) ≤ s := hs
    have ht := peripheral_standard_cut_time_half n
    change (1 / 2 : ℝ) < u at ht
    linarith
  have hQu (t : unitInterval) : 0 < (uQ t : ℂ).im := by
    obtain ⟨s, hs, hval⟩ := huQ t
    rw [hval]
    change 0 < (peripheralStandardAffinePath n i.castSucc s : ℂ).im
    rw [peripheral_standard_affine_path_im]
    have hs' : (u : ℝ) ≤ s := hs
    have ht := peripheral_standard_cut_time_half n
    change (1 / 2 : ℝ) < u at ht
    linarith
  have hupper (t : unitInterval) : 0 < ((uP.trans uQ.symm) t : ℂ).im := by
    have hm : (uP.trans uQ.symm) t ∈ Set.range uP ∪ Set.range uQ := by
      rw [← Path.symm_range uQ, ← Path.trans_range]
      exact ⟨t, rfl⟩
    rcases hm with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]; exact hPu s
    · rw [← hs]; exact hQu s
  have hhom : (uP.trans uQ.symm).Homotopic d := by
    apply peripheral_upper_paths_homotopic (Set.range (peripheralStandardAffineMark n))
    · rintro z ⟨j, rfl⟩
      exact peripheral_standard_affine_mark_im n j
    · exact fun t _ _ => hupper t
    · intro t _ _
      have h := (hd t).2
      rw [peripheral_standard_affine_mark_im] at h
      exact h
  have H := peripheral_split_adjacent_loop P Q lP uP lQ uQ d hP hQ hhom
  refine ⟨P u, Q u, lP, d, lQ.symm, ?_, hd, ?_, ?_, ?_, ?_⟩
  · intro t b hb hre
    obtain ⟨j, rfl⟩ := hb
    obtain ⟨s, hs, hval⟩ := hlP t
    rw [hval] at hre ⊢
    exact peripheral_standard_cut_initial_slit n i.succ s hs j hre
  · intro t b hb hre
    obtain ⟨j, rfl⟩ := hb
    obtain ⟨s, hs, hval⟩ := hlQ (unitInterval.symm t)
    change (lQ (unitInterval.symm t) : ℂ).re = _ at hre
    change (lQ (unitInterval.symm t) : ℂ).im < _
    rw [hval] at hre ⊢
    exact peripheral_standard_cut_initial_slit n i.castSucc s hs j hre
  · linarith
  · linarith
  · calc
      FundamentalGroup.fromPath ⟦(lP.trans d).trans lQ.symm⟧ =
          FundamentalGroup.fromPath ⟦P.trans Q.symm⟧ :=
        congrArg FundamentalGroup.fromPath (Quotient.sound H.symm)
      _ = (peripheralStandardAffineTuple n i)⁻¹ := by
        change FundamentalGroup.fromPath ⟦P.trans Q.symm⟧ =
          FundamentalGroup.fromPath ⟦(Q.trans P.symm).symm⟧
        rw [Path.trans_symm, Path.symm_symm]

#print axioms peripheralStandardAffineTuple
#print axioms peripheral_standard_cut_representatives
end HodgeLean.Foundations.Program.G34Native
