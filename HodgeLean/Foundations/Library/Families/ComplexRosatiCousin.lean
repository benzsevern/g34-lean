module

public import HodgeLean.Foundations.CechExponential
public import HodgeLean.Foundations.SeveralVariableDbar
public import HodgeLean.Foundations.AnalyticDivisorAlgebraic2

/-! # The multiplicative Cousin problem on affine complex space

Tool for the step R2(b): a multiplicative holomorphic cocycle
on an open cover of `ℂⁿ`, indexed by any type, is a coboundary (`exists_multiplicative_cousin`).
Assembled from main's `cech_exponential_trivialization` (logarithms after a convex refinement)
and `dbar_cousin_additive` (the additive Cousin problem on `ℂⁿ`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace HodgeLean.Foundations.Library.Families.ComplexRosatiCousin

/-- **The multiplicative Cousin problem on `ℂⁿ`.** Holomorphic nowhere-zero functions `g i j` on the
overlaps of an open cover of `ℂⁿ` with `g i j · g j k = g i k` are a coboundary: there are
holomorphic nowhere-zero `h i` on the members with `h j = g i j · h i` on overlaps. Source:
Gunning–Rossi, *Analytic Functions of Several Complex Variables* (1965), Ch. VIII (the exponential
sequence and the second Cousin problem on `ℂⁿ`), citation not checked against the text; main's
`cech_exponential_trivialization` and `dbar_cousin_additive`. -/
theorem exists_multiplicative_cousin {n : ℕ} {ι : Type*} (D : ι → Set (Fin n → ℂ))
    (hD : ∀ i, IsOpen (D i)) (hcov : ∀ z, ∃ i, z ∈ D i)
    (g : ι → ι → (Fin n → ℂ) → ℂ) (hg : ∀ i j, DifferentiableOn ℂ (g i j) (D i ∩ D j))
    (hg0 : ∀ i j z, z ∈ D i → z ∈ D j → g i j z ≠ 0)
    (hgc : ∀ i j k z, z ∈ D i → z ∈ D j → z ∈ D k → g i j z * g j k z = g i k z) :
    ∃ h : ι → (Fin n → ℂ) → ℂ, (∀ i, DifferentiableOn ℂ (h i) (D i)) ∧
      (∀ i z, z ∈ D i → h i z ≠ 0) ∧
        ∀ i j z, z ∈ D i → z ∈ D j → h j z = g i j z * h i z := by
  classical
  choose c hc using hcov
  have hdiag : ∀ i z, z ∈ D i → g i i z = 1 := by
    intro i z hz
    have h := hgc i i i z hz hz hz
    exact mul_left_cancel₀ (hg0 i i z hz hz) (h.trans (mul_one _).symm)
  obtain ⟨V, r, a, hV, hpV, hVU, ha, ha0, hac, hexp⟩ :=
    HodgeLean.Foundations.cech_exponential_trivialization n (fun p ↦ D (c p))
      (fun p ↦ hD (c p)) hc (fun p q ↦ g (c p) (c q))
      (fun p q ↦ AnalyticDivisorAlgebraic2.spec_analyticOnNhd_of_differentiableOn
        ((hD (c p)).inter (hD (c q))) (hg (c p) (c q)))
      (fun p q z hz ↦ hg0 (c p) (c q) z hz.1 hz.2) (fun p z hz ↦ hdiag (c p) z hz)
      (fun p q t z hz ↦ hgc (c p) (c q) (c t) z hz.1.1 hz.1.2 hz.2)
  obtain ⟨b, hb, hab⟩ := HodgeLean.Foundations.dbar_cousin_additive n V hV hpV a ha ha0 hac
  have hmem : ∀ p z, z ∈ V p → z ∈ D (c (r p)) := fun p z hz ↦ hVU p hz
  have hH : ∀ p q z, z ∈ V p → z ∈ V q →
      Complex.exp (b q z) = g (c (r p)) (c (r q)) z * Complex.exp (b p z) := by
    intro p q z hp hq
    have h1 : a p q z = b q z - b p z := hab p q z ⟨hp, hq⟩
    have h2 : Complex.exp (a p q z) = g (c (r p)) (c (r q)) z := hexp p q z ⟨hp, hq⟩
    rw [← h2, ← Complex.exp_add, h1, sub_add_cancel]
  let h : ι → (Fin n → ℂ) → ℂ := fun i z ↦ g (c (r z)) i z * Complex.exp (b z z)
  have hloc : ∀ i p z, z ∈ D i → z ∈ V p →
      h i z = g (c (r p)) i z * Complex.exp (b p z) := by
    intro i p z hi hp
    change g (c (r z)) i z * Complex.exp (b z z) = _
    rw [hH p z z hp (hpV z), ← mul_assoc,
      mul_comm (g (c (r z)) i z) (g (c (r p)) (c (r z)) z),
      hgc _ _ _ z (hmem p z hp) (hmem z z (hpV z)) hi]
  refine ⟨h, fun i z hz ↦ ?_, fun i z hz ↦ ?_, fun i j z hi hj ↦ ?_⟩
  · have hnhds : D i ∩ V z ∈ 𝓝 z := ((hD i).inter (hV z)).mem_nhds ⟨hz, hpV z⟩
    have hg' : DifferentiableAt ℂ (g (c (r z)) i) z :=
      (hg _ _).differentiableAt (((hD _).inter (hD i)).mem_nhds ⟨hmem z z (hpV z), hz⟩)
    have hb' : DifferentiableAt ℂ (b z) z := ((hb z) z (hpV z)).differentiableAt
    have hd : DifferentiableAt ℂ (fun w ↦ g (c (r z)) i w * Complex.exp (b z w)) z :=
      hg'.mul hb'.cexp
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hnhds] with w hw
    exact hloc i z w hw.1 hw.2
  · exact mul_ne_zero (hg0 _ _ z (hmem z z (hpV z)) hz) (Complex.exp_ne_zero _)
  · rw [hloc j z z hj (hpV z), hloc i z z hi (hpV z), ← mul_assoc,
      mul_comm (g i j z) (g (c (r z)) i z), hgc _ _ _ z (hmem z z (hpV z)) hi hj]

end HodgeLean.Foundations.Library.Families.ComplexRosatiCousin

end

#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCousin.exists_multiplicative_cousin
