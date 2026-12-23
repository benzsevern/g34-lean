module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyOuterDataProofs

/-! # The split of unit i.2a (outer data of the reference fibre)
Implication from a Hurwitz family atlas (`HurwitzFamilyAtlas`, unit i.1) with compact fibres to
the three inputs from which `HurwitzFamilyAtlas.exists_outerData` (unit i.2a) is assembled
(`HurwitzFamilyPlumbingProofs.exists_outerData_aux`, whose body is written):
* the points of a fibre over the branch values form a finite set (`ramification_finite`);
* for `6ρ`-separated branch values, the cover map of the fibre is a covering over each punctured
  disc `D(p (β c) j, 3ρ) ∖ {p (β c) j}` (`disc_covering`);
* given that covering, the component through a point over `p (β c) j` of the preimage of the
  disc carries a root coordinate `u` of the maximal atlas, with `f_c = p (β c) j + uⁿ` and image
  the disc `‖u‖ⁿ < 3ρ` (`disc_root_of_covering`).
The outer pieces need no input: the charts of the fibre restricted to the outer region of radius
`ρ/2` cover the closure of the outer region of radius `ρ`. -/

public section

noncomputable section

open scoped Manifold ContDiff Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

namespace HodgeLean.Foundations.Program.HurwitzFamilyAtlas

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ} {f : ∀ b, C b → OnePoint ℂ}
    {σ : X → OnePoint ℂ} {p : E → Fin r → ℂ}

/-- **Finitely many points over the branch values (split of unit i.2a).** In a compact fibre of a
Hurwitz family atlas, the points over the branch values form a finite set: the set is closed, and
each of its points is the only one in its moving power chart that lies over a branch value
(there `σ = p + wⁿ`, so `w = 0`).
Source: `HurwitzFamilyAtlas.power_chart`, `HolomorphicFamilyAtlas.fibred`; Mathlib
`IsCompact.elim_nhds_subcover`; Forster, *Lectures on Riemann Surfaces*, §4.23 (branch points of a
proper map are discrete; citation not checked against the text). -/
theorem HurwitzFamilyAtlas.ramification_finite [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) :
    {x : C c | ∃ j, f c x = (p (β c) j : OnePoint ℂ)}.Finite :=
  HurwitzFamilyOuterDataProofs.ramification_finite_aux A c

example [∀ b, CompactSpace (C b)] (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) :
    Finite {x : C c // ∃ j, f c x = (p (β c) j : OnePoint ℂ)} :=
  (A.ramification_finite c).to_subtype

/-- **The cover map is a covering over each punctured branch disc (split of unit i.2a).** For `6ρ`-separated branch values of `C c`, the punctured disc
`D(p (β c) j, 3ρ) ∖ {p (β c) j}` contains no branch value, so over it `f_c` is a local homeomorphism
(`unramified`, holomorphic) and closed with finite fibres (compact fibre), hence a covering map on
it. Source: Forster, *Lectures on Riemann Surfaces*, §4.22 (a proper local homeomorphism is a
covering; citation not checked against the text); Mathlib
`IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn`; the G32 instance `rf7_covering`
(`RelativeFrameFamily.lean`). -/
theorem HurwitzFamilyAtlas.disc_covering [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) (j : Fin r) :
    IsCoveringMapOn (f c) ((((↑) : ℂ → OnePoint ℂ) '' Metric.ball (p (β c) j) (3 * ρ)) \
      {((p (β c) j : ℂ) : OnePoint ℂ)}) :=
  HurwitzFamilyOuterDataProofs.disc_covering_aux A c hρ hsep j

/-- The covering is not vacuous: the point `p (β c) j + ρ` of the punctured disc is evenly
covered. -/
example [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) (j : Fin r) :
    IsEvenlyCovered (f c) ((p (β c) j + ρ : ℂ) : OnePoint ℂ)
      (f c ⁻¹' {((p (β c) j + ρ : ℂ) : OnePoint ℂ)}) := by
  have hm : dist (p (β c) j + ρ) (p (β c) j) < 3 * ρ := by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    linarith
  have hne : ((p (β c) j + ρ : ℂ) : OnePoint ℂ) ≠ ((p (β c) j : ℂ) : OnePoint ℂ) := by
    intro h
    have h1 := OnePoint.coe_injective h
    have h2 : (ρ : ℂ) = 0 := by linear_combination h1
    exact hρ.ne' (Complex.ofReal_eq_zero.1 h2)
  exact A.disc_covering c hρ hsep j _ ⟨⟨_, hm, rfl⟩, hne⟩

/-- **The root coordinate on a branch disc (split of unit i.2a).** Given the covering
of `disc_covering`, the component through a point `x` over `p (β c) j` of the preimage of
`D(p (β c) j, 3ρ)` is the source of a chart `u` of the maximal atlas of `C c` with image the disc
`‖u‖ⁿ < 3ρ` (`n ≥ 1`, the local degree) and `f_c = p (β c) j + uⁿ` on it: a connected finite
covering of a punctured disc is `w ↦ wⁿ`, and the single point over the centre fills it in. Source:
Forster, *Lectures on Riemann Surfaces*, Thm. 2.1 (local form `z ↦ zⁿ`) and Thm. 5.10 (coverings of
a punctured disc; citation not checked against the text); the G32 body of
`rf7_base_root_of_covering` (`RelativeFrameFamilyBase.lean`); weil-qsqrt3 v1.5, §8.1, proof of Lemma
8.1, TeX l. 472 (checked against source). -/
theorem HurwitzFamilyAtlas.disc_root_of_covering [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) (x : C c) (j : Fin r)
    (hx : f c x = (p (β c) j : OnePoint ℂ))
    (hcov : IsCoveringMapOn (f c) ((((↑) : ℂ → OnePoint ℂ) '' Metric.ball (p (β c) j) (3 * ρ)) \
      {((p (β c) j : ℂ) : OnePoint ℂ)})) :
    ∃ (n : ℕ) (u : OpenPartialHomeomorph (C c) ℂ), 1 ≤ n ∧
      u ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (C c) ∧
      u.source = connectedComponentIn
        (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (p (β c) j) (3 * ρ))) x ∧
      u.target = {w : ℂ | ‖w‖ ^ n < 3 * ρ} ∧
      ∀ y ∈ u.source, f c y = ((p (β c) j + u y ^ n : ℂ) : OnePoint ℂ) :=
  HurwitzFamilyOuterDataProofs.disc_root_of_covering_aux A c hρ hsep x j hx hcov

/-- The root coordinate vanishes only over the centre: `f_c = p (β c) j + uⁿ` with `n ≥ 1`, so
`x` (over the centre) has `u x = 0`, and the chart is not the constant junk value. -/
example [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) (x : C c) (j : Fin r)
    (hx : f c x = (p (β c) j : OnePoint ℂ)) :
    ∃ (n : ℕ) (u : OpenPartialHomeomorph (C c) ℂ), 1 ≤ n ∧ x ∈ u.source ∧ u x = 0 := by
  obtain ⟨n, u, hn, -, hus, -, hup⟩ := A.disc_root_of_covering c hρ hsep x j hx
    (A.disc_covering c hρ hsep j)
  have hxs : x ∈ u.source := by
    rw [hus]
    refine mem_connectedComponentIn ⟨(p (β c) j), Metric.mem_ball_self (by positivity), hx.symm⟩
  refine ⟨n, u, hn, hxs, ?_⟩
  have h := hup x hxs
  rw [hx] at h
  have h' : u x ^ n = 0 := by
    have h3 := OnePoint.coe_injective h
    linear_combination -h3
  exact (pow_eq_zero_iff (Nat.one_le_iff_ne_zero.1 hn)).1 h'

#print axioms HurwitzFamilyAtlas.ramification_finite
#print axioms HurwitzFamilyAtlas.disc_covering
#print axioms HurwitzFamilyAtlas.disc_root_of_covering

end HodgeLean.Foundations.Program.HurwitzFamilyAtlas
