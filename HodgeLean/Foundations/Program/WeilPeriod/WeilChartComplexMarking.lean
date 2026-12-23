module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilChartFiltration
public import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberHodgeDimensions

@[expose] public section

noncomputable section
open scoped TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- An intertwining complex equivalence carries the corresponding eigenspaces onto each other.
Source: linear algebra of intertwining operators. -/
theorem weil_chart_marking_eigenspaces {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (J : V →ₗ[ℂ] V) (K : W →ₗ[ℂ] W) (g : V ≃ₗ[ℂ] W)
    (hJ : ∀ x, g (J x) = -K (g x)) (a : ℂ) :
    (Module.End.eigenspace J (-a)).map g.toLinearMap = Module.End.eigenspace K a := by
  ext y
  simp only [Submodule.mem_map, Module.End.mem_eigenspace_iff, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hi := hJ x
    rw [hx, map_smul] at hi
    apply neg_injective
    simpa only [neg_smul] using hi.symm
  · intro hy
    refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
    apply g.injective
    rw [hJ, map_smul, g.apply_symm_apply, hy]
    simp only [neg_smul]

set_option maxHeartbeats 400000 in
/-- A real polarized action marking gives a balanced variety its retained period coordinate.
Source: van Geemen, LNM 1594, §§5.7–5.11; Birkenhake–Lange, §§1.2–1.3, 2.2. -/
theorem weil_chart_of_complex_marking {n : ℕ} [NeZero n]
    (d : Fin n ⊕ Fin n → ℤ) (r : Fin n ⊕ Fin n → ℝ) (hr : ∀ i, r i ≠ 0)
    (hnorm : ∀ i, (r i : ℂ)^2 * d i = Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i)
    (P : wtr_Variety n) (hP : wtr_PolarizedWeil n P)
    (g : (ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n)) ≃ₗ[ℂ] (ℂ ⊗[ℚ] HQ P.X 1))
    (hJ : ∀ x, g (weil_period_omegaC x) = -(P.W.J.baseChange ℂ) (g x))
    (hE : ∀ x y, (polarizationForm (torusCohomology_cupProductOf P.X)
      hP.nondegenerate).baseChange ℂ (g x) (g y) = (weil_period_E d).baseChange ℂ x y)
    (hsigma : ∀ x, g (b2_conj (weil_period_Lattice (Fin n ⊕ Fin n)) x) =
      HodgeBlocks.sigmaQ _ (g x)) :
    ∃ τ : wtr_Domain n, (weil_period_F r (wtr_toMat n τ)).map g.toLinearMap = b60c_F P := by
  letI := (torusCohomology_cupProductOf P.X).finite
  let F := (b60c_F P).comap g.toLinearMap
  have hm : F.map g.toLinearMap = b60c_F P :=
    Submodule.map_comap_eq_of_surjective g.surjective _
  have hd := weil_member_hodge_dimensions P hP
  have hn : (Module.End.eigenspace weil_period_omegaC
      (-Complex.I * (Real.sqrt 3 : ℂ))).map g.toLinearMap = P.W.Vs := by
    simpa [HodgeBlocks.WeilAction.Vs, HodgeBlocks.WeilAction.omegaC, neg_mul] using
      weil_chart_marking_eigenspaces _ _ g hJ (Complex.I * (Real.sqrt 3 : ℂ))
  have hp : (Module.End.eigenspace weil_period_omegaC
      (Complex.I * (Real.sqrt 3 : ℂ))).map g.toLinearMap = P.W.Vsbar := by
    simpa [HodgeBlocks.WeilAction.Vsbar, HodgeBlocks.WeilAction.omegaC, neg_mul] using
      weil_chart_marking_eigenspaces _ _ g hJ (-(Complex.I * (Real.sqrt 3 : ℂ)))
  have hdim : Module.finrank ℂ F = 2*n := by
    rw [← g.finrank_map_eq F, hm]
    exact hd.1
  have hneg : Module.finrank ℂ ↥(F ⊓ Module.End.eigenspace weil_period_omegaC
      (-Complex.I * (Real.sqrt 3 : ℂ))) = n := by
    rw [← g.finrank_map_eq _, Submodule.map_inf _ g.injective, hm, hn, inf_comm]
    exact hd.2.1
  have hpos : Module.finrank ℂ ↥(F ⊓ Module.End.eigenspace weil_period_omegaC
      (Complex.I * (Real.sqrt 3 : ℂ))) = n := by
    rw [← g.finrank_map_eq _, Submodule.map_inf _ g.injective, hm, hp, inf_comm]
    exact hd.2.2
  have hR : b2_IsRiemannForm (weil_period_Lattice (Fin n ⊕ Fin n)) F (weil_period_E d) := by
    obtain ⟨pol, hpol⟩ := hP.positive
    refine ⟨weil_period_E_alternating d, ?_, ?_⟩
    · intro x hx y hy
      rw [← hE x y, ← hpol]
      exact pol.orthogonal 1 0 1 0 (by decide) (g x) hx (g y) hy
    · intro x hx hx0
      have hne : g x ≠ 0 := by simpa only [map_zero] using g.injective.ne hx0
      have hh := pol.positive 1 0 (by norm_num) (g x) hx hne
      rw [hpol, ← hsigma x, hE x (b2_conj _ x)] at hh
      simpa only [HodgeBlocks.Iexp, sub_zero, zpow_one] using hh
  obtain ⟨τ, hτ⟩ := weil_chart_filtration d r hr hnorm F hdim hneg hpos hR
  exact ⟨τ, hτ ▸ hm⟩

#print axioms weil_chart_marking_eigenspaces
#print axioms weil_chart_of_complex_marking
end HodgeLean.Foundations.Program
