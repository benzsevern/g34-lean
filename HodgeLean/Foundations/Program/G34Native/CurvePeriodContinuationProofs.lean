module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.CurvePeriodContinuationDefs

import HodgeLean.Foundations.Program.G34Native.CurveSingularDeckNaturality

noncomputable section
open CategoryTheory AlgebraicTopology.Singular

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
public theorem curvePeriodContinuation_flat_aux
    {B : Type*} [TopologicalSpace B] {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (hP : ∀ b (γ : b3_SmoothLoop ℂ (D b).C),
      P b (b6m_loopClass (D b).C γ) = b3_latticePeriod ℂ (D b).C γ)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hdeck : ∀ {b c} (p : Path.Homotopic.Quotient b c) (g : G) (x : (D b).C),
      move p (g • x) = g • move p x) :
    let L := curvePeriodContinuation D P move hid hcomp
    ∀ {b c} (p : Path.Homotopic.Quotient b c) (g : G) (x : L.fiber b),
      L.transport p (curvePeriodLinearAction (D b) g x) =
        curvePeriodLinearAction (D c) g (L.transport p x) := by
  intro L b c p g x
  let deck (a : B) : TopCat.of (D a).C ⟶ TopCat.of (D a).C :=
    TopCat.ofHom ⟨fun y ↦ g • y, ((D a).holomorphic_action g).continuous⟩
  let path : TopCat.of (D b).C ⟶ TopCat.of (D c).C :=
    TopCat.ofHom ⟨move p, (move p).continuous⟩
  have hmark (a : B) (z : b6m_H1 (D a).C) :
      P a z = (b6m_period_comparison (D a).C).choose z := by
    have hmaps : (P a).toLinearMap =
        (b6m_period_comparison (D a).C).choose.toLinearMap := by
      apply b6m_homology_linearMap_ext (D a).C
      intro γ
      exact (hP a γ).trans ((b6m_period_comparison (D a).C).choose_spec γ).symm
    exact LinearMap.congr_fun hmaps z
  have haction (a : B) (z : b6m_H1 (D a).C) :
      P a (homologyMap ℤ 1 (deck a) z) = curvePeriodLinearAction (D a) g (P a z) := by
    rw [hmark a (homologyMap ℤ 1 (deck a) z), hmark a z]
    exact curvePeriodMark_deck (D a) g z
  have hsquare : deck b ≫ path = path ≫ deck c := by
    apply TopCat.ext
    exact hdeck p g
  have hhomology (z : b6m_H1 (D b).C) :
      homologyMap ℤ 1 path (homologyMap ℤ 1 (deck b) z) =
        homologyMap ℤ 1 (deck c) (homologyMap ℤ 1 path z) := by
    rw [← LinearMap.comp_apply, ← homologyMap_comp, hsquare,
      homologyMap_comp, LinearMap.comp_apply]
  obtain ⟨z, rfl⟩ := (P b).surjective x
  change P c (homologyMap ℤ 1 path ((P b).symm (curvePeriodLinearAction (D b) g (P b z)))) =
    curvePeriodLinearAction (D c) g (P c (homologyMap ℤ 1 path ((P b).symm (P b z))))
  rw [← haction b, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    hhomology, haction c]

end HodgeLean.Foundations.Program.G34Native
