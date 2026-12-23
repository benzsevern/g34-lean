module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.JacobianIntegralDeckSumDefs
import HodgeLean.Foundations.Program.PrymSelectedRealizationIntegralProjectorInterfaces

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace HodgeLean.Foundations
open Program
attribute [local irreducible] b5_model b2_abelianF b5_periodEquiv

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem curveJacobian_integralDeckSum_period_aux
    {G : Type} [Group G] [Fintype G]
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [MulAction G C]
    (ha : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C => g • x))
    (a : G → ℤ)
    (f : G → AbelianEnd (curveJacobian C).X)
    (hf : ∀ g, homPullback (f g).hom 1 = curveJacobianRepresentation C ha g)
    (x : HQ (curveJacobian C).X 1)
    (l : b2_abelianLattice (curveJacobian C).X) :
    let e := curveJacobian_mark C
    abelianPeriod (curveJacobian C).X
        (abelianEndAction (curveJacobian C).X (curveJacobianIntegralDeckSum C a f) x) l =
      abelianPeriod (curveJacobian C).X x (e (b4_groupEnd ℂ a (e.symm l))) := by
  let X := (curveJacobian C).X
  letI : GrpObj X := (curveJacobian C).group
  letI : IsCommMonObj X := (curveJacobian C).commutative
  letI : IsIntegral X.left := (curveJacobian C).integral
  letI : Smooth X.hom := (curveJacobian C).smooth
  letI : IsProjective X.hom := (curveJacobian C).projective
  let e := curveJacobian_mark C
  let M := curveJacobian_h1 C
  obtain ⟨v, rfl⟩ := e.surjective l
  change abelianPeriod X (homPullback (curveJacobianIntegralDeckSum C a f).hom 1 x) (e v) =
    abelianPeriod X x (e (b4_groupEnd ℂ a (e.symm (e v))))
  rw [e.symm_apply_apply]
  have period_eq (y : HQ X 1) (w : b3_periodLattice ℂ C) :
      M y w = abelianPeriod X y (e w) :=
    Classical.choose_spec (spec_abelianPeriod_equiv X) y (e w)
  rw [← period_eq, ← period_eq]
  have pullback_sum :
      homPullback (curveJacobianIntegralDeckSum C a f).hom 1 =
        ∑ g, (a g : ℚ) • homPullback (f g⁻¹).hom 1 := by
    unfold curveJacobianIntegralDeckSum
    rw [g32y_abelianEnd_sum_hom]
    exact g32y_homPullback_prod X (fun g : G => (f g⁻¹).hom) a
  have deck_eval (g : G) :
      M (homPullback (f g⁻¹).hom 1 x) v = M x (b4_latticeAct ℂ g v) := by
    rw [hf g⁻¹]
    change M (M.symm (b63g_precomp (b4_latticeAct ℂ (g⁻¹)⁻¹) (M x))) v = _
    rw [LinearEquiv.apply_symm_apply, inv_inv]
    rfl
  rw [pullback_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, b4_groupEnd, map_zsmul,
    deck_eval, Int.cast_smul_eq_zsmul]

#print axioms curveJacobian_integralDeckSum_period_aux

end HodgeLean.Foundations
