module

public import HodgeLean.Foundations.Library.JointSelected.JointSelectedBase
public import HodgeLean.Foundations.Program.G32Native.PositivePairComponent

@[expose] public section


noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Library.JointSelected
open HodgeLean.Foundations.Program
attribute [local instance] JointSelectedPrefix.inst1 JointSelectedPrefix.inst2 JointSelectedPrefix.inst3 JointSelectedPrefix.inst4 JointSelectedPrefix.inst5 JointSelectedPrefix.inst6 JointSelectedPrefix.inst7 JointSelectedPrefix.inst8 JointSelectedPrefix.inst9 JointSelectedPrefix.inst10 JointSelectedPrefix.inst11 JointSelectedPrefix.inst12 JointSelectedPrefix.inst13 JointSelectedPrefix.inst14 JointSelectedPrefix.inst15 JointSelectedPrefix.inst16 JointSelectedPrefix.inst17 JointSelectedPrefix.inst18 JointSelectedPrefix.inst19 JointSelectedPrefix.inst25 JointSelectedPrefix.inst26 JointSelectedPrefix.inst27 JointSelectedPrefix.inst28 JointSelectedPrefix.inst29
attribute [local instance] JointSelectedBase.inst20 JointSelectedBase.inst21 JointSelectedBase.inst22 JointSelectedBase.inst23 JointSelectedBase.inst24
set_option genInjectivity false in
set_option genSizeOfSpec false in
structure JointSelectedComponent
    {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier}
    (R : JointSelectedPrefix J aut S) (T : JointSelectedBase R)
    (W : Over (Spec ↧ℂ))
    (eFinal : s2b_normalizationOver (T.B (Fin.last R.r)) (T.η (Fin.last R.r)) ≅ W) where
  Q : Over (Spec ↧ℂ)
  [hQ : IsIntegral Q.left]
  eQ : Q ≅ Over.mk (ProjectiveSpace.toBase (Fin (R.P.k + 1)) (Spec ↧ℂ))
  ℓ : Over.mk (ProjectiveSpace.toBase (Fin (R.P.k + 1)) (Spec ↧ℂ)) ⟶ T.B (Fin.last R.r)
  ι : Q ⟶ W
  h_T20_slice_immersion : IsClosedImmersion ℓ.left
  h_T20_component_immersion : IsClosedImmersion ι.left
  h_T20_square : ι ≫ eFinal.inv ≫ s2b_normalizationMap (T.B (Fin.last R.r)) (T.η (Fin.last R.r)) = eQ.hom ≫ ℓ
  h_T20_avoidance : (∀ t, Disjoint (Set.range ℓ.left) (T.D (Fin.last R.r) t).support)
  horbitImmersion : ∀ t : Fin S.m, IsClosedImmersion
    (ι ≫ (End.of (eFinal.inv ≫ T.d (Fin.last R.r) ≫ eFinal.hom) ^ t.val).asHom).left
  horbitDisjoint : ∀ s t : Fin S.m, s ≠ t → Disjoint
    (Set.range (ι ≫ (End.of (eFinal.inv ≫ T.d (Fin.last R.r) ≫ eFinal.hom) ^ s.val).asHom).left)
    (Set.range (ι ≫ (End.of (eFinal.inv ≫ T.d (Fin.last R.r) ≫ eFinal.hom) ^ t.val).asHom).left)
  horbitUnion : (eFinal.inv ≫ s2b_normalizationMap (T.B (Fin.last R.r)) (T.η (Fin.last R.r))).left ⁻¹'
    Set.range ℓ.left = ⋃ t : Fin S.m,
      Set.range (ι ≫ (End.of (eFinal.inv ≫ T.d (Fin.last R.r) ≫ eFinal.hom) ^ t.val).asHom).left

/-- Retain the actual final paired component and its disjoint exhaustive deck orbit. -/
theorem jointSelectedComponent_exists
    {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier}
    (R : JointSelectedPrefix J aut S) (T : JointSelectedBase R)
    (W : Over (Spec ↧ℂ))
    (eFinal : s2b_normalizationOver (T.B (Fin.last R.r)) (T.η (Fin.last R.r)) ≅ W)
    (hNonempty : g32p_exponents S ≠ []) : Nonempty (JointSelectedComponent R T W eFinal) := by
  have hlen := Fintype.card_congr R.σ
  simp only [Fintype.card_fin] at hlen
  have hexp : (g32p_exponents S).length ≠ 0 := by
    intro hzero
    exact hNonempty (List.length_eq_zero_iff.mp hzero)
  have hr : 0 < R.r := by omega
  obtain ⟨Q, hQ, eQ, ℓ, ι, hℓ, hι, hsquare, havoid, himm, hdis, hunion⟩ :=
    g32w_t4_positive_pair_component S R.Y R.Z R.W₀ R.B₀ R.hdimY R.hdimZ R.a R.e R.ha1 R.hamul R.hinj R.p₀ R.hp₀ R.hpsurj R.hporbit R.C R.eY R.hpointAction R.r R.σ R.y R.rot R.hrot R.hy R.hbranch R.hexp R.hpair R.h R.hh R.q₀ R.hqsurj R.hqinv R.hq R.γ R.hγsurj R.hγinv R.hγ R.β₀ R.hβ₀ R.d₀ R.hd₀ R.hgenerator T.B T.e₀ T.b T.D T.hD₀ T.htransform T.hcartier T.hblowup T.η T.hη₀ T.hη T.eW T.heW T.hgeneric T.w T.hw T.d T.hd T.hdinit T.hdw T.horder R.C₀ J aut R.P R.qC R.jC R.eC R.eZ R.hqC R.hpC R.hχ R.hjC R.primitive R.hprimitive R.hscalar R.hrank R.hselected R.hgenus hr W eFinal
  exact ⟨{
    Q := Q, hQ := hQ, eQ := eQ, ℓ := ℓ, ι := ι
    h_T20_slice_immersion := hℓ, h_T20_component_immersion := hι
    h_T20_square := hsquare, h_T20_avoidance := havoid
    horbitImmersion := himm, horbitDisjoint := hdis, horbitUnion := hunion }⟩

#print axioms jointSelectedComponent_exists
end HodgeLean.Foundations.Library.JointSelected
