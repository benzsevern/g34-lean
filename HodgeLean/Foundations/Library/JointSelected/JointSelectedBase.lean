module

public import HodgeLean.Foundations.Library.JointSelected.JointSelectedPrefix

@[expose] public section


noncomputable section
set_option maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Library.JointSelected
open HodgeLean.Foundations.Program
attribute [local instance] JointSelectedPrefix.inst1 JointSelectedPrefix.inst2 JointSelectedPrefix.inst3 JointSelectedPrefix.inst4 JointSelectedPrefix.inst5 JointSelectedPrefix.inst6 JointSelectedPrefix.inst7 JointSelectedPrefix.inst8 JointSelectedPrefix.inst9 JointSelectedPrefix.inst10 JointSelectedPrefix.inst11 JointSelectedPrefix.inst12 JointSelectedPrefix.inst13 JointSelectedPrefix.inst14 JointSelectedPrefix.inst15 JointSelectedPrefix.inst16 JointSelectedPrefix.inst17 JointSelectedPrefix.inst18 JointSelectedPrefix.inst19 JointSelectedPrefix.inst25 JointSelectedPrefix.inst26 JointSelectedPrefix.inst27 JointSelectedPrefix.inst28 JointSelectedPrefix.inst29
set_option genInjectivity false in
set_option genSizeOfSpec false in
structure JointSelectedBase {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier}
    (R : JointSelectedPrefix J aut S) where
  B : Fin (R.r + 1) → Over (Spec ↧ℂ)
  [inst20 : ∀ i, IsIntegral (B i).left]
  [inst21 : ∀ i, Smooth (B i).hom]
  [inst22 : ∀ i, IsProjective (B i).hom]
  e₀ : B 0 ≅ R.B₀
  b : ∀ i : Fin R.r, B i.succ ⟶ B i.castSucc
  D : ∀ i, Fin (2 * R.r) → (B i).left.IdealSheafData
  hD₀ : ∀ t, D 0 t =
      (s2c_branchIdeal R.Z R.B₀ R.h R.γ (Point.map R.p₀ (R.eY (R.y (R.σ t))))).comap e₀.hom.left
  htransform : ∀ (i : Fin R.r) t, D i.succ t = s2c_strictTransform (b i).left
      (D i.castSucc t) (D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩)
  hcartier : ∀ (i : Fin R.r) (x : (B i.succ).left),
      let I := D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩
      ∃ U : (B i.succ).left.affineOpens, x ∈ U.1 ∧
        Nonempty (((I.comap (b i).left).ideal U) ≃ₗ[Γ((B i.succ).left, U)]
          Γ((B i.succ).left, U))
  hblowup : ∀ (i : Fin R.r) (T : Over (Spec ↧ℂ)) (f : T ⟶ B i.castSucc),
      let I := D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩
      (∀ x : T.left, ∃ U : T.left.affineOpens, x ∈ U.1 ∧
        Nonempty (((I.comap f.left).ideal U) ≃ₗ[Γ(T.left, U)] Γ(T.left, U))) →
      ∃! u : T ⟶ B i.succ, u ≫ b i = f
  η : ∀ i, Spec R.W₀.left.functionField ⟶ (B i).left
  [inst23 : ∀ i, QuasiCompact (η i)]
  [inst24 : ∀ i, QuasiSeparated (η i)]
  hη₀ : η 0 ≫ e₀.hom.left = R.W₀.left.fromSpecStalk (genericPoint R.W₀.left) ≫ R.β₀.left
  hη : ∀ i : Fin R.r, η i.succ ≫ (b i).left = η i.castSucc
  eW : s2b_normalizationOver (B 0) (η 0) ≅ R.W₀
  heW : eW.hom ≫ R.β₀ = s2b_normalizationMap (B 0) (η 0) ≫ e₀.hom
  hgeneric : (η 0).toNormalization ≫ eW.hom.left =
      R.W₀.left.fromSpecStalk (genericPoint R.W₀.left)
  w : ∀ i : Fin R.r, s2b_normalizationOver (B i.succ) (η i.succ) ⟶
      s2b_normalizationOver (B i.castSucc) (η i.castSucc)
  hw : ∀ i : Fin R.r, (η i.succ).toNormalization ≫ (w i).left =
      (η i.castSucc).toNormalization
  d : ∀ i, s2b_normalizationOver (B i) (η i) ⟶ s2b_normalizationOver (B i) (η i)
  hd : ∀ i, d i ≫ s2b_normalizationMap (B i) (η i) = s2b_normalizationMap (B i) (η i)
  hdinit : d 0 ≫ eW.hom = eW.hom ≫ R.d₀
  hdw : ∀ i : Fin R.r, d i.succ ≫ w i = w i ≫ d i.castSucc
  horder : ∀ i, (End.of (d i)) ^ S.m = 1

end HodgeLean.Foundations.Library.JointSelected
