module

public import HodgeLean.Foundations.Program.G34Native.SupplierNormalizationTower
public import HodgeLean.Foundations.Program.SchoenTowerConormalDefs

@[expose] public section

noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The actual paired blow-up bases and normalization maps over a retained cyclic
cover, with all generic, transition and deck equations. No cohomological vanishing
or cycle conclusion is a field of this geometric record.
Source: Schoen (1988), Lemmas 2.4–2.5; G34 v1.5, Lemma 4.4;
Stacks Project, tag 035H.
Example: with r=0 the base family has one stage and no transition map. -/
structure SupplierPairedNormalization
    (m h r : ℕ) (Z W₀ B₀ : Over (Spec ↧ℂ)) [IsIntegral W₀.left]
    (γ : g3_power Z (h + 1) ⟶ B₀) (z : Fin (2 * r) → ComplexPoint Z)
    (β₀ : W₀ ⟶ B₀) (d₀ : W₀ ⟶ W₀) where
  B : Fin (r + 1) → Over (Spec ↧ℂ)
  [inst20 : ∀ i, IsIntegral (B i).left]
  [inst21 : ∀ i, Smooth (B i).hom]
  [inst22 : ∀ i, IsProjective (B i).hom]
  e₀ : B 0 ≅ B₀
  b : ∀ i : Fin r, B i.succ ⟶ B i.castSucc
  D : ∀ i, Fin (2 * r) → (B i).left.IdealSheafData
  hD₀ : ∀ t, D 0 t =
      (s2c_branchIdeal Z B₀ h γ (z t)).comap e₀.hom.left
  htransform : ∀ (i : Fin r) t, D i.succ t = s2c_strictTransform (b i).left
      (D i.castSucc t) (D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩)
  hcartier : ∀ (i : Fin r) (x : (B i.succ).left),
      let I := D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩
      ∃ U : (B i.succ).left.affineOpens, x ∈ U.1 ∧
        Nonempty (((I.comap (b i).left).ideal U) ≃ₗ[Γ((B i.succ).left, U)]
          Γ((B i.succ).left, U))
  hblowup : ∀ (i : Fin r) (T : Over (Spec ↧ℂ)) (f : T ⟶ B i.castSucc),
      let I := D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩
      (∀ x : T.left, ∃ U : T.left.affineOpens, x ∈ U.1 ∧
        Nonempty (((I.comap f.left).ideal U) ≃ₗ[Γ(T.left, U)] Γ(T.left, U))) →
      ∃! u : T ⟶ B i.succ, u ≫ b i = f
  η : ∀ i, Spec W₀.left.functionField ⟶ (B i).left
  [inst23 : ∀ i, QuasiCompact (η i)]
  [inst24 : ∀ i, QuasiSeparated (η i)]
  [genericDominant : ∀ i, IsDominant (η i)]
  [normalizationFinite : ∀ i, IsFinite (s2b_normalizationMap (B i) (η i)).left]
  [normalizationProjective : ∀ i, IsProjective (s2b_normalizationOver (B i) (η i)).hom]
  hη₀ : η 0 ≫ e₀.hom.left = W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ β₀.left
  hη : ∀ i : Fin r, η i.succ ≫ (b i).left = η i.castSucc
  eW : s2b_normalizationOver (B 0) (η 0) ≅ W₀
  heW : eW.hom ≫ β₀ = s2b_normalizationMap (B 0) (η 0) ≫ e₀.hom
  hgeneric : (η 0).toNormalization ≫ eW.hom.left =
      W₀.left.fromSpecStalk (genericPoint W₀.left)
  w : ∀ i : Fin r, s2b_normalizationOver (B i.succ) (η i.succ) ⟶
      s2b_normalizationOver (B i.castSucc) (η i.castSucc)
  hw : ∀ i : Fin r, (η i.succ).toNormalization ≫ (w i).left =
      (η i.castSucc).toNormalization
  d : ∀ i, s2b_normalizationOver (B i) (η i) ⟶ s2b_normalizationOver (B i) (η i)
  hd : ∀ i, d i ≫ s2b_normalizationMap (B i) (η i) = s2b_normalizationMap (B i) (η i)
  hdinit : d 0 ≫ eW.hom = eW.hom ≫ d₀
  hdw : ∀ i : Fin r, d i.succ ≫ w i = w i ≫ d i.castSucc
  horder : ∀ i, (End.of (d i)) ^ m = 1


end HodgeLean.Foundations.Program
