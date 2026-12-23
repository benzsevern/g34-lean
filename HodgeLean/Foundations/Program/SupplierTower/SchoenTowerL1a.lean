module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.RiemannSurfaceQuotientDefs
public import HodgeLean.Foundations.Program.SchoenTowerGeometryDefs
public import HodgeLean.Foundations.Program.SchoenTowerL1aPreProofs
public import HodgeLean.Foundations.Program.SchoenTowerL1bActionSplitDefs
public import HodgeLean.Foundations.Program.SchoenTowerL1bOrientationGlobal
public import HodgeLean.Foundations.Program.SchoenTowerL1bRotationCurveAction
public import HodgeLean.Foundations.Program.SchoenTowerL1bRotationFixedPoint
public import HodgeLean.Foundations.Program.SchoenTowerL1bActionLocalRotation

/-! # Supplier-chart retype of the L1a branch ideal, L1b action sign and L1b divisor action
Group-generic copies, over `S : SupplierChartData G`, of `s2v_l1a_branchIdeal_pullback`
(`HodgeLean.Foundations.Program.SchoenTowerL1a`, body in `SchoenTowerL1aProofs`),
`s2v_l1b_action_label_sign` (`SchoenTowerL1bActionSplit`, body in `SchoenTowerL1bActionSplitProofs`) and
`s2v_l1b_divisor_original_action` (`SchoenTowerL1bDivisorOriginalAction`), which are stated over
`g32p_Supplier`. The proofs are the originals with the supplier retyped;
the originals are unchanged. Each copy keeps its original's file-level options in its own section.
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology.Singular
open HodgeLean.Adapters
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

section L1a
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual symmetric quotient pulls its insertion divisor back to the product of coordinate point ideals.
Source: Schoen (1988), printed p. 12, Sⱼ = γ(bⱼ × Zʰ); Hartshorne, Algebraic Geometry, II.6. -/
theorem s2v_l1a_branchIdeal_pullback
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z W₀ B₀ : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    [IsIntegral W₀.left] [IsProjective W₀.hom]
    [IsIntegral B₀.left] [Smooth B₀.hom] [IsProjective B₀.hom]
    (hdimY : TopologicalSpace.dim Y.left = 1)
    (hdimZ : TopologicalSpace.dim Z.left = 1)
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (hinj : Function.Injective a)
    (p₀ : Y ⟶ Z) [IsFinite p₀.left]
    (hp₀ : ∀ u, a u ≫ p₀ = p₀)
    (hpsurj : Function.Surjective (Point.map p₀))
    (hporbit : ∀ x y : ComplexPoint Y, Point.map p₀ x = Point.map p₀ y ↔
      ∃ u, Point.map (a u) x = y)
    (C : Type) [TopologicalSpace C] [MulAction G C]
    [ChartedSpace ℂ (rsq_Quot S.χ.ker C)]
    [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker C)]
    (eY : rsq_Quot S.χ.ker C ≃ₜ ComplexPoint Y)
    (hpointAction : ∀ u y, Point.map (a u) (eY y) = eY (u • y))
    (r : ℕ) (σ : Fin (2 * r) ≃ Fin (supplier_chart_exponents S).length)
    (y : Fin (supplier_chart_exponents S).length → rsq_Quot S.χ.ker C)
    (rot : Fin (supplier_chart_exponents S).length → S.H ⧸ S.χ.ker)
    (hrot : ∀ t, b4_IsRotGen ℂ (y t) (rot t) ∧
      e (rot t) = Multiplicative.ofAdd ((supplier_chart_exponents S)[t] : ZMod S.m))
    (hy : Function.Injective (fun t => Point.map p₀ (eY (y t))))
    (hbranch : ∀ z : rsq_Quot S.χ.ker C,
      MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
        ∃ t, Point.map p₀ (eY z) = Point.map p₀ (eY (y t)))
    (hexp : ∀ t : Fin (supplier_chart_exponents S).length, 0 < (supplier_chart_exponents S)[t] ∧ (supplier_chart_exponents S)[t] < S.m)
    (hpair : ∀ i : Fin r,
      (supplier_chart_exponents S)[σ ⟨2 * i.val, by omega⟩] +
      (supplier_chart_exponents S)[σ ⟨2 * i.val + 1, by omega⟩] = S.m)
    (h : ℕ) (hh : 0 < h + 1)
    (q₀ : g3_power Y (h + 1) ⟶ W₀) [IsFinite q₀.left]
    (hqsurj : Function.Surjective (Point.map q₀))
    (hqinv : ∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
      ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ q₀ = q₀)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y (h + 1) ⟶ T),
      (∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
        ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ f = f) →
      ∃! u : W₀ ⟶ T, q₀ ≫ u = f)
    (γ : g3_power Z (h + 1) ⟶ B₀) [IsFinite γ.left]
    (hγsurj : Function.Surjective (Point.map γ))
    (hγinv : ∀ τ, s2_permute Z (h + 1) τ ≫ γ = γ)
    (hγ : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Z (h + 1) ⟶ T),
      (∀ τ, s2_permute Z (h + 1) τ ≫ f = f) →
      ∃! u : B₀ ⟶ T, γ ≫ u = f)
    (β₀ : W₀ ⟶ B₀) [IsFinite β₀.left]
    (hβ₀ : q₀ ≫ β₀ = s2_powerMap p₀ (h + 1) ≫ γ)
    (d₀ : W₀ ⟶ W₀) (hd₀ : d₀ ≫ β₀ = β₀)
    (hgenerator : q₀ ≫ d₀ =
      supplierChart_s2_action S Y a e (h + 1) (supplierChart_s2_delta S (h + 1) hh 1) 1 ≫ q₀)
    (B : Fin (r + 1) → Over (Spec ↧ℂ))
    [∀ i, IsIntegral (B i).left] [∀ i, Smooth (B i).hom]
    [∀ i, IsProjective (B i).hom]
    (e₀ : B 0 ≅ B₀) (b : ∀ i : Fin r, B i.succ ⟶ B i.castSucc)
    (D : ∀ i, Fin (2 * r) → (B i).left.IdealSheafData)
    (hD₀ : ∀ t, D 0 t =
      (s2c_branchIdeal Z B₀ h γ (Point.map p₀ (eY (y (σ t))))).comap e₀.hom.left)
    (htransform : ∀ (i : Fin r) t, D i.succ t = s2c_strictTransform (b i).left
      (D i.castSucc t) (D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩))
    (hcartier : ∀ (i : Fin r) (x : (B i.succ).left),
      let I := D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩
      ∃ U : (B i.succ).left.affineOpens, x ∈ U.1 ∧
        Nonempty (((I.comap (b i).left).ideal U) ≃ₗ[Γ((B i.succ).left, U)]
          Γ((B i.succ).left, U)))
    (hblowup : ∀ (i : Fin r) (T : Over (Spec ↧ℂ)) (f : T ⟶ B i.castSucc),
      let I := D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩
      (∀ x : T.left, ∃ U : T.left.affineOpens, x ∈ U.1 ∧
        Nonempty (((I.comap f.left).ideal U) ≃ₗ[Γ(T.left, U)] Γ(T.left, U))) →
      ∃! u : T ⟶ B i.succ, u ≫ b i = f)
    (η : ∀ i, Spec W₀.left.functionField ⟶ (B i).left)
    [∀ i, QuasiCompact (η i)] [∀ i, QuasiSeparated (η i)]
    (hη₀ : η 0 ≫ e₀.hom.left = W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ β₀.left)
    (hη : ∀ i : Fin r, η i.succ ≫ (b i).left = η i.castSucc)
    (eW : s2b_normalizationOver (B 0) (η 0) ≅ W₀)
    (heW : eW.hom ≫ β₀ = s2b_normalizationMap (B 0) (η 0) ≫ e₀.hom)
    (hgeneric : (η 0).toNormalization ≫ eW.hom.left =
      W₀.left.fromSpecStalk (genericPoint W₀.left))
    (w : ∀ i : Fin r, s2b_normalizationOver (B i.succ) (η i.succ) ⟶
      s2b_normalizationOver (B i.castSucc) (η i.castSucc))
    (hw : ∀ i : Fin r, (η i.succ).toNormalization ≫ (w i).left =
      (η i.castSucc).toNormalization)
    (d : ∀ i, s2b_normalizationOver (B i) (η i) ⟶ s2b_normalizationOver (B i) (η i))
    (hd : ∀ i, d i ≫ s2b_normalizationMap (B i) (η i) = s2b_normalizationMap (B i) (η i))
    (hdinit : d 0 ≫ eW.hom = eW.hom ≫ d₀)
    (hdw : ∀ i : Fin r, d i.succ ≫ w i = w i ≫ d i.castSucc)
    (horder : ∀ i, (End.of (d i)) ^ S.m = 1)
    (i : Fin r)
    (t : Fin (2 * r)) :
    (s2c_branchIdeal Z B₀ h γ (Point.map p₀ (eY (y (σ t))))).comap γ.left =
      ∏ j : Fin (h + 1),
        ((Point.map p₀ (eY (y (σ t)))).left.ker).comap (g3_proj Z (h + 1) j).left := by
  exact s2v_l1a_pre_local_to_global_aux Z B₀ hdimZ h γ hγsurj hγinv hγ
    (Point.map p₀ (eY (y (σ t))))

end L1a

section L1bActionSign
set_option Elab.async false
set_option maxHeartbeats 200000
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The sign of the map on integral local homology identifies the scalar of
any scalar-preserving parameter expansion at a rotation point.
Source: Schoen (1988), Lemma 2.5, printed p. 15; Miranda, Algebraic Curves and
Riemann Surfaces, III.3, Proposition 3.1. -/
theorem s2v_l1b_action_label_sign
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hdimY : TopologicalSpace.dim Y.left = 1)
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (C : Type) [TopologicalSpace C] [MulAction G C]
    [ChartedSpace ℂ (rsq_Quot S.χ.ker C)]
    [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker C)]
    (eY : rsq_Quot S.χ.ker C ≃ₜ ComplexPoint Y)
    (hpointAction : ∀ u y, Point.map (a u) (eY y) = eY (u • y))
    (x : rsq_Quot S.χ.ker C) (g : S.H ⧸ S.χ.ker)
    (hrot : b4_IsRotGen ℂ x g)
    (hp : (a g).left (eY x).underlying = (eY x).underlying)
    (ζ : ℂ) (hζ : ζ ^ orderOf g = 1)
    (ι : Y.left.presheaf.stalk (eY x).underlying →+* PowerSeries ℂ)
    (hι : Function.Injective ι) (hX : ∃ u, ι u = PowerSeries.X)
    (hC : ∀ c : ℂ, ι (HodgeLean.Foundations.Curves.stalkC (eY x).underlying c) =
      PowerSeries.C c)
    (hact : ∀ v, ι (s2e_fixed_point_stalkPullback Y.left (a g).left
      (eY x).underlying hp v) = PowerSeries.rescale ζ (ι v)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      relativeHomologyMap ℤ 2
        (imagePointPairMap (TopCat.ofHom ⟨eY, eY.continuous⟩) eY.injective x)
        (b6m_surfaceLocalClass ℤ x) =
          ε • s2v_l1b_action_curveLocalClass Y hdimY (eY x) ∧
      ζ = Complex.exp ((ε : ℂ) * (2 * Real.pi * Complex.I) / (orderOf g : ℂ)) := by
  letI : SmoothOfRelativeDimension 1 Y.hom := by
    simpa only [hdimY] using
      (inferInstance : SmoothOfRelativeDimension (TopologicalSpace.dim Y.left) Y.hom)
  obtain ⟨ε, hε, horient⟩ := s2v_l1b_action_local_sign_exists Y hdimY _ eY x
  refine ⟨ε, hε, horient, ?_⟩
  have hfixed : Point.map (a g) (eY x) = eY x := by
    rw [hpointAction, hrot.1]
  exact (s2v_l1b_action_scalar_coordinate_derivative Y (eY x) (a g) hp hfixed
    ι hX hC ζ hact).trans
      (s2v_l1b_action_local_rotation_sign Y hdimY _ _ eY (a g) g
        (hpointAction g) x hrot ε hε horient)

end L1bActionSign

section L1bDivisorAction
set_option maxHeartbeats 400000

/-- The retained original deck maps form the corresponding automorphism action. -/
def s2v_l1b_divisor_original_action
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) :
    (S.H ⧸ S.χ.ker) →* Aut Y where
  toFun g := Aut.of
    { hom := a g
      inv := a g⁻¹
      hom_inv_id := by rw [← hamul, inv_mul_cancel, ha1]
      inv_hom_id := by rw [← hamul, mul_inv_cancel, ha1] }
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    exact ha1
  map_mul' u v := by
    apply Aut.ext
    apply Iso.ext
    exact hamul u v

end L1bDivisorAction

end HodgeLean.Foundations.Program.SupplierTower
