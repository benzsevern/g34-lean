module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTowerL1b
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerI1bTranslations
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCycleGeometryChecks
public import HodgeLean.Foundations.Program.SchoenTowerI2aGenericCharts
public import HodgeLean.Foundations.Program.SchoenTowerN1bcHelpers
public import HodgeLean.Foundations.Program.SchoenGenericPointMorphisms
public import HodgeLean.Foundations.Program.SchoenTowerI2aInitialTowerChart
public import HodgeLean.Foundations.Program.SchoenTowerI2aRetainedStepPointSupport
public import HodgeLean.Foundations.Program.SchoenTowerI2aFieldOpenFactor
public import HodgeLean.Foundations.Program.SchoenTowerI2aOpenNormalizationSquare
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Supplier-chart retype of the I2a chart split, diagonal translations and residual period
Group-generic copies, over `S : SupplierChartData G`, of
`s2v_i2a_diagonal_translation_fixed` (`SchoenTowerI2aDiagonalTranslations`),
`s2v_i2b_residual_period_dvd` (`SchoenTowerI2bResidualOrder`) and
`s2v_i2a_strict_transform_parameters` (`SchoenTowerI2aChartSplit`, body from
`SchoenTowerI2aChartSplitProofs`), which are stated over `g32p_Supplier`. The proofs are the originals with the
supplier retyped; the originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- A residual translation fixing the quotient of a diagonal tuple fixes its curve point.
Source: Schoen (1988), section 1, the sum-kernel quotient, and the retained I1a orbit description.
Generic retype of `HodgeLean.Foundations.Program.s2v_i2a_diagonal_translation_fixed`. -/
theorem s2v_i2a_diagonal_translation_fixed
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) (hn : 0 < n) (q : g3_power Y n ⟶ W)
    (hq : ∀ x z : ComplexPoint (g3_power Y n),
      Point.map q x = Point.map q z →
        ∃ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
          (∑ i, v i = 0) ∧ Point.map (supplierChart_s2_action S Y a e n v τ) x = z)
    (y : ComplexPoint Y) (t : ZMod S.m)
    (ht : Point.map q (Point.map (supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn t) 1)
      (s2_lift n (fun _ => y))) = Point.map q (s2_lift n (fun _ => y))) :
    Point.map (a (e.symm (.ofAdd t))) y = y := by
  classical
  let x : ComplexPoint (g3_power Y n) := s2_lift n (fun _ => y)
  obtain ⟨v, τ, hv, he⟩ := hq x
    (Point.map (supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn t) 1) x) ht.symm
  let f : ZMod S.m → ComplexPoint Y → ComplexPoint Y :=
    fun u z => Point.map (a (e.symm (.ofAdd u))) z
  have hadd (u v : ZMod S.m) (z : ComplexPoint Y) : f (u + v) z = f u (f v z) := by
    dsimp only [f, Point.map]
    rw [show e.symm (.ofAdd (u + v)) = e.symm (.ofAdd u) * e.symm (.ofAdd v) from
      map_mul e.symm _ _, hamul, Category.assoc]
  have hvalues (i : Fin n) : f (v i) y = f (supplierChart_s2_delta S n hn t i) y := by
    have hi := congrArg (fun z : ComplexPoint (g3_power Y n) => z ≫ g3_proj Y n i) he
    simp only [Point.map, supplierChart_s2_action, Category.assoc, s2_check_lift_proj] at hi
    simp only [← Category.assoc, x, s2_check_lift_proj] at hi
    exact hi
  have hsum_eq : ∀ s : Finset (Fin n), (∀ i ∈ s, f (v i) y = f (supplierChart_s2_delta S n hn t i) y) →
      f (∑ i ∈ s, v i) y = f (∑ i ∈ s, supplierChart_s2_delta S n hn t i) y := by
    have hcomm (a b : ZMod S.m) (z : ComplexPoint Y) : f a (f b z) = f b (f a z) := by
      rw [← hadd, add_comm, hadd]
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp only [Finset.sum_empty]
    | @insert i s hi ih =>
      intro h
      have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, hadd, hs,
        hcomm, h i (Finset.mem_insert_self i s), hcomm]
  have H := hsum_eq Finset.univ (fun i _ => hvalues i)
  have hdelta : ∑ i, supplierChart_s2_delta S n hn t i = t := by simp [supplierChart_s2_delta]
  rw [hv, hdelta] at H
  have hfzero : f 0 y = y := by simp only [f, ofAdd_zero, map_one, ha1, Point.map,
    Category.comp_id]
  exact H.symm.trans hfzero

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A global period of the retained residual generator is divisible by the cyclic degree.
Source: the sum-kernel quotient, tested on a constant tuple at a free curve point.
Generic retype of `HodgeLean.Foundations.Program.s2v_i2b_residual_period_dvd`. -/
theorem s2v_i2b_residual_period_dvd
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (h : ℕ) (hh : 0 < h) (q : g3_power Y h ⟶ W) (d : W ⟶ W)
    (hgenerator : q ≫ d = supplierChart_s2_action S Y a e h (supplierChart_s2_delta S h hh 1) 1 ≫ q)
    (hqorbits : ∀ x z : ComplexPoint (g3_power Y h),
      Point.map q x = Point.map q z ↔
        ∃ (v : Fin h → ZMod S.m) (τ : Equiv.Perm (Fin h)),
          (∑ t, v t = 0) ∧ Point.map (supplierChart_s2_action S Y a e h v τ) x = z)
    (y : ComplexPoint Y) (hy : Function.Injective (fun u => Point.map (a u) y))
    (n : ℕ) (hn : ∀ w : ComplexPoint W, (Point.map d)^[n] w = w) : S.m ∣ n := by
  let x : ComplexPoint (g3_power Y h) := s2_lift h (fun _ => y)
  let z := Point.map (supplierChart_s2_action S Y a e h (supplierChart_s2_delta S h hh n) 1) x
  have hqeq : Point.map q x = Point.map q z :=
    (hn (Point.map q x)).symm.trans
      (SupplierTower.s2v_residual_generator_iterate S Y W a e ha1 hamul h hh q d hgenerator n x)
  obtain ⟨v, τ, hv, hact⟩ := (hqorbits x z).mp hqeq
  have hconst : ∀ (w : Fin h → ZMod S.m) (ρ : Equiv.Perm (Fin h)) (j : Fin h),
      (x ≫ supplierChart_s2_action S Y a e h w ρ) ≫ g3_proj Y h j =
        y ≫ a (e.symm (.ofAdd (w j))) := by
    intro w ρ j
    rw [Category.assoc, supplierChart_s2_action, s2_check_lift_proj, ← Category.assoc]
    change (s2_lift h (fun _ => y) ≫ g3_proj Y h (ρ.symm j)) ≫ _ = _
    rw [s2_check_lift_proj]
  have hcoords : ∀ j, v j = supplierChart_s2_delta S h hh (n : ZMod S.m) j := by
    intro j
    have hcoord := congrArg (Point.map (g3_proj Y h j)) hact
    change (x ≫ supplierChart_s2_action S Y a e h v τ) ≫ g3_proj Y h j =
      (x ≫ supplierChart_s2_action S Y a e h (supplierChart_s2_delta S h hh n) 1) ≫ g3_proj Y h j at hcoord
    rw [hconst, hconst] at hcoord
    have he := hy hcoord
    exact Multiplicative.ofAdd.injective (e.symm.injective he)
  have hsum : (n : ZMod S.m) = 0 := by
    calc
      (n : ZMod S.m) = ∑ j, supplierChart_s2_delta S h hh (n : ZMod S.m) j :=
        (SupplierTower.s2_check_delta_sum S h hh n).symm
      _ = ∑ j, v j := Finset.sum_congr rfl (fun j _ => (hcoords j).symm)
      _ = 0 := hv
  exact (ZMod.natCast_eq_zero_iff n S.m).mp hsum

set_option synthInstance.maxHeartbeats 400000

/-- Reduced strict branch equations in an etale chart, with the original-field normalization square on every affine
refinement. Source: Schoen (1988), Lemmas 2.2–2.5, printed pp. 13–15; Mathlib, Scheme.Hom.normalizationObjIso. Generic
retype of `HodgeLean.Foundations.Program.s2v_i2a_strict_transform_parameters`. -/
theorem s2v_i2a_strict_transform_parameters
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
    (s : Fin (r + 1)) (x : ComplexPoint (B s)) :
    ∃ (U : Over (Spec ↧ℂ)) (hU : IsAffine U.left) (u : U ⟶ B s)
      (ηU : Spec W₀.left.functionField ⟶ U.left),
      IsOpenImmersion u.left ∧ x ∈ Set.range (Point.map u) ∧
      ηU ≫ u.left = η s ∧
      ∃ (c : MvPolynomial (Fin (h + 1)) ℂ →+* Γ(U.left, ⊤))
        (J : Finset (Fin (2 * r))) (κ : J ↪ Fin (h + 1))
        (z : Fin (2 * r) → Γ(U.left, ⊤)),
        c.Etale ∧
        c.comp MvPolynomial.C =
          ((Scheme.ΓSpecIso ↧ℂ).inv ≫ U.hom.appTop).hom ∧
        (∀ t, t ∈ J ↔ x.left (IsLocalRing.closedPoint ℂ) ∈ (D s t).support) ∧
        (∀ t : J, z t = c (MvPolynomial.X (κ t))) ∧
        (∀ t, t ∉ J → z t = 1) ∧
        (∀ t, ((D s t).comap u.left).ideal ⟨⊤, @isAffineOpen_top U.left hU⟩ = Ideal.span {z t}) ∧
        ∀ (V : Over (Spec ↧ℂ)) (hV : IsAffine V.left) (k : V ⟶ U)
          (ηV : Spec W₀.left.functionField ⟶ V.left),
          IsOpenImmersion k.left → ηV ≫ k.left = ηU →
          let φ : Γ(V.left, ⊤) →+* W₀.left.functionField :=
            (ηV.appTop ≫ (Scheme.ΓSpecIso ↧W₀.left.functionField).hom).hom
          letI := φ.toAlgebra
          ∃ eN : pullback (s2b_normalizationMap (B s) (η s)).left (k ≫ u).left ≅
              Spec ↧(integralClosure Γ(V.left, ⊤) W₀.left.functionField),
            pullback.snd (s2b_normalizationMap (B s) (η s)).left (k ≫ u).left ≫
                V.left.toSpecΓ =
              eN.hom ≫ Spec.map (CommRingCat.ofHom
                (algebraMap Γ(V.left, ⊤)
                  (integralClosure Γ(V.left, ⊤) W₀.left.functionField))) := by
  classical
  have hL1bCharts := supplier_s2v_l1b_blowup_charts S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i
  have hcenters (j : Fin r) :
      (D j.castSucc ⟨2 * j.val, by omega⟩ ⊔
        D j.castSucc ⟨2 * j.val + 1, by omega⟩).support ≠ ⊤ :=
    s2v_i2a_center_support_ne_top (b j).left _ (hcartier j)
  haveI : IsDominant β₀.left := n1bc_dominant_of_points_surjective β₀
    (n1bc_originalCover_points_surjective p₀ hpsurj (h + 1) q₀ γ hγsurj β₀ hβ₀)
  haveI : IsDominant (W₀.left.fromSpecStalk (genericPoint W₀.left)) :=
    s2_genericPointMorphism_dominant W₀.left
  haveI : IsDominant (η 0 ≫ e₀.hom.left) := by
    rw [hη₀]
    infer_instance
  have hdom : ∀ t, IsDominant (η t) := by
    intro t
    induction t using Fin.induction with
    | zero => exact IsDominant.of_comp_of_isOpenImmersion (η 0) e₀.hom.left
    | succ j ih =>
      letI := ih
      exact s2v_i2a_retained_field_lift_dominant (B j.succ) (B j.castSucc)
        (b j) _ (hcenters j) (hblowup j) (η j.castSucc) (η j.succ) (hη j)
  have charts : ∀ (t : Fin (r + 1)) (x : ComplexPoint (B t)),
      ∃ (U : Over (Spec ↧ℂ)) (hU : IsAffine U.left) (u : U ⟶ B t)
        (p : ComplexPoint U), IsOpenImmersion u.left ∧ Point.map u p = x ∧
      ∃ (c : MvPolynomial (Fin (h + 1)) ℂ →+* Γ(U.left, ⊤))
        (J : Finset (Fin (2 * r))) (κ : J ↪ Fin (h + 1))
        (z : Fin (2 * r) → Γ(U.left, ⊤)),
        c.Etale ∧
        c.comp MvPolynomial.C = ((Scheme.ΓSpecIso ↧ℂ).inv ≫ U.hom.appTop).hom ∧
        (∀ l, l ∈ J ↔ x.underlying ∈ (D t l).support) ∧
        (∀ l : J, z l = c (MvPolynomial.X (κ l))) ∧
        (∀ l, l ∉ J → z l = 1) ∧
        (∀ l, ((D t l).comap u.left).ideal ⟨⊤, @isAffineOpen_top U.left hU⟩ =
          Ideal.span {z l}) := by
    intro t
    induction t using Fin.induction with
    | zero =>
      intro x
      obtain ⟨xOrdered, hxOrdered⟩ := hγsurj (Point.map e₀.hom x)
      obtain ⟨U, hU, u, p, c, J, κ, z, hu, hp, hc, hJ, hz, hab, hid⟩ :=
        s2v_i2a_simultaneous_initial_tower_chart Z B₀ (B 0) hdimZ h γ hγinv hγ
          (fun t => Point.map p₀ (eY (y (σ t)))) (hy.comp σ.injective)
          e₀ (D 0) hD₀ x xOrdered hxOrdered
      letI : Algebra ℂ Γ(U.left, ⊤) := overSpecAlgebra U ⊤
      refine ⟨U, hU, u, p, hu, hp, c.toRingHom, J, κ, z, hc, ?_, hJ, hz, hab, hid⟩
      ext a
      simpa only [overSpecAlgebra, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
        Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, TopologicalSpace.Opens.map_top,
        CommRingCat.hom_comp, RingHom.comp_apply, MvPolynomial.algebraMap_eq,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using c.commutes a
    | succ j ih =>
      intro x
      obtain ⟨U, hU, u, p, hu, hp, c, J, κ, z, hc, hcC, hJ, hz, hab, hid⟩ :=
        ih (Point.map (b j) x)
      letI : IsAffine U.left := hU
      letI : IsOpenImmersion u.left := hu
      letI : Nonempty U.left := ⟨p.underlying⟩
      letI : IsIntegral U.left := isIntegral_of_isOpenImmersion u.left
      letI := hdom j.succ
      have hx : (b j).left x.underlying ∈ Set.range u.left :=
        ⟨p.underlying, congrArg Point.underlying hp⟩
      have hD (l : J) : ((D j.castSucc l).comap u.left).ideal
          ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {c (MvPolynomial.X (κ l))} := by
        rw [hid, hz]
      have hnone (l) (hl : l ∉ J) : ((D j.castSucc l).comap u.left).ideal
          ⟨⊤, isAffineOpen_top _⟩ = ⊤ := by rw [hid, hab l hl, Ideal.span_singleton_one]
      obtain ⟨V, hV, v, q, hv, hq, ηV, hηV, hηdom, a, J', κ', z', _, ha, haC,
          hsupp, hcoord, hunit, hideals⟩ :=
        s2v_i2a_retained_step_point_exact_support (h + 1) (B j.castSucc) (B j.succ)
          U (b j) _ u c hc hcC (hblowup j) (hcartier j) (D j.castSucc) J κ
          ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩
          (by intro H; have Hval := congrArg Fin.val H; dsimp only at Hval; omega) rfl hD hnone x hx (η j.succ)
      refine ⟨V, hV, v, q, hv, hq, a, J', κ', z', ha, haC, ?_, hcoord, hunit, ?_⟩
      · simpa only [← htransform] using hsupp
      · simpa only [← htransform] using hideals
  obtain ⟨U, hU, u, p, hu, hp, c, J, κ, z, hc, hcC, hJ, hz, hab, hid⟩ := charts s x
  letI : IsAffine U.left := hU
  letI : IsOpenImmersion u.left := hu
  letI : Nonempty U.left := ⟨p.underlying⟩
  letI := hdom s
  obtain ⟨ηU, hηU, _⟩ := s2v_i2a_dominant_field_point_open_factor u.left (η s)
  refine ⟨U, hU, u, ηU, hu, ⟨p, hp⟩, hηU.1, c, J, κ, z, hc, hcC, hJ, hz, hab, hid, ?_⟩
  intro V hV k ηV hk hηV
  letI : IsAffine V.left := hV
  letI : IsOpenImmersion k.left := hk
  haveI : IsOpenImmersion (k ≫ u).left :=
    inferInstanceAs (IsOpenImmersion (k.left ≫ u.left))
  apply s2v_i2a_open_field_normalization_square (η s) (k ≫ u).left ηV
  change ηV ≫ (k.left ≫ u.left) = η s
  rw [← Category.assoc, hηV, hηU.1]

end

end HodgeLean.Foundations.Program.SupplierTower
