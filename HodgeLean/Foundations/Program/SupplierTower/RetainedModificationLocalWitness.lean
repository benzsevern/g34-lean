module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.RetainedBaseBranchCoordinates
public import HodgeLean.Foundations.Program.SupplierTower.RetainedModificationOpen
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerInitial
public import HodgeLean.Foundations.Program.SchoenTowerL1bExceptionalEquations
public import HodgeLean.Foundations.Program.SchoenTowerL1bBranchEquations
public import HodgeLean.Foundations.Program.SchoenTowerL1bPullbackProducts
public import HodgeLean.Foundations.Library.QuotientDuality.ModificationSmoothLocalDegree
public import HodgeLean.Foundations.Library.QuotientDuality.RetainedComplexCoordinateRestriction
public import HodgeLean.Foundations.Library.QuotientDuality.RetainedWeightedStrictIdentity
public import Mathlib.Algebra.Group.Subgroup.Finite

/-! # Supplier-chart retype of the retained modification local witness (L4b retype unit O3)
Group-generic copies, over `S : SupplierChartData G`, of `retained_total_complex_local_degree`
(`QuotientDuality.RetainedModificationLocalWitness`), `retainedCoordinateSubgroup_finite`
(`QuotientDuality.RetainedCoordinateGroup`) and `retained_final_complex_weighted_chart`
(`QuotientDuality.RetainedFinalComplexWeightedChart`), which are stated over `g32p_Supplier`. The G32-typed suppliers
are replaced by their `SupplierTower` copies (units O1 and O2). The originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Adapters HodgeLean.RealDefs
open AlgebraicTopology.Singular HodgeLean.Foundations.Analytic
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.QuotientDuality

/-- The sum-zero retained coordinate subgroup of the automorphisms of the fibre power is finite.
Source: Schoen (1988), §1, p. 5 (the coordinate action on the fibre power); G34 v1.5, §4.1, lem:schoenR. -/
theorem retainedCoordinateSubgroup_finite {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) :
    (SupplierTower.retainedCoordinateSubgroup S Y a e ha1 hamul n :
      Set (Aut (g3_power Y n))).Finite := by
  classical
  let I := {v : Fin n → ZMod S.m // (∑ i, v i) = 0} × Equiv.Perm (Fin n)
  let F : I → Aut (g3_power Y n) := fun p =>
    Aut.of (SupplierTower.retainedCoordinateIso S Y a e ha1 hamul n p.1.1 p.2)
  apply (Set.finite_range F).subset
  rintro f ⟨v, hv, σ, hσ⟩
  refine ⟨(⟨v, hv⟩, σ), ?_⟩
  apply Aut.ext
  apply Iso.ext
  exact hσ.symm

/-- Local degree one of the total modification map with complex-normalized orientation generators: some point of the
final stage has a singleton fibre and the induced map on local homology carries generator to generator.
Source: Schoen (1988), §2, Lemma 2.2, printed pp. 13–14 (the resolution tower is an isomorphism off the branch loci);
G34 v1.5, §4.1, lem:schoenR. -/
theorem retained_total_complex_local_degree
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
    [instChart : ChartedSpace ℂ (rsq_Quot S.χ.ker C)]
    [instManifold : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker C)]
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
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (eFinal : s2b_normalizationOver (B (Fin.last r)) (η (Fin.last r)) ≅ W)
    (o : LocalRationalOrientation (TopCat.of (ComplexPoint W)) (2 * (h + 1)))
    (o₀ : LocalRationalOrientation (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)))
    (hn : ∀ (x : ComplexPoint W)
      (E : OpenPartialHomeomorph (ComplexPoint W) (Fin (h + 1) → ℂ)) (hx : x ∈ E.source),
      (∀ i, (f4_analytification W).IsHolFun (fun y : E.source => E y i)) →
      o.generator x = localClassOfChart (h + 1) E x hx)
    (hn₀ : ∀ (x : ComplexPoint W₀)
      (E : OpenPartialHomeomorph (ComplexPoint W₀) (Fin (h + 1) → ℂ)) (hx : x ∈ E.source),
      (∀ i, (f4_analytification W₀).IsHolFun (fun y : E.source => E y i)) →
      o₀.generator x = localClassOfChart (h + 1) E x hx) :
    ∃ (x : ComplexPoint W)
      (hf : ∀ z, Point.map (eFinal.inv ≫ s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r)) z = Point.map (eFinal.inv ≫ s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r)) x → z = x),
      relativeHomologyMap ℚ (2 * (h + 1))
        (singletonFibrePairMap (TopCat.ofHom (Point.continuousMap (eFinal.inv ≫ s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r))))
          x (Point.map (eFinal.inv ≫ s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r)) x) hf)
        (o.generator x) = o₀.generator (Point.map (eFinal.inv ≫ s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r)) x) := by
  obtain ⟨A, hA, hopen, hsing⟩ := SupplierTower.retained_total_open_singleton_domain S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder W eFinal
  let T := s2b_normalizationOver (B (Fin.last r)) (η (Fin.last r))
  let t := s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r)
  let f := eFinal.inv ≫ t
  letI : IsIntegral T.left := IsIntegral.of_isIso eFinal.inv.left
  letI : Nonempty A := hA.to_subtype
  let U := openScheme T A
  letI : Nonempty U.left := inferInstanceAs (Nonempty A)
  letI : IsIntegral U.left := isIntegral_of_isOpenImmersion A.ι
  let j := openInclusion T A ≫ eFinal.hom
  letI : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (A.ι ≫ eFinal.hom.left))
  letI : IsOpenImmersion (j ≫ f).left := by
    have heq : (j ≫ f).left = A.ι ≫ t.left := by
      change (A.ι ≫ eFinal.hom.left) ≫ (eFinal.inv.left ≫ t.left) = _
      simp only [Category.assoc, ← Over.comp_left, Iso.hom_inv_id_assoc]
    rw [heq]
    exact hopen
  have hsingle : ∀ z : ComplexPoint U, ∀ x,
      Point.map f x = Point.map f (Point.map j z) → x = Point.map j z := by
    intro z
    have hh := hsing (Point.map (openInclusion T A) z) ((openEquiv T A z).property)
    simpa only [j, f, t, Point.map_comp_apply] using hh
  exact exists_singletonFibre_complex_local_degree U W W₀ (h + 1) o o₀ hn hn₀ j f hsingle


/-- A complex weighted chart at a point of the final stage of the retained base tower: étale coordinates in which the
weighted total transform of the initial branches is the weighted strict transform times an `S.m`-th power of the
exceptional equations.
Source: Schoen (1988), §2, Lemma 2.2, printed pp. 13–14; G34 v1.5, §4.1, lem:schoenR. -/
theorem retained_final_complex_weighted_chart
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
    [instChart : ChartedSpace ℂ (rsq_Quot S.χ.ker C)]
    [instManifold : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker C)]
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
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (eFinal : s2b_normalizationOver (B (Fin.last r)) (η (Fin.last r)) ≅ W)
    (α : Fin (2 * r) → ℕ) (q : Fin r → ℕ)
    (hα : ∀ i : Fin r, α ⟨2 * i.val, by omega⟩ +
      α ⟨2 * i.val + 1, by omega⟩ = q i * S.m)
    (x : ComplexPoint (B (Fin.last r)))
    (U₀ : (B (Fin.last r)).left.Opens) (hx₀ : x.underlying ∈ U₀) :
    ∃ (c : ∀ j, B (Fin.last r) ⟶ B j)
      (U : (B (Fin.last r)).left.affineOpens)
      (z : Fin (h + 1) → Γ((B (Fin.last r)).left, U))
      (A : Set (Fin (2 * r))) (ι : A ↪ Fin (h + 1))
      (g : Fin (2 * r) → Γ((B (Fin.last r)).left, U))
      (eE : Fin r → Γ((B (Fin.last r)).left, U))
      (s : Fin (2 * r) → Γ((B (Fin.last r)).left, U)),
      c (Fin.last r) = 𝟙 _ ∧
      (∀ j : Fin r, c j.succ ≫ b j = c j.castSucc) ∧
      x.underlying ∈ U.1 ∧ U.1 ≤ U₀ ∧
      (MvPolynomial.eval₂Hom (complexAffineCoefficient (B (Fin.last r)) U) z).Etale ∧
      (∀ t : A, s t = z (ι t)) ∧ (∀ t, t ∉ A → s t = 1) ∧
      (∀ t, ((D 0 t).comap (c 0).left).ideal U = Ideal.span {g t}) ∧
      (∀ j : Fin r,
        ((D j.castSucc ⟨2 * j.val, by omega⟩ ⊔
          D j.castSucc ⟨2 * j.val + 1, by omega⟩).comap
          (c j.castSucc).left).ideal U = Ideal.span {eE j}) ∧
      (∀ t, (D (Fin.last r) t).ideal U = Ideal.span {s t}) ∧
      (∏ t, (Ideal.span {g t}) ^ α t) =
        (∏ t, (Ideal.span {s t}) ^ α t) *
        (Ideal.span {∏ j, eE j ^ q j}) ^ S.m := by
  classical
  let I := fun j : Fin r => D j.castSucc ⟨2 * j.val, by omega⟩ ⊔
    D j.castSucc ⟨2 * j.val + 1, by omega⟩
  letI : ∀ j, IsDominant (η j) := s2v_l1b_original_tower_generic_dominant
    p₀ hpsurj (h + 1) q₀ γ hγsurj β₀ hβ₀ B e₀ b I hcartier hblowup η hη₀ hη
  obtain ⟨Uc, z, A, ι, hxUc, hEt, hD, hunit⟩ :=
    SupplierTower.retained_base_complex_branch_coordinates S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder W eFinal (Fin.last r) x
  let s₀ : Fin (2 * r) → Γ((B (Fin.last r)).left, Uc) :=
    fun t => if ht : t ∈ A then z (ι ⟨t, ht⟩) else 1
  have hs₀ (t) : (D (Fin.last r) t).ideal Uc = Ideal.span {s₀ t} := by
    by_cases ht : t ∈ A
    · simpa only [s₀, dif_pos ht] using hD ⟨t, ht⟩
    · rw [hunit t ht]
      simp only [s₀, dif_neg ht, Ideal.span_singleton_one]
  let V : (B (Fin.last r)).left.Opens := Uc.1 ⊓ U₀
  have hxV : x.underlying ∈ V := ⟨hxUc, hx₀⟩
  have hVU₀ : V ≤ U₀ := inf_le_right
  have hVUc : V ≤ Uc.1 := inf_le_left
  obtain ⟨c, E, hηE, eE, hc, hb, hxE, hEV, hE, hEn⟩ :=
    s2v_l1b_proper_tower_exceptional_equations B b I hcartier η hη x.underlying V hxV
  obtain ⟨U, hxU, hUE, g, hg⟩ :=
    s2v_l1b_original_branches_simultaneous_equations Z B₀ (B (Fin.last r))
      hdimZ h γ hγsurj hγinv hγ
      (fun t => Point.map p₀ (eY (y (σ t)))) (c 0 ≫ e₀.hom) x E.1 hxE
  let res := ((B (Fin.last r)).left.presheaf.map (homOfLE hUE).op).hom
  let eU := fun j => res (eE j)
  have hg' (t) : ((D 0 t).comap (c 0).left).ideal U = Ideal.span {g t} := by
    rw [hD₀, ← Scheme.IdealSheafData.comap_comp]
    exact hg t
  have hE' (j) : ((I j).comap (c j.castSucc).left).ideal U = Ideal.span {eU j} := by
    rw [← ((I j).comap (c j.castSucc).left).map_ideal hUE, hE j,
      Ideal.map_span, Set.image_singleton]
    rfl
  have hUUc : U.1 ≤ Uc.1 := hUE.trans (hEV.trans hVUc)
  let resS := ((B (Fin.last r)).left.presheaf.map (homOfLE hUUc).op).hom
  let s := fun t => resS (s₀ t)
  have hfinal (t) : (D (Fin.last r) t).ideal U = Ideal.span {s t} := by
    rw [← (D (Fin.last r) t).map_ideal hUUc, hs₀ t,
      Ideal.map_span, Set.image_singleton]
    rfl
  let zU : Fin (h + 1) → Γ((B (Fin.last r)).left, U) := fun j => resS (z j)
  have hEtU : (MvPolynomial.eval₂Hom
      (complexAffineCoefficient (B (Fin.last r)) U) zU).Etale :=
    complex_affine_coordinate_restriction (B (Fin.last r)) Uc U hUUc z hEt
  have hsCoord (t) : s t = if ht : t ∈ A then zU (ι ⟨t, ht⟩) else 1 := by
    dsimp [s, s₀, zU]
    split_ifs with ht
    · rfl
    · exact map_one resS
  have hsPresent (t : A) : s t = zU (ι t) := by
    rw [hsCoord, dif_pos t.property]
  have hsAbsent (t) (ht : t ∉ A) : s t = 1 := by
    rw [hsCoord, dif_neg ht]
  have hstep := SupplierTower.retained_arbitrary_branch_weight_transform S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder W eFinal α
  have hstep' (j : Fin r) :
      (∏ t, ((D j.castSucc t).comap (b j).left) ^ α t) =
        (∏ t, D j.succ t ^ α t) * (((I j) ^ q j).comap (b j).left) ^ S.m := by
    simpa only [s2v_l1b_comap_pow, hα j, pow_mul] using hstep j
  have hEpow (j : Fin r) : (((I j) ^ q j).comap (c j.castSucc).left).ideal U =
      Ideal.span {eU j ^ q j} := by
    rw [s2v_l1b_comap_pow, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
      hE' j, Ideal.span_singleton_pow]
  refine ⟨c, U, zU, A, ι, g, eU, s, hc, hb, hxU, hUE.trans (hEV.trans hVU₀),
    hEtU, hsPresent, hsAbsent, hg', hE', hfinal, ?_⟩
  exact weighted_total_transform_with_strict_branches r S.m (fun j => (B j).left)
    (fun j => (b j).left) (fun j => (c j).left)
    (congrArg Over.Hom.left hc) (fun j => congrArg Over.Hom.left (hb j))
    D (fun j => (I j) ^ q j) α hstep' U g (fun j => eU j ^ q j) hg' hEpow s hfinal


end HodgeLean.Foundations.Program.SupplierTower
