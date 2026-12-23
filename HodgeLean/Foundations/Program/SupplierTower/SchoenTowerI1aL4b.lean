module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenCycleStep1Symmetric
public import HodgeLean.Foundations.Program.SchoenTowerI1aCategoricalOrbits
public import HodgeLean.Foundations.Program.SchoenTowerGeometryDefs
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerFinite
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerOrbitDescent
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerCyclicQuotient
public import HodgeLean.Foundations.Program.SchoenTowerN1bcHelpers
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerI1bTranslations
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerI2aChartSplit
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1a
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.FunctionField

/-! # Supplier-chart retype of the I1a symmetric orbits, the I2a residual period and the L1b original degree
Group-generic copies, over `S : SupplierChartData G`, of
`HodgeLean.Foundations.Program.s2v_i1a_symmetric_quotient_orbits` (body from `SchoenTowerI1aProofs`),
`HodgeLean.Foundations.Program.s2v_i2a_residual_period_dvd` (`SchoenTowerI2aResidualOrder`) and
`HodgeLean.Foundations.Program.s2v_l1b_divisor_original_degree` (`SchoenTowerL1bDivisorOriginalDegree`),
which are stated over `g32p_Supplier`. The proofs are the originals with the supplier retyped and the
G32-typed suppliers replaced by the copies of units T2 and T3; the
originals are unchanged. The generic step `s2v_i2a_pointMap_end_power` lives in the G32 template file
`SchoenTowerI2aDiagonalTranslations`, which this file does not import; its four-line proof is inlined as `hpow`.
Each copy keeps its original's file-level options in its own section.
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

section I1aSymmetric
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The retained symmetric quotient has exactly the permutation orbits.
Source: Schoen (1988), printed p. 12, the symmetric quotient map.
Generic retype of `HodgeLean.Foundations.Program.s2v_i1a_symmetric_quotient_orbits`. -/
theorem s2v_i1a_symmetric_quotient_orbits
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
    (i : Fin r) :
    ∀ x y : ComplexPoint (g3_power Z (h + 1)),
      Point.map γ x = Point.map γ y ↔
        ∃ τ : Equiv.Perm (Fin (h + 1)), Point.map (s2_permute Z (h + 1) τ) x = y := by
  intro x y
  exact s2v_i1ahi_projective_categorical_orbits
    (g3_power Z (h + 1)) B₀ (Equiv.Perm (Fin (h + 1))) (s2_permute Z (h + 1))
    (s2e_step1_permute_one Z (h + 1)) (s2e_step1_permute_mul Z (h + 1))
    γ hγinv hγ x y

end I1aSymmetric

section I2aResidualPeriod
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every period of the residual scheme deck map is divisible by the supplier order. Source: Schoen (1988), section 1,
the sum-kernel quotient; Mathlib, determination of reduced separated scheme maps on closed points. Generic retype of
`HodgeLean.Foundations.Program.s2v_i2a_residual_period_dvd`. -/
theorem s2v_i2a_residual_period_dvd
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    [IsReduced Y.left] [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (hinj : Function.Injective a)
    (n : ℕ) (hn : 0 < n) (q : g3_power Y n ⟶ W)
    (hq : ∀ x z : ComplexPoint (g3_power Y n),
      Point.map q x = Point.map q z →
        ∃ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
          (∑ i, v i = 0) ∧ Point.map (supplierChart_s2_action S Y a e n v τ) x = z)
    (d : W ⟶ W)
    (hgenerator : q ≫ d = supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn 1) 1 ≫ q)
    (k : ℕ) (hk : (End.of d) ^ k = 1) : S.m ∣ k := by
  have hpoints (y : ComplexPoint Y) :
      Point.map (a (e.symm (.ofAdd (k : ZMod S.m)))) y = y := by
    apply SupplierTower.s2v_i2a_diagonal_translation_fixed S Y W a e ha1 hamul n hn q hq y
    have hpow : ∀ (j : ℕ) (z : ComplexPoint W),
        Point.map (((End.of d) ^ j).asHom) z = (Point.map d)^[j] z := by
      intro j z
      induction j with
      | zero => simp only [pow_zero, End.one_asHom, Point.map_id, Function.iterate_zero, id_eq]
      | succ j ih =>
        simp only [pow_succ', End.mul_asHom, Point.map_comp_apply, ih,
          Function.iterate_succ_apply']
    have H := hpow k (Point.map q (s2_lift n (fun _ => y)))
    rw [hk, End.one_asHom, Point.map_id,
      SupplierTower.s2v_residual_generator_iterate S Y W a e ha1 hamul n hn q d hgenerator] at H
    exact H.symm
  have hcurve : a (e.symm (.ofAdd (k : ZMod S.m))) = 𝟙 Y := by
    apply Over.OverMorphism.ext
    haveI : LocallyOfFiniteType ((a (e.symm (.ofAdd (k : ZMod S.m)))).left ≫ Y.hom) := by
      rw [Over.w]; infer_instance
    apply ext_of_apply_eq Y.hom Set.univ isClosed_univ.isLocallyClosed dense_univ
    · intro x hx hxc
      let y : ComplexPoint Y := Over.homMk (pointOfClosedPoint Y.hom x hxc)
        (pointOfClosedPoint_comp Y.hom x hxc)
      have H := congrArg (fun z : ComplexPoint Y => z.left (IsLocalRing.closedPoint ℂ)) (hpoints y)
      change (a (e.symm (.ofAdd (k : ZMod S.m)))).left
        (y.left (IsLocalRing.closedPoint ℂ)) = y.left (IsLocalRing.closedPoint ℂ) at H
      have hyx : y.left (IsLocalRing.closedPoint ℂ) = x :=
        pointOfClosedPoint_apply Y.hom x hxc _
      rw [hyx] at H
      change (a (e.symm (.ofAdd (k : ZMod S.m)))).left x = x
      exact H
    · simp only [Over.w, Over.id_left, Category.id_comp]
  have hu := hinj (hcurve.trans ha1.symm)
  have hcast : (k : ZMod S.m) = 0 := by
    have H := congrArg e hu
    have H' : Multiplicative.ofAdd (k : ZMod S.m) = 1 := by simpa using H
    exact congrArg Multiplicative.toAdd H'
  exact (ZMod.natCast_eq_zero_iff k S.m).mp hcast

end I2aResidualPeriod

section L1bOriginalDegree
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained original cyclic cover has the specified actual function-field degree.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_original_degree`. -/
theorem s2v_l1b_divisor_original_degree
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (hinj : Function.Injective a)
    (p : Y ⟶ Z) [IsFinite p.left] (hp : ∀ u, a u ≫ p = p)
    (hpsurj : Function.Surjective (Point.map p))
    (hporbit : ∀ x y : ComplexPoint Y, Point.map p x = Point.map p y ↔
      ∃ u, Point.map (a u) x = y) :
    ∃ κ : Z.left.functionField ⟶ Y.left.functionField,
      (Spec.map κ ≫ Z.left.fromSpecStalk (genericPoint Z.left) =
        Y.left.fromSpecStalk (genericPoint Y.left) ≫ p.left) ∧
      (letI := κ.hom.toAlgebra
       Module.Finite Z.left.functionField Y.left.functionField ∧
       IsGalois Z.left.functionField Y.left.functionField ∧
       IsCyclic (Y.left.functionField ≃ₐ[Z.left.functionField] Y.left.functionField) ∧
       Module.finrank Z.left.functionField Y.left.functionField = S.m) := by
  let G := S.H ⧸ S.χ.ker
  let ρ := SupplierTower.s2v_l1b_divisor_original_action S Y a ha1 hamul
  have hρ : Function.Injective ρ := by
    intro u v huv
    apply hinj
    exact congrArg (fun g : Aut Y => g.asIso.hom) huv
  haveI : IsCyclic G := isCyclic_of_injective e.toMonoidHom e.injective
  haveI : IsDominant p.left := n1bc_dominant_of_points_surjective p hpsurj
  have hcat := s2v_l1b_categorical_quotient_of_point_orbits Y Z G ρ p hpsurj hp hporbit
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
    (x := genericPoint Z.left) (U := ⊤) trivial
  letI : Nonempty U := ⟨⟨genericPoint Z.left, hxU⟩⟩
  obtain ⟨hfin, hgal, hcyc, hdeg⟩ :=
    s2v_l1b_cyclic_categorical_quotient_degree Y Z G ρ hρ p hp hcat ⟨U, hU⟩
  have hcard : Nat.card G = S.m := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (ZMod S.m) = S.m
    rw [Nat.card_eq_fintype_card, ZMod.card]
  exact ⟨s2v_l1b_functionFieldPullback p.left,
    s2v_l1b_functionFieldPullback_generic_square p.left,
    hfin, hgal, hcyc, hdeg.trans hcard⟩

end L1bOriginalDegree

end HodgeLean.Foundations.Program.SupplierTower
