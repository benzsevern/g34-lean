module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerFullAction
public import HodgeLean.Foundations.Program.SchoenTowerI1aCategoricalOrbits
public import HodgeLean.Foundations.Program.SchoenCycleStep1Symmetric
public import HodgeLean.Foundations.Program.SchoenTowerL1bActionSplit
public import HodgeLean.Foundations.Program.SchoenTowerL1bRotationFixedPoint
public import HodgeLean.Foundations.Program.SchoenTowerL1bRotationCurveAction
public import HodgeLean.Foundations.Program.SupplierTower.SchoenPowerComplexPoints
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerFullOrbits
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1a

/-! # Supplier-chart retype of the L1b full-orbit, residual-quotient and rotation-comparison lemmas
Group-generic copies, over `S : SupplierChartData G`, of `s2v_l1b_full_coordinate_point_orbits`
(`HodgeLean.Foundations.Program.SchoenTowerL1bKummerFullOrbits`), `s2v_l1b_residual_categorical_quotient`
(`SchoenTowerL1bKummerResidualPowers`) and `s2v_l1b_rotation_action_comparison` (`SchoenTowerL1bRotationSplit`,
body `s2v_l1b_rotation_action_comparison_aux` in `SchoenTowerL1bRotationSplitProofs`), which are stated over
`g32p_Supplier`. The proofs are the originals with the supplier retyped, using the copies of units T3 and T5
and the base copy of `s2_powerComplexPointEquiv_action` for the G32-typed suppliers; the originals are
unchanged. Each copy keeps its original's file-level options in its own section.
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

section FullOrbits
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The composite of the actual coordinatewise curve quotient and symmetric
quotient has exactly the full coordinate-action orbits on complex points.
Source: Schoen (1988), §1, p. 5, the coordinate action on the fibre power. -/
theorem s2v_l1b_full_coordinate_point_orbits
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z B : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (p : Y ⟶ Z) (hp : ∀ u, a u ≫ p = p)
    (hporbit : ∀ x y : ComplexPoint Y, Point.map p x = Point.map p y ↔
      ∃ u, Point.map (a u) x = y)
    (n : ℕ) [IsProjective (g3_power Z n).hom]
    (γ : g3_power Z n ⟶ B)
    (hγinv : ∀ τ, s2_permute Z n τ ≫ γ = γ)
    (hγ : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Z n ⟶ T),
      (∀ τ, s2_permute Z n τ ≫ f = f) → ∃! u : B ⟶ T, γ ≫ u = f) :
    ∀ x y : ComplexPoint (g3_power Y n),
      Point.map (s2_powerMap p n ≫ γ) x = Point.map (s2_powerMap p n ≫ γ) y ↔
        ∃ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
          Point.map (supplierChart_s2_action S Y a e n v τ) x = y := by
  intro x y
  constructor
  · intro hxy
    have hxy' : Point.map γ (Point.map (s2_powerMap p n) x) =
        Point.map γ (Point.map (s2_powerMap p n) y) := by
      simpa only [Point.map, Category.assoc] using hxy
    obtain ⟨τ, hτ⟩ := (s2v_i1ahi_projective_categorical_orbits
      (g3_power Z n) B (Equiv.Perm (Fin n)) (s2_permute Z n)
      (s2e_step1_permute_one Z n) (s2e_step1_permute_mul Z n)
      γ hγinv hγ _ _).mp hxy'
    have hc (j : Fin n) :
        Point.map p (s2_powerComplexPointEquiv Y n x (τ.symm j)) =
          Point.map p (s2_powerComplexPointEquiv Y n y j) := by
      have he := congrArg (fun t => s2_powerComplexPointEquiv Z n t j) hτ
      simpa only [s2_powerComplexPointEquiv_permute, s2_powerComplexPointEquiv_powerMap] using he
    choose u hu using fun j => (hporbit _ _).mp (hc j)
    let v : Fin n → ZMod S.m := fun j => (e (u j)).toAdd
    refine ⟨v, τ, ?_⟩
    apply (s2_powerComplexPointEquiv Y n).injective
    funext j
    rw [SupplierTower.s2_powerComplexPointEquiv_action]
    simpa only [v, ofAdd_toAdd, e.symm_apply_apply] using hu j
  · rintro ⟨v, τ, hvt⟩
    rw [← hvt]
    change x ≫ (s2_powerMap p n ≫ γ) =
      (x ≫ supplierChart_s2_action S Y a e n v τ) ≫ (s2_powerMap p n ≫ γ)
    rw [Category.assoc, ← Category.assoc (supplierChart_s2_action S Y a e n v τ),
      SupplierTower.s2v_l1b_full_action_powerMap S Y Z a e p hp n v τ, Category.assoc, hγinv]

end FullOrbits

section ResidualQuotient
set_option maxHeartbeats 400000

/-- A full coordinate quotient factors through the retained residual generator's categorical quotient.
Source: Schoen (1988), §1, p. 5, the residual cyclic action. -/
theorem s2v_l1b_residual_categorical_quotient
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W B : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) (hn : 0 < n) (q : g3_power Y n ⟶ W) [Epi q]
    (β : W ⟶ B) (d : W ⟶ W)
    (hinv : ∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
      ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v τ ≫ q = q)
    (hgen : q ≫ d = supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn 1) 1 ≫ q)
    (hfull : ∀ (T : Over (Spec ↧ℂ)) (g : g3_power Y n ⟶ T),
      (∀ v τ, supplierChart_s2_action S Y a e n v τ ≫ g = g) →
      ∃! u : B ⟶ T, (q ≫ β) ≫ u = g) :
    ∀ (T : Over (Spec ↧ℂ)) (g : W ⟶ T), d ≫ g = g →
      ∃! u : B ⟶ T, β ≫ u = g := by
  intro T g hg
  have hp : ∀ k : ℕ, (End.of d ^ k).asHom ≫ g = g := by
    intro k
    induction k with
    | zero => simp only [pow_zero, End.one_def, Category.id_comp]
    | succ k ih =>
      rw [pow_succ, End.mul_asHom]
      change (d ≫ (End.of d ^ k).asHom) ≫ g = g
      rw [Category.assoc, ih, hg]
  have hi : ∀ v τ, supplierChart_s2_action S Y a e n v τ ≫ (q ≫ g) = q ≫ g := by
    intro v τ
    rw [← Category.assoc,
      SupplierTower.s2v_l1b_coordinate_action_descends_as_power S Y W a e ha1 hamul n hn q d hinv hgen
        v τ (∑ j, v j).val (ZMod.natCast_zmod_val _), Category.assoc, hp]
  obtain ⟨u, hu, huniq⟩ := hfull T (q ≫ g) hi
  refine ⟨u, ?_, ?_⟩
  · apply (cancel_epi q).mp
    simpa only [Category.assoc] using hu
  · intro u' hu'
    apply huniq u'
    rw [Category.assoc, hu']

end ResidualQuotient

section RotationComparison
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 10000

/-- One orientation sign identifies the actual fixed-point stalk actions with
formal rotations at every listed branch point.
Source: Schoen (1988), Lemma 2.5, printed p. 15; Miranda, Algebraic Curves and
Riemann Surfaces (1995), §III.3, Proposition 3.1, local cyclic actions. -/
theorem s2v_l1b_rotation_action_comparison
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
      e (rot t) = Multiplicative.ofAdd ((supplier_chart_exponents S).get (t) : ZMod S.m))
    (hy : Function.Injective (fun t => Point.map p₀ (eY (y t))))
    (hbranch : ∀ z : rsq_Quot S.χ.ker C,
      MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
        ∃ t, Point.map p₀ (eY z) = Point.map p₀ (eY (y t)))
 :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    ∀ j : Fin (supplier_chart_exponents S).length,
      let p := (eY (y j)).left (IsLocalRing.closedPoint ℂ)
      ∃ (hp : (a (rot j)).left p = p)
        (ι : Y.left.presheaf.stalk p →+* PowerSeries ℂ),
        Function.Injective ι ∧
        (∃ u : Y.left.presheaf.stalk p, ι u = PowerSeries.X) ∧
        (∀ c : ℂ, ι (HodgeLean.Foundations.Curves.stalkC p c) = PowerSeries.C c) ∧
        ∀ v : Y.left.presheaf.stalk p,
          ι (s2e_fixed_point_stalkPullback Y.left (a (rot j)).left p hp v) =
            PowerSeries.rescale
              (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) /
                (orderOf (rot j) : ℂ))) (ι v) := by
  classical
  let hp (j : Fin (supplier_chart_exponents S).length) :=
    s2v_l1b_rotation_scheme_fixed Y a eY hpointAction (rot j) (y j) (hrot j).1.1
  have hdata (j : Fin (supplier_chart_exponents S).length) :=
    s2v_l1b_rotation_curve_action_expansion Y hdimY a ha1 hamul (rot j)
      (eY (y j)) (hp j) (orderOf (rot j)) (orderOf_pos (rot j))
      (pow_orderOf_eq_one (rot j))
  choose ζ hζ ι hι hX hC hact using hdata
  have hsign (j : Fin (supplier_chart_exponents S).length) :=
    SupplierTower.s2v_l1b_action_label_sign S Y hdimY a ha1 hamul C eY hpointAction
      (y j) (rot j) (hrot j).1 (hp j) (ζ j) (hζ j) (ι j) (hι j)
      (hX j) (hC j) (hact j)
  choose ε hε horient hscalar using hsign
  obtain ⟨s, hs, heps⟩ := s2v_l1b_action_orientation_constant Y hdimY
    (rsq_Quot S.χ.ker C) eY (Fin (supplier_chart_exponents S).length) y ε hε horient
  refine ⟨s, hs, ?_⟩
  intro j
  refine ⟨hp j, ι j, hι j, hX j, hC j, ?_⟩
  intro v
  have hv := hact j v
  rw [hscalar j, heps j] at hv
  exact hv

end RotationComparison

end HodgeLean.Foundations.Program.SupplierTower
