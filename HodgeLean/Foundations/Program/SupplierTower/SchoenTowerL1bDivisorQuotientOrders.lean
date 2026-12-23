module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bDivisorRetainedBinomial
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorEquationOfOrders
public import HodgeLean.Foundations.Program.SchoenTowerL1bKvalFactorial
public import HodgeLean.Foundations.Program.SchoenTowerL1bBranchEquations
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerInitial
public import HodgeLean.Foundations.Program.SchoenTowerL1bTransportCharacterRoot
public import HodgeLean.Foundations.Program.SchoenTowerL1bKvalMaps

/-! # Supplier-chart retype of the L1b divisor quotient prime orders and symmetric quotient
Group-generic copies, over `S : SupplierChartData G` of any finite group `G`, of
`s2v_l1b_divisor_quotient_prime_orders` (`SchoenTowerL1bDivisorQuotientOrders`) and
`s2v_l1b_divisor_symmetric_quotient` (`SchoenTowerL1bDivisorSplit`, body from its `_aux` in
`SchoenTowerL1bDivisorSplitProofs`, copied under the wrapper name).
Substitutions: `S : g32p_Supplier ↦ S : SupplierChartData G`,
`[MulAction g32p_G C] ↦ [MulAction G C]`, `g32p_exponents S ↦ supplier_chart_exponents S`,
`s2_action ↦ supplierChart_s2_action`, `s2_delta ↦ supplierChart_s2_delta`, and the G32-typed suppliers
`s2v_l1b_divisor_retained_binomial`, `s2v_l1b_divisor_quotient_incidence_orders` (unit T13) and
`s2v_l1b_divisor_quotient_prime_orders` (this unit) ↦ their `SupplierTower` copies. The other suppliers
(`s2v_l1b_signed_character_primitive`, `s2v_l1b_original_finite_field_embedding`,
`s2v_l1b_original_branches_simultaneous_equations`, `s2v_l1b_kval_stalk_factorial`,
`s2v_l1b_divisor_equation_of_orders`) are generic already. The proofs are the originals; the originals are
unchanged. Retype unit T14.
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeLean.Adapters
open scoped BigOperators Manifold ContDiff OnePoint Classical
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

section QuotientOrders
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- At a quotient point, the branch germs are nonzero and a residual character function has an `m`-th power
whose quotient prime orders agree mod `m` with the exponent-weighted branch orders. Generic retype of
`HodgeLean.Foundations.Program.s2v_l1b_divisor_quotient_prime_orders` over a supplier chart
`S : SupplierChartData G` of any finite group. Source: Schoen (1988), Lemmas 2.2 and 2.5, printed pp. 13
and 15. -/
theorem s2v_l1b_divisor_quotient_prime_orders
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
    (hexp : ∀ t : Fin (supplier_chart_exponents S).length, 0 < (supplier_chart_exponents S).get (t) ∧ (supplier_chart_exponents S).get (t) < S.m)
    (hpair : ∀ i : Fin r,
      (supplier_chart_exponents S).get (σ ⟨2 * i.val, by omega⟩) +
      (supplier_chart_exponents S).get (σ ⟨2 * i.val + 1, by omega⟩) = S.m)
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
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hcomparison :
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
                (orderOf (rot j) : ℂ))) (ι v))
    (t : W₀.left.functionField) (τ : W₀.left.functionField ≃+* W₀.left.functionField)
    (ht : t ≠ 0)
    (hτ : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      W₀.left.fromSpecStalk (genericPoint W₀.left) =
      W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ d₀.left)
    (hcharacter : τ t = ((Scheme.ΓSpecIso ↧ℂ).inv ≫ W₀.hom.appTop ≫
      W₀.left.germToFunctionField ⊤).hom
      (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))) * t)
    (hcurve : ∀ (κZ : Z.left.functionField ⟶ Y.left.functionField)
      (τY : Y.left.functionField ≃+* Y.left.functionField)
      (u : Y.left.functionField) (v : Z.left.functionField),
      Spec.map κZ ≫ Z.left.fromSpecStalk (genericPoint Z.left) =
        Y.left.fromSpecStalk (genericPoint Y.left) ≫ p₀.left →
      Spec.map (CommRingCat.ofHom τY.toRingHom) ≫
          Y.left.fromSpecStalk (genericPoint Y.left) =
        Y.left.fromSpecStalk (genericPoint Y.left) ≫
          (a (e.symm (Multiplicative.ofAdd (1 : ZMod S.m)))).left →
      u ≠ 0 → u ^ S.m = κZ.hom v →
      τY u = ((Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫
        Y.left.germToFunctionField ⊤).hom
          (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))) * u →
      ∀ (z₀ : ComplexPoint Z) (A B : Z.left.presheaf.stalk z₀.underlying),
        A ≠ 0 → B ≠ 0 →
        v = algebraMap (Z.left.presheaf.stalk z₀.underlying) Z.left.functionField A /
          algebraMap (Z.left.presheaf.stalk z₀.underlying) Z.left.functionField B →
        ∀ π : Z.left.presheaf.stalk z₀.underlying, _root_.Prime π →
        Int.ModEq (S.m : ℤ)
          (((emultiplicity π A).toNat : ℤ) - ((emultiplicity π B).toNat : ℤ))
          (∑ j, if Point.map p₀ (eY (y j)) = z₀
            then ((supplier_chart_exponents S).get j : ℤ) else 0))
    (κ₀ : B₀.left.functionField ⟶ W₀.left.functionField)
    (hκ₀ : Spec.map κ₀ ≫ B₀.left.fromSpecStalk (genericPoint B₀.left) =
      W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ β₀.left)
    (x₀ : ComplexPoint B₀) (V₀ : B₀.left.affineOpens)
    (hx₀ : x₀.underlying ∈ V₀.1) (g₀ : Fin (2 * r) → Γ(B₀.left, V₀))
    (hg₀ : ∀ j, (s2c_branchIdeal Z B₀ h γ
      (Point.map p₀ (eY (y (σ j))))).ideal V₀ = Ideal.span {g₀ j}) :
    let R := B₀.left.presheaf.stalk x₀.underlying
    let ρ := s2v_l1b_kval_stalkMap B₀.left x₀.underlying κ₀
    let g := fun j => (B₀.left.presheaf.germ V₀.1 x₀.underlying hx₀).hom (g₀ j)
    (∀ j, g j ≠ 0) ∧
    ∃ A B : R, A ≠ 0 ∧ B ≠ 0 ∧ t ^ S.m = ρ A / ρ B ∧
      ∀ p : R, Prime p →
        Int.ModEq (S.m : ℤ)
          (((emultiplicity p A).toNat : ℤ) - ((emultiplicity p B).toNat : ℤ))
          (∑ j, ((supplier_chart_exponents S).get (σ j) : ℤ) *
            ((emultiplicity p (g j)).toNat : ℤ)) := by
  let ζ := Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))
  let c := ((Scheme.ΓSpecIso ↧ℂ).inv ≫ W₀.hom.appTop ≫
    W₀.left.germToFunctionField ⊤).hom
  have hζ : (c ζ) ^ S.m = 1 := by
    rw [← map_pow, (s2v_l1b_signed_character_primitive S.m (NeZero.ne S.m) s hs).pow_eq_one,
      map_one]
  obtain ⟨v, hv⟩ := SupplierTower.s2v_l1b_divisor_retained_binomial S Y Z W₀ B₀ a e ha1 hamul hinj
    p₀ hp₀ hpsurj hporbit (h + 1) hh q₀ hqinv hq γ hγsurj hγinv hγ β₀ hβ₀
    d₀ hd₀ hgenerator κ₀ hκ₀ τ hτ t (c ζ) hζ hcharacter
  obtain ⟨A, B, hB, hAB⟩ := IsFractionRing.div_surjective
    (B₀.left.presheaf.stalk x₀.underlying) v
  have hB' : B ≠ 0 := nonZeroDivisors.ne_zero hB
  have hvne : v ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hv
    exact pow_ne_zero S.m ht hv
  have hA : A ≠ 0 := by
    intro hz
    rw [hz, map_zero, zero_div] at hAB
    exact hvne hAB.symm
  have hpow : t ^ S.m =
      s2v_l1b_kval_stalkMap (K := W₀.left.functionField) B₀.left x₀.underlying κ₀ A /
      s2v_l1b_kval_stalkMap (K := W₀.left.functionField) B₀.left x₀.underlying κ₀ B := by
    rw [hv, s2v_l1b_kval_stalkMap, RingHom.comp_apply, RingHom.comp_apply,
      ← map_div₀, hAB]
  obtain ⟨hg_ne, horders⟩ := SupplierTower.s2v_l1b_divisor_quotient_incidence_orders S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator s hs hcomparison t τ ht hτ hcharacter hcurve κ₀ hκ₀ x₀ V₀ hx₀ g₀ hg₀ A B hA hB' hpow
  exact ⟨hg_ne, A, B, hA, hB', hpow, horders⟩

end QuotientOrders

section SymmetricQuotient
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The symmetric quotient gives a local unit and rational m-th-power correction to the total branch product.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_symmetric_quotient` over a supplier chart
`S : SupplierChartData G` of any finite group. Source: Schoen (1988), Lemmas 2.2 and 2.5, printed pp. 13 and
15. -/
theorem s2v_l1b_divisor_symmetric_quotient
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
    (hexp : ∀ t : Fin (supplier_chart_exponents S).length, 0 < (supplier_chart_exponents S).get (t) ∧ (supplier_chart_exponents S).get (t) < S.m)
    (hpair : ∀ i : Fin r,
      (supplier_chart_exponents S).get (σ ⟨2 * i.val, by omega⟩) +
      (supplier_chart_exponents S).get (σ ⟨2 * i.val + 1, by omega⟩) = S.m)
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
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hcomparison :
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
                (orderOf (rot j) : ℂ))) (ι v))
    (t : W₀.left.functionField) (τ : W₀.left.functionField ≃+* W₀.left.functionField)
    (ht : t ≠ 0)
    (hτ : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      W₀.left.fromSpecStalk (genericPoint W₀.left) =
      W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ d₀.left)
    (hcharacter : τ t = ((Scheme.ΓSpecIso ↧ℂ).inv ≫ W₀.hom.appTop ≫
      W₀.left.germToFunctionField ⊤).hom
      (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))) * t)
    (hcurve : ∀ (κZ : Z.left.functionField ⟶ Y.left.functionField)
      (τY : Y.left.functionField ≃+* Y.left.functionField)
      (u : Y.left.functionField) (v : Z.left.functionField),
      Spec.map κZ ≫ Z.left.fromSpecStalk (genericPoint Z.left) =
        Y.left.fromSpecStalk (genericPoint Y.left) ≫ p₀.left →
      Spec.map (CommRingCat.ofHom τY.toRingHom) ≫
          Y.left.fromSpecStalk (genericPoint Y.left) =
        Y.left.fromSpecStalk (genericPoint Y.left) ≫
          (a (e.symm (Multiplicative.ofAdd (1 : ZMod S.m)))).left →
      u ≠ 0 → u ^ S.m = κZ.hom v →
      τY u = ((Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫
        Y.left.germToFunctionField ⊤).hom
          (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))) * u →
      ∀ (z₀ : ComplexPoint Z) (A B : Z.left.presheaf.stalk z₀.underlying),
        A ≠ 0 → B ≠ 0 →
        v = algebraMap (Z.left.presheaf.stalk z₀.underlying) Z.left.functionField A /
          algebraMap (Z.left.presheaf.stalk z₀.underlying) Z.left.functionField B →
        ∀ π : Z.left.presheaf.stalk z₀.underlying, _root_.Prime π →
        Int.ModEq (S.m : ℤ)
          (((emultiplicity π A).toNat : ℤ) - ((emultiplicity π B).toNat : ℤ))
          (∑ j, if Point.map p₀ (eY (y j)) = z₀
            then ((supplier_chart_exponents S).get j : ℤ) else 0)) :
    ∃ κ₀ : B₀.left.functionField ⟶ W₀.left.functionField,
      (Spec.map κ₀ ≫ B₀.left.fromSpecStalk (genericPoint B₀.left) =
        W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ β₀.left) ∧
      ∀ x₀ : ComplexPoint B₀,
      ∃ (V₀ : B₀.left.affineOpens) (hx₀ : x₀.underlying ∈ V₀.1)
        (g₀ : Fin (2 * r) → Γ(B₀.left, V₀))
        (ε₀ : (B₀.left.presheaf.stalk x₀.underlying)ˣ)
        (A₀ B₁ : B₀.left.presheaf.stalk x₀.underlying),
        A₀ ≠ 0 ∧ B₁ ≠ 0 ∧
        (∀ j, (s2c_branchIdeal Z B₀ h γ (Point.map p₀ (eY (y (σ j))))).ideal V₀ =
          Ideal.span {g₀ j}) ∧
        let ρ₀ := s2v_l1b_kval_stalkMap B₀.left x₀.underlying κ₀
        t ^ S.m * (ρ₀ B₁) ^ S.m =
          ρ₀ (ε₀ : B₀.left.presheaf.stalk x₀.underlying) *
          (∏ j, ρ₀ ((B₀.left.presheaf.germ V₀.1 x₀.underlying hx₀).hom (g₀ j)) ^
            (supplier_chart_exponents S).get (σ j)) * (ρ₀ A₀) ^ S.m := by
  obtain ⟨κ₀, hκinj, hκ₀, hκfin⟩ :=
    s2v_l1b_original_finite_field_embedding p₀ hpsurj (h + 1) q₀ γ
      hγsurj β₀ hβ₀
  refine ⟨κ₀, hκ₀, ?_⟩
  intro x₀
  obtain ⟨V₀, hx₀, hV₀, g₀, hg₀⟩ :=
    s2v_l1b_original_branches_simultaneous_equations Z B₀ B₀ hdimZ h γ
      hγsurj hγinv hγ (fun j : Fin (2 * r) => Point.map p₀ (eY (y (σ j))))
      (𝟙 B₀) x₀ ⊤ (by trivial)
  have hg₀' : ∀ j, (s2c_branchIdeal Z B₀ h γ
      (Point.map p₀ (eY (y (σ j))))).ideal V₀ = Ideal.span {g₀ j} := by
    simpa only [Over.id_left, Scheme.IdealSheafData.comap_id] using hg₀
  obtain ⟨hg_ne, A, B, hA, hB, hpow, horders⟩ :=
    SupplierTower.s2v_l1b_divisor_quotient_prime_orders S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator s hs hcomparison t τ ht hτ hcharacter hcurve κ₀ hκ₀ x₀ V₀ hx₀ g₀ hg₀'
  letI := s2v_l1b_kval_stalk_factorial B₀ x₀.underlying
  let ρ := s2v_l1b_kval_stalkMap (K := W₀.left.functionField) B₀.left x₀.underlying κ₀
  have hρ : Function.Injective ρ := κ₀.hom.injective.comp
    (IsFractionRing.injective (B₀.left.presheaf.stalk x₀.underlying) B₀.left.functionField)
  obtain ⟨ε, A', B', hA', hB', heq⟩ := s2v_l1b_divisor_equation_of_orders ρ hρ
    (fun j => (B₀.left.presheaf.germ V₀.1 x₀.underlying hx₀).hom (g₀ j))
    (fun j => (supplier_chart_exponents S).get (σ j)) hg_ne S.m
    (by have := S.three_le; omega) t A B hA hB hpow horders
  exact ⟨V₀, hx₀, g₀, ε, A', B', hA', hB', hg₀', heq⟩

end SymmetricQuotient

end HodgeLean.Foundations.Program.SupplierTower
