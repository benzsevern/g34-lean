module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierTower.SchoenSumZeroAction
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bDivisorProductAction
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bDivisorProductActionL4b
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerFullOrbits
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerFullOrbitsL4b
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerOrbitDescent
public import HodgeLean.Foundations.Program.SchoenPowerComplexPoints

/-! # Supplier-chart retype of the L1b product character, sum-zero invariance and full categorical quotient
Group-generic copies, over `S : SupplierChartData G` of any finite group `G`, of
`s2v_l1b_divisor_product_function_sum_zero`, `s2v_l1b_divisor_product_function_character`
(`SchoenTowerL1bDivisorProductAction`) and `s2v_l1b_full_coordinate_categorical_quotient`
(`SchoenTowerL1bKummerFullQuotient`).
Substitutions: `S : g32p_Supplier ↦ S : SupplierChartData G`,
`s2_action ↦ supplierChart_s2_action`, and the G32-typed suppliers
`s2v_l1b_divisor_product_function_eigenvalues`, `s2v_l1b_fullCoordinateGroup`,
`s2v_l1b_fullCoordinateGroup_finite`, `s2v_l1b_full_action_powerMap`,
`s2v_l1b_full_coordinate_point_orbits` and `s2_coordinateActionIso` ↦ their `SupplierTower` copies
(units T8, T4, T8, T5, T9 and main). The proofs are the originals; the originals are unchanged. Retype unit T11.
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry HodgeLean.Adapters
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

section ProductCharacter
set_option maxHeartbeats 400000

/-- The sum-zero coordinate action fixes a product of functions with the same character.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_product_function_sum_zero` over a supplier
chart `S : SupplierChartData G` of any finite group. -/
theorem s2v_l1b_divisor_product_function_sum_zero
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [LocallyOfFiniteType Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (n : ℕ) [IsIntegral (g3_power Y n).left]
    [∀ g, IsDominant (a g).left]
    (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n))
    [IsDominant (supplierChart_s2_action S Y a e n v σ).left]
    (χ : Multiplicative (ZMod S.m) →* ℂˣ) (u : Y.left.functionField)
    (heigen : ∀ g, s2v_l1b_functionFieldPullback (a g).left u =
      ((Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫
        Y.left.germToFunctionField ⊤).hom (χ (e g) : ℂ) * u)
    (hv : ∑ j, v j = 0) :
    s2v_l1b_functionFieldPullback (supplierChart_s2_action S Y a e n v σ).left
      (s2v_l1b_divisor_product_function Y n u) =
        s2v_l1b_divisor_product_function Y n u := by
  have H := SupplierTower.s2v_l1b_divisor_product_function_eigenvalues S Y a e n v σ u
    (fun j => (χ (.ofAdd (v j)) : ℂ)) (fun j => by
      simpa only [e.apply_symm_apply] using heigen (e.symm (.ofAdd (v j))))
  have hprod : (∏ j, (χ (.ofAdd (v j)) : ℂ)) = 1 := by
    change (∏ j, Units.coeHom ℂ (χ (.ofAdd (v j)))) = 1
    rw [← map_prod (Units.coeHom ℂ), ← map_prod χ,
      ← ofAdd_sum, hv]
    exact map_one ((Units.coeHom ℂ).comp χ)
  rw [hprod, map_one, one_mul] at H
  exact H

/-- The total coordinate character is the character evaluated at the sum of the translations.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_product_function_character` over a supplier
chart `S : SupplierChartData G` of any finite group. -/
theorem s2v_l1b_divisor_product_function_character
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [LocallyOfFiniteType Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (n : ℕ) [IsIntegral (g3_power Y n).left]
    [∀ g, IsDominant (a g).left]
    (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n))
    [IsDominant (supplierChart_s2_action S Y a e n v σ).left]
    (χ : Multiplicative (ZMod S.m) →* ℂˣ) (u : Y.left.functionField)
    (heigen : ∀ g, s2v_l1b_functionFieldPullback (a g).left u =
      ((Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫
        Y.left.germToFunctionField ⊤).hom (χ (e g) : ℂ) * u) :
    s2v_l1b_functionFieldPullback (supplierChart_s2_action S Y a e n v σ).left
      (s2v_l1b_divisor_product_function Y n u) =
        ((Scheme.ΓSpecIso ↧ℂ).inv ≫ (g3_power Y n).hom.appTop ≫
          (g3_power Y n).left.germToFunctionField ⊤).hom
            (χ (.ofAdd (∑ j, v j)) : ℂ) * s2v_l1b_divisor_product_function Y n u := by
  have H := SupplierTower.s2v_l1b_divisor_product_function_eigenvalues S Y a e n v σ u
    (fun j => (χ (.ofAdd (v j)) : ℂ)) (fun j => by
      simpa only [e.apply_symm_apply] using heigen (e.symm (.ofAdd (v j))))
  have hprod : (∏ j, (χ (.ofAdd (v j)) : ℂ)) = (χ (.ofAdd (∑ j, v j)) : ℂ) := by
    change (∏ j, Units.coeHom ℂ (χ (.ofAdd (v j)))) = _
    rw [← map_prod (Units.coeHom ℂ), ← map_prod χ, ← ofAdd_sum]
    rfl
  rw [hprod] at H
  exact H

end ProductCharacter

section FullCategoricalQuotient
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual original composite is a categorical quotient by all coordinate
translations and permutations.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_full_coordinate_categorical_quotient` over a supplier
chart `S : SupplierChartData G` of any finite group. -/
theorem s2v_l1b_full_coordinate_categorical_quotient
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z B : Over (Spec ↧ℂ))
    [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (p : Y ⟶ Z) (hp : ∀ u, a u ≫ p = p)
    (hpsurj : Function.Surjective (Point.map p))
    (hporbit : ∀ x y : ComplexPoint Y, Point.map p x = Point.map p y ↔
      ∃ u, Point.map (a u) x = y)
    (n : ℕ) [IsIntegral (g3_power Y n).left]
    [IsProjective (g3_power Y n).hom] [IsProjective (g3_power Z n).hom]
    (γ : g3_power Z n ⟶ B) (hγsurj : Function.Surjective (Point.map γ))
    (hγinv : ∀ τ, s2_permute Z n τ ≫ γ = γ)
    (hγ : ∀ (T : Over (Spec ↧ℂ)) (g : g3_power Z n ⟶ T),
      (∀ τ, s2_permute Z n τ ≫ g = g) → ∃! u : B ⟶ T, γ ≫ u = g)
    (f : g3_power Y n ⟶ B) [IsFinite f.left]
    (hfac : f = s2_powerMap p n ≫ γ) :
    ∀ (T : Over (Spec ↧ℂ)) (g : g3_power Y n ⟶ T),
      (∀ v τ, supplierChart_s2_action S Y a e n v τ ≫ g = g) →
      ∃! u : B ⟶ T, f ≫ u = g := by
  let G := SupplierTower.s2v_l1b_fullCoordinateGroup S Y a e ha1 hamul n
  letI : Finite G := SupplierTower.s2v_l1b_fullCoordinateGroup_finite S Y a e ha1 hamul n
  let ρ : G →* Aut (g3_power Y n) := G.subtype
  have hinv : ∀ g, (ρ g).asIso.hom ≫ f = f := by
    intro g
    obtain ⟨v, τ, hg⟩ := g.property
    change g.val.asIso.hom ≫ f = f
    rw [hg, hfac, ← Category.assoc,
      SupplierTower.s2v_l1b_full_action_powerMap S Y Z a e p hp n v τ, Category.assoc, hγinv]
  have hsurj : Function.Surjective (Point.map f) := by
    intro b
    obtain ⟨z, hz⟩ := hγsurj b
    obtain ⟨y, hy⟩ := s2_powerMap_point_surjective p hpsurj n z
    refine ⟨y, ?_⟩
    change y ≫ f = b
    rw [hfac, ← Category.assoc]
    change Point.map γ (Point.map (s2_powerMap p n) y) = b
    rw [hy, hz]
  have horbit : ∀ x y : ComplexPoint (g3_power Y n),
      Point.map f x = Point.map f y ↔ ∃ g, Point.map (ρ g).asIso.hom x = y := by
    intro x y
    rw [hfac, SupplierTower.s2v_l1b_full_coordinate_point_orbits S Y Z B a e p hp hporbit n γ hγinv hγ]
    constructor
    · rintro ⟨v, τ, hxy⟩
      exact ⟨⟨Aut.of (SupplierTower.s2_coordinateActionIso S Y a e ha1 hamul n v τ), v, τ, rfl⟩, hxy⟩
    · rintro ⟨g, hxy⟩
      obtain ⟨v, τ, hg⟩ := g.property
      refine ⟨v, τ, ?_⟩
      change Point.map g.val.asIso.hom x = y at hxy
      rwa [hg] at hxy
  intro T g hg
  apply s2v_l1b_categorical_quotient_of_point_orbits (g3_power Y n) B G ρ f hsurj hinv horbit T g
  intro k
  obtain ⟨v, τ, hk⟩ := k.property
  change k.val.asIso.hom ≫ g = g
  rw [hk]
  exact hg v τ

end FullCategoricalQuotient

end HodgeLean.Foundations.Program.SupplierTower
