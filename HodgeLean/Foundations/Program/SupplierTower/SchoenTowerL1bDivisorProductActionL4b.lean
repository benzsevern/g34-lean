module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1a
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bDivisorProductAction
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorCharacterPowers
public import HodgeLean.Foundations.Program.SchoenTowerL1bTransportConstants
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerFinite

/-! # Supplier-chart retype of the L1b product eigenvalues, curve character and full-group finiteness
Group-generic copies, over `S : SupplierChartData G` of any finite group `G`, of
`s2v_l1b_divisor_product_function_eigenvalues` (`SchoenTowerL1bDivisorProductAction`),
`s2v_l1b_divisor_curve_character_all` (`SchoenTowerL1bDivisorProductCharacter`) and
`s2v_l1b_fullCoordinateGroup_finite` (`SchoenTowerL1bKummerFullAction`).
Substitutions: `S : g32p_Supplier ↦ S : SupplierChartData G`,
`s2_action ↦ supplierChart_s2_action`, and the G32-typed suppliers `s2v_l1b_divisor_product_function_action`,
`s2v_l1b_divisor_original_action` and `s2v_l1b_fullCoordinateGroup` ↦ their `SupplierTower` copies
(units T4, T3, T4). The proofs are the originals; the originals are unchanged. Retype unit T8.
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry HodgeLean.Adapters
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

section ProductEigenvalues
set_option maxHeartbeats 400000

/-- Coordinate eigenvalues multiply in the actual field of the power.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_product_function_eigenvalues` over a supplier
chart `S : SupplierChartData G` of any finite group. -/
theorem s2v_l1b_divisor_product_function_eigenvalues
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [LocallyOfFiniteType Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (n : ℕ) [IsIntegral (g3_power Y n).left]
    [∀ g, IsDominant (a g).left]
    (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n))
    [IsDominant (supplierChart_s2_action S Y a e n v σ).left]
    (u : Y.left.functionField) (c : Fin n → ℂ)
    (heigen : ∀ j,
      s2v_l1b_functionFieldPullback (a (e.symm (.ofAdd (v j)))).left u =
        ((Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫
          Y.left.germToFunctionField ⊤).hom (c j) * u) :
    s2v_l1b_functionFieldPullback (supplierChart_s2_action S Y a e n v σ).left
      (s2v_l1b_divisor_product_function Y n u) =
        ((Scheme.ΓSpecIso ↧ℂ).inv ≫ (g3_power Y n).hom.appTop ≫
          (g3_power Y n).left.germToFunctionField ⊤).hom (∏ j, c j) *
            s2v_l1b_divisor_product_function Y n u := by
  letI : ∀ j : Fin n, IsDominant (g3_proj Y n j).left :=
    s2v_l1b_divisor_projection_dominant Y n
  let cY : CommRingCat.of ℂ ⟶ Y.left.functionField :=
    (Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫ Y.left.germToFunctionField ⊤
  let cP : CommRingCat.of ℂ ⟶ (g3_power Y n).left.functionField :=
    (Scheme.ΓSpecIso ↧ℂ).inv ≫ (g3_power Y n).hom.appTop ≫
      (g3_power Y n).left.germToFunctionField ⊤
  have hc (j : Fin n) :
      s2v_l1b_functionFieldPullback (g3_proj Y n (σ.symm j)).left (cY.hom (c j)) =
        cP.hom (c j) := by
    have H : cY ≫ s2v_l1b_functionFieldPullback (g3_proj Y n (σ.symm j)).left = cP := by
      apply s2v_l1b_generic_constants
      rw [s2v_l1b_functionFieldPullback_generic_square, Category.assoc, Over.w]
    exact congrArg (fun k : CommRingCat.of ℂ ⟶ (g3_power Y n).left.functionField => k.hom (c j)) H
  rw [SupplierTower.s2v_l1b_divisor_product_function_action]
  change _ = cP.hom (∏ j, c j) * _
  simp_rw [heigen, map_mul]
  change (∏ j, s2v_l1b_functionFieldPullback (g3_proj Y n (σ.symm j)).left
    (cY.hom (c j)) * s2v_l1b_functionFieldPullback (g3_proj Y n (σ.symm j)).left u) = _
  simp_rw [hc]
  rw [Finset.prod_mul_distrib, ← map_prod]
  congr 1
  exact Equiv.prod_comp σ.symm (fun j => s2v_l1b_functionFieldPullback (g3_proj Y n j).left u)

end ProductEigenvalues

section CurveCharacter
/- The options of the original module `SchoenTowerL1bDivisorProductCharacter`, kept exactly. -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A generator eigenvalue extends to the full curve character along the retained cyclic equivalence.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_curve_character_all` over a supplier chart
`S : SupplierChartData G` of any finite group. -/
theorem s2v_l1b_divisor_curve_character_all
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (χ : Multiplicative (ZMod S.m) →* ℂˣ)
    (τ : Y.left.functionField ≃+* Y.left.functionField)
    (hτ : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      Y.left.fromSpecStalk (genericPoint Y.left) =
      Y.left.fromSpecStalk (genericPoint Y.left) ≫
        (a (e.symm (.ofAdd (1 : ZMod S.m)))).left)
    (u : Y.left.functionField)
    (hu : τ u = ((Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫
      Y.left.germToFunctionField ⊤).hom (χ (.ofAdd (1 : ZMod S.m)) : ℂ) * u)
    (g : S.H ⧸ S.χ.ker) :
    letI : IsIso (a g) :=
      (SupplierTower.s2v_l1b_divisor_original_action S Y a ha1 hamul g).asIso.isIso_hom
    s2v_l1b_functionFieldPullback (a g).left u =
      ((Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫
        Y.left.germToFunctionField ⊤).hom (χ (e g) : ℂ) * u := by
  letI : IsIso (a g) :=
    (SupplierTower.s2v_l1b_divisor_original_action S Y a ha1 hamul g).asIso.isIso_hom
  let cY : CommRingCat.of ℂ ⟶ Y.left.functionField :=
    (Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫ Y.left.germToFunctionField ⊤
  let g₀ := e.symm (.ofAdd (1 : ZMod S.m))
  let k := (e g).toAdd.val
  have hgp : g₀ ^ k = g := by
    apply e.injective
    rw [map_pow, show e g₀ = .ofAdd (1 : ZMod S.m) from e.apply_symm_apply _]
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    exact congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val (e g).toAdd)
  let ξ := cY.hom (χ (.ofAdd (1 : ZMod S.m)) : ℂ)
  have hconstants := s2v_l1b_generic_constants Y Y (CommRingCat.ofHom τ.toRingHom) (by
    rw [hτ, Category.assoc, Over.w])
  have hξ : τ ξ = ξ :=
    congrArg (fun f : CommRingCat.of ℂ ⟶ Y.left.functionField =>
      f.hom (χ (.ofAdd (1 : ZMod S.m)) : ℂ)) hconstants
  have H := s2v_l1b_divisor_character_power Y (S.H ⧸ S.χ.ker) a ha1 hamul
    g₀ τ hτ u ξ hξ hu k
  let η : Multiplicative (ZMod S.m) →* Y.left.functionField :=
    cY.hom.toMonoidHom.comp ((Units.coeHom ℂ).comp χ)
  have hscalar : ξ ^ k = cY.hom (χ (e g) : ℂ) := by
    change ξ ^ k = η (e g)
    rw [show ξ = η (e g₀) by
      change cY.hom (χ (.ofAdd (1 : ZMod S.m)) : ℂ) = cY.hom (χ (e g₀) : ℂ)
      rw [show e g₀ = .ofAdd (1 : ZMod S.m) from e.apply_symm_apply _]]
    rw [← map_pow, ← map_pow, hgp]
  simpa only [hgp, hscalar] using H

end CurveCharacter

section FullCoordinateGroupFinite
/- The options of the original module `SchoenTowerL1bKummerFullAction`, kept exactly. -/
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Only finitely many retained full coordinate automorphisms occur.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_fullCoordinateGroup_finite` over a supplier chart
`S : SupplierChartData G` of any finite group. -/
theorem s2v_l1b_fullCoordinateGroup_finite
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (n : ℕ) :
    Finite (SupplierTower.s2v_l1b_fullCoordinateGroup S Y a e ha1 hamul n) := by
  let A : ((Fin n → ZMod S.m) × Equiv.Perm (Fin n)) →
      (g3_power Y n ⟶ g3_power Y n) := fun p => supplierChart_s2_action S Y a e n p.1 p.2
  letI : Finite (Set.range A) := (Set.finite_range A).to_subtype
  let F : SupplierTower.s2v_l1b_fullCoordinateGroup S Y a e ha1 hamul n → Set.range A := fun g =>
    ⟨g.val.asIso.hom, by
      obtain ⟨v, τ, hg⟩ := g.property
      exact ⟨(v, τ), hg.symm⟩⟩
  apply Finite.of_injective F
  intro f g hfg
  apply Subtype.ext
  apply Aut.ext
  apply Iso.ext
  exact congrArg Subtype.val hfg

end FullCoordinateGroupFinite

end HodgeLean.Foundations.Program.SupplierTower
