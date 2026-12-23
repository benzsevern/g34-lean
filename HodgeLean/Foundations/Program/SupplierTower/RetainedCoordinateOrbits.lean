module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.RetainedModificationOpen
public import HodgeLean.Foundations.Program.SupplierTower.RetainedFinalLocallyOriented
public import HodgeLean.Foundations.Program.SchoenCycleStep1
public import HodgeLean.Foundations.Program.SchoenCycleStep1Symmetric
public import HodgeLean.Foundations.GeometricIntegralityC
public import HodgeLean.Foundations.Library.QuotientDuality.LocalOrbitHomeomorph
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

/-! # Supplier-chart retype of the retained coordinate orbit layer (L4b retype unit O6)
Group-generic copies, over `S : SupplierChartData G`, of `retainedCoordinatePointContinuous`
(`QuotientDuality.RetainedCoordinatePointAction`), `retained_coordinate_quotient_orbits`
(`QuotientDuality.RetainedCoordinateOrbits`) and `retained_coordinate_quotient_homeomorph`
(`QuotientDuality.RetainedQuotientHomeomorph`), which are stated over `g32p_Supplier`. The G32-typed suppliers are
replaced by their `SupplierTower` copies (units O2, O4 and O5). The originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.QuotientDuality

/-- The sum-zero retained coordinate subgroup acts on the complex points of the fibre power by continuous maps.
Source: Schoen (1988), §1, p. 5 (the coordinate action on the fibre power); G34 v1.5, §4.1, lem:schoenR. -/
instance retainedCoordinatePointContinuous {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) :
    ContinuousConstSMul (SupplierTower.retainedCoordinateSubgroup S Y a e ha1 hamul n)
      (ComplexPoint (g3_power Y n)) where
  continuous_const_smul g := Point.continuous_map g.val.asIso.hom

/-- The fibres of a finite categorical quotient of the fibre power by the sum-zero coordinate action are, on complex
points, exactly the orbits of the retained coordinate subgroup.
Source: Mumford–Fogarty–Kirwan, Geometric Invariant Theory, 3rd ed., Ch. 1, §1 (finite-group quotients);
G34 v1.5, §4.1, lem:schoenR. -/
theorem retained_coordinate_quotient_orbits
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral W.left] [IsProjective W.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) (q : g3_power Y n ⟶ W) [IsFinite q.left]
    (hsurj : Function.Surjective (Point.map q))
    (hinv : ∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
      ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v σ ≫ q = q)
    (hquot : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
        ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v σ ≫ f = f) →
      ∃! u : W ⟶ T, q ≫ u = f)
    (x y : ComplexPoint (g3_power Y n)) :
    Point.map q x = Point.map q y ↔
      ∃ g : SupplierTower.retainedCoordinateSubgroup S Y a e ha1 hamul n, g • x = y := by
  letI := spec_g3b_geometricallyIntegral Y
  let G := SupplierTower.retainedCoordinateSubgroup S Y a e ha1 hamul n
  let A : G → (g3_power Y n ⟶ g3_power Y n) := fun g => g.val.asIso.hom
  have hAinv : ∀ g, A g ≫ q = q := by
    intro g
    obtain ⟨v, hv, σ, hg⟩ := g.property
    change g.val.asIso.hom ≫ q = q
    rw [hg]
    exact hinv v σ hv
  have hAquot : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ g, A g ≫ f = f) → ∃! u : W ⟶ T, q ≫ u = f := by
    intro T f hf
    apply hquot T f
    intro v σ hv
    exact hf (SupplierTower.retainedCoordinateElement S Y a e ha1 hamul n v hv σ)
  letI : Surjective q.left := s2e_step1_surjective_of_complexPoint_surjective _ _ q hsurj
  constructor
  · intro hxy
    exact s2e_step1_finite_quotient_point_orbits (g3_power Y n) W G A rfl
      (fun _ _ => rfl) q hAinv hAquot x y hxy
  · rintro ⟨g, rfl⟩
    change Point.map q x = Point.map q (Point.map (A g) x)
    rw [← Point.map_comp_apply, hAinv g]

/-- The complex points of a finite categorical quotient of the fibre power by the sum-zero coordinate action are
homeomorphic to the orbit space of the retained coordinate subgroup, compatibly with the quotient map.
Source: Mumford–Fogarty–Kirwan, Geometric Invariant Theory, 3rd ed., Ch. 1, §1 (finite-group quotients);
G34 v1.5, §4.1, lem:schoenR. -/
theorem retained_coordinate_quotient_homeomorph
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral W.left] [IsProjective W.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) (q : g3_power Y n ⟶ W) [IsFinite q.left]
    (hsurj : Function.Surjective (Point.map q))
    (hinv : ∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
      ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v σ ≫ q = q)
    (hquot : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
        ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v σ ≫ f = f) →
      ∃! u : W ⟶ T, q ≫ u = f)
    : ∃ H : Quotient (MulAction.orbitRel
        (SupplierTower.retainedCoordinateSubgroup S Y a e ha1 hamul n) (ComplexPoint (g3_power Y n))) ≃ₜ
        ComplexPoint W,
      ∀ x, H (Quotient.mk _ x) = Point.map q x := by
  let G := SupplierTower.retainedCoordinateSubgroup S Y a e ha1 hamul n
  apply compact_orbit_quotient_homeomorph G (ComplexPoint (g3_power Y n)) (ComplexPoint W)
    (Point.map q) (Point.continuous_map q) hsurj
  · intro g x
    obtain ⟨v, hv, σ, hg⟩ := g.property
    change Point.map q (Point.map g.val.asIso.hom x) = Point.map q x
    rw [hg, ← Point.map_comp_apply, hinv v σ hv]
  · intro x y hxy
    exact (SupplierTower.retained_coordinate_quotient_orbits S Y W a e ha1 hamul n q hsurj hinv hquot x y).mp hxy

end HodgeLean.Foundations.Program.SupplierTower
