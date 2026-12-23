module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTransferJ12QuotientCycles

/-! # Supplier-chart 6b step on a power quotient of power `n = 2k` (unit U-L5c.1)
Group-generic form, over `S : SupplierChartData G`, of the 6b step in the chart form of `U` (power and
degree written separately), from `SupplierTower.s4_selected_quotient_basis_cycles` after
`n = 2k`. Same argument as `g32SchoenRoute_quotient_basis_cycles_of_power`, which is not imported.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- The 6b step on a power quotient of arbitrary power `n = 2k`, in the chart form of `U`
(`supplierChart_invariantPrimitive`'s form, power and degree written separately): a basis of the
`Φ_m`-kernel of `d^*` by cycle classes supported in the smooth locus gives `U ⊆` cycle span.
Instance of `SupplierTower.s4_selected_quotient_basis_cycles` after `n = 2k`.
Source: Schoen, Compositio Math. 65 (1988), Theorem 2.0 and §1, Lemmas 1.1-1.2;
`SupplierTower.s4_selected_quotient_basis_cycles`. -/
theorem supplierChart_quotient_basis_cycles_of_power
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hdim : TopologicalSpace.dim Y.left = 1) (n k : ℕ) (hk : 0 < k)
    (hn : 0 < n) (hdegree : n = 2 * k)
    [IsIntegral (g3_power Y n).left] [Smooth (g3_power Y n).hom]
    [IsProjective (g3_power Y n).hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (q : g3_power Y n ⟶ W) [IsFinite q.left]
    (hqsurj : Function.Surjective (Point.map q))
    (hqinv : ∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
      ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v σ ≫ q = q)
    (hquot : ∀ (Z : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ Z),
      (∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
        ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v σ ≫ f = f) →
      ∃! g : W ⟶ Z, q ≫ g = f)
    (d : W ⟶ W)
    (hgenerator : q ≫ d = supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn 1) 1 ≫ q)
    (b : Fin (Nat.totient S.m) →
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint W)) (2 * k))
    (hb : Submodule.span ℚ (Set.range b) = LinearMap.ker
      (Polynomial.aeval (s4_singularPullback d (2 * k)) (Polynomial.cyclotomic S.m ℚ)))
    (hcycles : ∀ i, ∃ z : AlgebraicCycle W.left ℚ,
      (∀ x ∈ z.support, Order.coheight x = k ∧
        ∃ U : W.left.Opens, x ∈ U ∧ Smooth (U.ι ≫ W.hom)) ∧
      ∃ c, a3b4_IsCycleClass W.hom z k c ∧ s2e_classToAbsolute W z k c = b i) :
    LinearMap.ker (Polynomial.aeval
        (homPullback (supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn 1) 1) (2 * k))
        (Polynomial.cyclotomic S.m ℚ)) ⊓
      ⨅ v : {v : Fin n → ZMod S.m // ∑ i, v i = 0},
        ⨅ σ : Equiv.Perm (Fin n),
          LinearMap.ker (homPullback (supplierChart_s2_action S Y a e n v.val σ) (2 * k) -
            LinearMap.id) ≤
      cfd_cycleSpan (g3_power Y n) k := by
  subst hdegree
  exact SupplierTower.s4_selected_quotient_basis_cycles S Y hdim (2 * k) k hk hn rfl a e ha1 hamul
    W q hqsurj hqinv hquot d hgenerator b hb hcycles

#print axioms SupplierTower.supplierChart_quotient_basis_cycles_of_power

end HodgeLean.Foundations.Program.SupplierTower
