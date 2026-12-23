module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenTransferQ3aProofs
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTransferQ3aAlgebraic
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTransferQ3SchemeOpen

/-! # Supplier-chart retype of `SchoenTransferQ3aProofs`
Group-generic copies, over `S : SupplierChartData G`, of `s4_q3a_local_multiplicities_aux` (stated over
`g32p_Supplier` in `HodgeLean.Foundations.Program.SchoenTransferQ3aProofs`). The proofs are the originals with the supplier
retyped (G34 Schoen step b, batch RT-6b); the originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace HodgeLean.Adapters HodgeLean.RealDefs
open AlgebraicGeometry.SingularCycles
open scoped BigOperators Classical
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- Retained Q3a comparison on the actual inverse-image cycle.
Source: Fulton, Intersection Theory, second edition, §§1.7 and 19.1–19.2; S4 chain Q3.1–2. -/
theorem s4_q3a_local_multiplicities {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hdim : TopologicalSpace.dim Y.left = 1) (k : ℕ) (hk : 0 < k)
    [IsIntegral (g3_power Y (2 * k)).left]
    [Smooth (g3_power Y (2 * k)).hom] [IsProjective (g3_power Y (2 * k)).hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a u ≫ a v)
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (q : g3_power Y (2 * k) ⟶ W) [IsFinite q.left]
    (hqsurj : Function.Surjective (Point.map q))
    (hqinv : ∀ (v : Fin (2 * k) → ZMod S.m) (σ : Equiv.Perm (Fin (2 * k))),
      (∑ i, v i) = 0 → supplierChart_s2_action S Y a e (2 * k) v σ ≫ q = q)
    (hqfib : ∀ x y : ComplexPoint (g3_power Y (2 * k)),
      Point.map q x = Point.map q y →
        ∃ (v : Fin (2 * k) → ZMod S.m) (σ : Equiv.Perm (Fin (2 * k))),
          (∑ i, v i) = 0 ∧ Point.map (supplierChart_s2_action S Y a e (2 * k) v σ) x = y)
    (z : AlgebraicCycle W.left ℚ)
    (hz : ∀ x ∈ z.support, Order.coheight x = k ∧
      ∃ U : W.left.Opens, x ∈ U ∧ Smooth (U.ι ≫ W.hom))
    (c : s2e_supportedClass W z k) (hc : a3b4_IsCycleClass W.hom z k c) :
    ∃ (U : W.left.Opens),
      Dense (U : Set W.left) ∧ Smooth (U.ι ≫ W.hom) ∧ Flat (q.left ∣_ U) ∧
      (∀ x ∈ z.support, x ∈ U) ∧
      ∃ (γ : AlgebraicCycle (g3_power Y (2 * k)).left ℚ), γ = ccm3_flatPullback q.left z ∧
      (∀ x ∈ γ.support, Order.coheight x = k) ∧
      (∀ x ∈ z.support,
        ∀ (y : (ccm3_inverseIdeal q.left x).subscheme)
          (hy : closure ({y} : Set (ccm3_inverseIdeal q.left x).subscheme) ∈
            irreducibleComponents (ccm3_inverseIdeal q.left x).subscheme),
          γ ((ccm3_inverseIdeal q.left x).subschemeι y) =
            z x * (genericMultiplicity q.left x y
              (ccm3_genericLength_finite_pos q x y hy).2 : ℚ)) ∧
      (AlgebraicCycle.map q.left (fun _ => k) (fun _ => k) γ =
        ∑ᶠ y : (g3_power Y (2 * k)).left,
          Function.locallyFinsuppWithin.single (q.left y)
            ((q.left.residueDegree y : ℚ) * γ y)) ∧
      a3b4_cycleSupport (g3_power Y (2 * k)).hom γ = Point.map q ⁻¹' a3b4_cycleSupport W.hom z ∧
      ∃ (hS : ∀ x, Point.map q x ∈ a3b4_cycleSupport W.hom z →
        x ∈ a3b4_cycleSupport (g3_power Y (2 * k)).hom γ),
      let β := relativeCohomologyMap ℚ (2 * k)
        (a3b4_supportPairMap (TopCat.ofHom (Point.continuousMap q))
          (a3b4_cycleSupport (g3_power Y (2 * k)).hom γ) (a3b4_cycleSupport W.hom z) hS) c
      ∀ (r : ℕ)
        (e : OpenPartialHomeomorph (ComplexPoint (g3_power Y (2 * k))) ((Fin r → ℂ) × (Fin k → ℂ)))
        (hflat : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport (g3_power Y (2 * k)).hom γ ↔ (e y).2 = 0)
        (x : ComplexPoint (g3_power Y (2 * k))),
        x ∈ e.source → x ∈ a3b4_cycleSupport (g3_power Y (2 * k)).hom γ →
        (Point.map q x).underlying ∈ U → a3b4_IsHolChart (g3_power Y (2 * k)).hom e →
        ∃ (V : Set (ComplexPoint (g3_power Y (2 * k)))) (hV : V ⊆ e.source), IsOpen V ∧ x ∈ V ∧
          (∀ y ∈ V, (Point.map q y).underlying ∈ U) ∧
          relativeCohomologyMap ℚ (2 * k)
            (a3b4_neighborhoodPairMap V (a3b4_cycleSupport (g3_power Y (2 * k)).hom γ)) β =
          a3b4_multiplicity (g3_power Y (2 * k)).hom γ x •
            chartNormalProjectionCoclass (Fin r → ℂ) k e
              (a3b4_cycleSupport (g3_power Y (2 * k)).hom γ) hflat V hV := by
  obtain ⟨hdense, hsmooth, hflat, hmem⟩ :=
    s4_q3_retained_flat_open q hqsurj z (fun x hx => (hz x hx).2)
  obtain ⟨hcoheight, hcoeff, hpush, hsupport⟩ :=
    SupplierTower.s4_q3a_retained_algebraic_comparison S Y k a e ha1 hamul W q hqsurj hqinv hqfib
      z (fun x hx => (hz x hx).1)
  let γ := ccm3_flatPullback q.left z
  have hS : ∀ x, Point.map q x ∈ a3b4_cycleSupport W.hom z →
      x ∈ a3b4_cycleSupport (g3_power Y (2 * k)).hom γ := by
    intro x hx
    rw [hsupport]
    exact hx
  refine ⟨W.hom.smoothLocus, hdense, hsmooth, hflat, hmem,
    γ, rfl, hcoheight, hcoeff, hpush, hsupport, hS, ?_⟩
  have hopen := SupplierTower.s4_q3_retained_schemeMap_isOpenMap S Y (2 * k) a e ha1 hamul
    W q hqsurj hqinv hqfib
  letI : Surjective q.left := ⟨s2_surjective_of_point_surjective q hqsurj⟩
  have hnorm := s4_q3_finite_open_pullback_isCycleClass q hopen z k hz hS c hc
  dsimp only
  intro r e hflatten x hxe hxγ hxU he
  obtain ⟨V, hVe, hVo, hxV, hV⟩ := hnorm r e hflatten x hxe hxγ he
  let Uq : Set (ComplexPoint (g3_power Y (2 * k))) :=
    (fun y => (Point.map q y).underlying) ⁻¹' (W.hom.smoothLocus : Set W.left)
  have hUq : IsOpen Uq := W.hom.smoothLocus.isOpen.preimage
    ((ComplexPoint.continuous_underlying_to_zariski W).comp (Point.continuous_map q))
  let N := V ∩ Uq
  refine ⟨N, Set.inter_subset_left.trans hVe, hVo.inter hUq, ⟨hxV, hxU⟩,
    (fun y hy => hy.2), ?_⟩
  exact a3b4a_classLocal_normalization_mono e _ hflatten Set.inter_subset_left hVe _ _ hV

end HodgeLean.Foundations.Program.SupplierTower
