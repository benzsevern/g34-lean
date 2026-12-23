module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenCycleC2LinearHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC2SupportHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC2DeckTransportHelpers
public import HodgeLean.Foundations.Program.SchoenCycleOrbitHelpers
public import HodgeLean.Foundations.Program.G32Native.CanonicalOrbitClasses
public import HodgeLean.Foundations.Program.G32Native.CollectedPrimeProjection
public import HodgeLean.Foundations.Program.G32Native.TowerClassAdjointComparison
public import HodgeLean.Foundations.Program.G32Native.TowerOrbitClasses
public import HodgeLean.Foundations.Library.QuotientDuality.RetainedCyclePrimePushforward

/-! # Supplier-chart retype of `G32PartFree.TowerP3aClasses`
Selected tower P3a classes (T14 class field): from the T13 inverse-orbit equation, the orbit cycles
of a final component carry cycle classes on the final stage and on `W₀` whose transfer is the basis
vector. Group-generic copies, over `S : SupplierChartData GS`, of
`G32PartFree.pf_selected_tower_forward_vector` and `G32PartFree.pf_selected_tower_p3a_classes`,
which are stated over `g32p_Supplier`. The proofs are the originals with the supplier retyped; the
originals are unchanged and not imported. The supplier's group is named `GS` because the originals
use `G` for the transfer map.
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Foundations.QuotientDuality HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Program.G32Native
open scoped BigOperators Classical
namespace HodgeLean.Foundations.Program.SupplierTower

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- T13's inverse pullbacks give T11's forward-component vector equation for
any normalized representatives of the same orbit. No coefficients are relabeled.
Supplier-chart form of `G32PartFree.pf_selected_tower_forward_vector` (itself the
Part-free form of `G32Native.selected_tower_forward_vector`).
Source: Fulton, Intersection Theory, 19.2; Schoen (1988), printed p. 15. -/
theorem pf_selected_tower_forward_vector
    {GS : Type} [Group GS] [Finite GS] (S : SupplierChartData GS) (k : ℕ)
    {Q W W₀ N : Over (Spec ↧ℂ)} [IsIntegral Q.left]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
    (eWr : N ≅ W) (d : N ⟶ N) (horder : End.of d ^ S.m = 1)
    (ι : Q ⟶ W) [IsClosedImmersion ι.left]
    (U : W.left.Opens) (hU : Set.range ι.left ⊆ U)
    (hsm : Smooth (U.ι ≫ W.hom))
    (hcodim : ∀ x ∈ (s2e_componentCycle ι ℚ).support, Order.coheight x = k)
    (cSeed : s2e_supportedClass W (s2e_componentCycle ι ℚ) k)
    (hcSeed : a3b4_IsCycleClass W.hom (s2e_componentCycle ι ℚ) k cSeed)
    (c : ∀ t : Fin S.m, s2e_supportedClass W
      (s2e_componentCycle (ι ≫ (End.of (eWr.inv ≫ d ≫ eWr.hom) ^ t.val).asHom) ℚ) k)
    (hc : ∀ t : Fin S.m, a3b4_IsCycleClass W.hom
      (s2e_componentCycle (ι ≫ (End.of (eWr.inv ≫ d ≫ eWr.hom) ^ t.val).asHom) ℚ) k (c t))
    (G : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint W)) (2 * k) →ₗ[ℚ]
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint W₀)) (2 * k))
    (a : Fin (Nat.totient S.m) → Fin S.m → ℚ)
    (v : Fin (Nat.totient S.m) → AlgebraicTopology.Singular.Cohomology ℚ
      (TopCat.of (ComplexPoint W₀)) (2 * k))
    (hT13 : ∀ j, v j = G (∑ t : Fin S.m, a j t •
      s2e_pullback ℚ ((End.of (eWr.inv ≫ d ≫ eWr.hom) ^ (S.m - t.val)).asHom)
        (2 * k) (s2e_classToAbsolute W (s2e_componentCycle ι ℚ) k cSeed))) :
    ∀ j, G (∑ t : Fin S.m, a j t • s2e_classToAbsolute W
      (s2e_componentCycle (ι ≫ (End.of (eWr.inv ≫ d ≫ eWr.hom) ^ t.val).asHom) ℚ)
      k (c t)) = v j := by
  have hm : 0 < S.m := by have := S.three_le; omega
  have hperiod : End.of (eWr.inv ≫ d ≫ eWr.hom) ^ S.m = 1 := by
    have ho := congrArg eWr.conj horder
    rw [map_pow, map_one] at ho
    have he : eWr.conj (End.of d) = End.of (eWr.inv ≫ d ≫ eWr.hom) := by
      apply End.ext
      rw [Iso.conj_apply_asHom]
    rw [he] at ho
    exact ho
  have habs (t : Fin S.m) :
      s2e_classToAbsolute W
        (s2e_componentCycle (ι ≫ (End.of (eWr.inv ≫ d ≫ eWr.hom) ^ t.val).asHom) ℚ)
        k (c t) =
      s2e_pullback ℚ ((End.of (eWr.inv ≫ d ≫ eWr.hom) ^ (S.m - t.val)).asHom)
        (2 * k) (s2e_classToAbsolute W (s2e_componentCycle ι ℚ) k cSeed) := by
    let := s2e_generator_power_isIso (eWr.inv ≫ d ≫ eWr.hom) hm.ne' hperiod t.val
    have he := s2e_componentCycle_absolute_deck_transport ι
      (End.of (eWr.inv ≫ d ≫ eWr.hom) ^ t.val).asHom k U hU hsm hcodim
      cSeed (c t) hcSeed (hc t)
    rw [endomorphism_inverse_power _ S.m hm hperiod t] at he
    exact he
  intro j
  rw [hT13 j]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [habs t]

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The selected tower's T14 class field from intrinsic P3a normalization,
T12 projection, and the retained T13 inverse-orbit equation.
Supplier-chart form of `G32PartFree.pf_selected_tower_p3a_classes` (itself the
Part-free form of `G32Native.selected_tower_p3a_classes`).
Source: Schoen, Compositio Mathematica 65 (1988), pp. 15–18;
Fulton, Intersection Theory, second edition, 1.4 and 19.1–19.2. -/
theorem pf_selected_tower_p3a_classes
    {GS : Type} [Group GS] [Finite GS] (S : SupplierChartData GS) (k : ℕ)
    {Q W W₀ N : Over (Spec ↧ℂ)} [IsIntegral Q.left]
    [IsIntegral W.left] [IsIntegral W₀.left]
    [IsProjective W.hom] [IsProjective W₀.hom]
    (eWr : N ≅ W) (d : N ⟶ N) (f : N ⟶ W₀)
    [IsProper (eWr.inv ≫ f).left]
    (horder : End.of d ^ S.m = 1)
    (ι : Q ⟶ W) [IsClosedImmersion ι.left]
    (U : W.left.Opens) (hU : Set.range ι.left ⊆ U)
    (hsm : Smooth (U.ι ≫ W.hom))
    (hcodim : ∀ t : Fin S.m, ∀ x ∈ (s2e_componentCycle
      (ι ≫ (End.of (eWr.inv ≫ d ≫ eWr.hom) ^ t.val).asHom) ℚ).support,
      Order.coheight x = k)
    (hdegree : ∀ t : Fin S.m, 0 < a1p_degree (eWr.inv ≫ f).left
      ((ι ≫ (End.of (eWr.inv ≫ d ≫ eWr.hom) ^ t.val).asHom).left (genericPoint Q.left)))
    (hdim : TopologicalSpace.dim W.left = 2*k)
    (hdim₀ : TopologicalSpace.dim W₀.left = 2*k)
    (o : LocalRationalOrientation (a3b4_an W.hom) (2*(2*k)))
    (cW : Homology ℚ (a3b4_an W.hom) (2*(2*k)))
    (ho : ∀ x, localOrientation (a3b4_an W.hom) (2*(2*k)) cW x = o.generator x)
    (hchart : ∀ (E : OpenPartialHomeomorph (ComplexPoint W) (Fin (2*k) → ℂ)),
      (∀ j, (f4_analytification W).IsHolFun (fun u : E.source => E u j)) →
      ∀ x (hx : x ∈ E.source), localOrientation (a3b4_an W.hom) (2*(2*k)) cW x =
        localClassOfChart (2*k) E x hx)
    (hp : Function.Injective (properCyclePairing (a3b4_an W.hom) k cW))
    (o₀ : LocalRationalOrientation (a3b4_an W₀.hom) (2*(2*k)))
    (c₀ : Homology ℚ (a3b4_an W₀.hom) (2*(2*k)))
    (ho₀ : ∀ x, localOrientation (a3b4_an W₀.hom) (2*(2*k)) c₀ x = o₀.generator x)
    (hchart₀ : ∀ (E : OpenPartialHomeomorph (ComplexPoint W₀) (Fin (2*k) → ℂ)),
      (∀ j, (f4_analytification W₀).IsHolFun (fun u : E.source => E u j)) →
      ∀ x (hx : x ∈ E.source), localOrientation (a3b4_an W₀.hom) (2*(2*k)) c₀ x =
        localClassOfChart (2*k) E x hx)
    (hp₀ : Function.Bijective (properCyclePairing (a3b4_an W₀.hom) k c₀))
    (G : Cohomology ℚ (a3b4_an W.hom) (2*k) →ₗ[ℚ]
      Cohomology ℚ (a3b4_an W₀.hom) (2*k))
    (hadjoint : ∀ x u, properCyclePairing (a3b4_an W₀.hom) k c₀ (G x) u =
      properCyclePairing (a3b4_an W.hom) k cW x
        (s2e_pullback ℚ (eWr.inv ≫ f) (2*k) u))
    (cSeed : s2e_supportedClass W (s2e_componentCycle ι ℚ) k)
    (hcSeed : a3b4_IsCycleClass W.hom (s2e_componentCycle ι ℚ) k cSeed)
    (coeffs : Fin (Nat.totient S.m) → Fin S.m → ℚ)
    (v : Fin (Nat.totient S.m) → Cohomology ℚ (a3b4_an W₀.hom) (2*k))
    (hT13 : ∀ j, v j = G (∑ t : Fin S.m, coeffs j t •
      s2e_pullback ℚ ((End.of (eWr.inv ≫ d ≫ eWr.hom) ^ (S.m - t.val)).asHom)
        (2*k) (s2e_classToAbsolute W (s2e_componentCycle ι ℚ) k cSeed))) :
    ∀ j,
      let γ := s2e_rationalOrbitCycle ι (eWr.inv ≫ d ≫ eWr.hom) S.m (coeffs j)
      (∀ x ∈ γ.support, Order.coheight x = k) ∧
      (∀ x ∈ (a1p_pushforward (eWr.inv ≫ f).left γ).support, Order.coheight x = k) ∧
      ∃ cr, a3b4_IsCycleClass W.hom γ k cr ∧
      ∃ c₀, a3b4_IsCycleClass W₀.hom (a1p_pushforward (eWr.inv ≫ f).left γ) k c₀ ∧
        G (s2e_classToAbsolute W γ k cr) = v j ∧
        s2e_classToAbsolute W₀ (a1p_pushforward (eWr.inv ≫ f).left γ) k c₀ = v j := by
  let δ := eWr.inv ≫ d ≫ eWr.hom
  let φ := eWr.inv ≫ f
  let ξ : Fin S.m → W.left := fun t =>
    (ι ≫ (End.of δ ^ t.val).asHom).left (genericPoint Q.left)
  have hc : ∀ t, Order.coheight (ξ t) = k := by
    intro t
    apply hcodim t
    rw [s2e_componentCycle_support]
    exact Set.mem_singleton _
  obtain ⟨a, ha, hprojection⟩ := collected_prime_projection φ k hdim hdim₀
    o cW ho hchart hp o₀ c₀ ho₀ hchart₀ hp₀.1 ξ hc hdegree
  have hseed : ∀ x ∈ (s2e_componentCycle ι ℚ).support, Order.coheight x = k := by
    simpa only [pow_zero, End.one_asHom, Category.comp_id] using
      hcodim (⟨0, by have := S.three_le; omega⟩ : Fin S.m)
  have hvector := pf_selected_tower_forward_vector S k eWr d horder ι U hU hsm
    hseed cSeed hcSeed a ha G coeffs v hT13
  intro j
  obtain ⟨cr, hcr, habs, c, hclass, hpair⟩ := hprojection (coeffs j)
  change s2e_classToAbsolute W (s2e_rationalOrbitCycle ι δ S.m (coeffs j)) k cr = _ at habs
  have hs : G (s2e_classToAbsolute W
      (s2e_rationalOrbitCycle ι δ S.m (coeffs j)) k cr) = v j := by
    rw [habs]
    exact hvector j
  have ht := tower_normalized_push_eq_adjoint φ k
    (orientationIntegral (a3b4_an W.hom) (2*(2*k)) cW)
    (orientationIntegral (a3b4_an W₀.hom) (2*(2*k)) c₀)
    hp₀ G hadjoint (s2e_rationalOrbitCycle ι δ S.m (coeffs j)) cr c hpair
  exact ⟨s2e_rationalOrbitCycle_coheight ι δ k S.m hcodim (coeffs j),
    tower_orbit_pushed_coheight ι δ φ k S.m
      (fun t => (retained_positive_degree_coheight φ (2*k) hdim hdim₀ (ξ t)
        (hdegree t)).trans (hc t)) (coeffs j),
    cr, hcr, c, hclass, hs, ht.trans hs⟩

end HodgeLean.Foundations.Program.SupplierTower
