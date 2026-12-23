module

public import HodgeLean.Foundations.Program.G34Native.GaloisCurveCover
public import HodgeLean.Foundations.Program.G34Native.SupplierCyclicChartTower
public import HodgeLean.Foundations.Program.RiemannSurfaceQuotient
public import HodgeLean.Adapters.ExpHolomorphic

@[expose] public section

/-! # Genus of an intermediate quotient of a Galois cover of the sphere: proofs

Bodies of the statements in `QuotientCurveGenus.lean`. -/

noncomputable section
open scoped Manifold ContDiff BigOperators
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

namespace QuotientCurveGenusProofs

/-- A subgroup of a faithful group acts faithfully. -/
theorem subgroup_faithful {G : Type} [Group G] {n : ℕ} (D : GaloisCurveCover G n)
    (H : Subgroup G) : FaithfulSMul H D.C :=
  ⟨fun {a b} h ↦ Subtype.ext (eq_of_smul_eq_smul (α := D.C) fun x ↦ h x)⟩

/-- A subgroup acts by holomorphic maps. -/
theorem subgroup_holomorphic {G : Type} [Group G] {n : ℕ} (D : GaloisCurveCover G n)
    (H : Subgroup G) (g : H) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : D.C ↦ g • x) :=
  D.holomorphic_action g

/-- `C/H` carries a structure making the quotient map holomorphic. -/
theorem exists_quotient_structure {G : Type} [Group G] [Finite G] {n : ℕ}
    (D : GaloisCurveCover G n) (H : Subgroup G) :
    ∃ cs : ChartedSpace ℂ (rsq_Quot H D.C), letI := cs
      IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot H D.C) ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj H D.C) := by
  haveI := subgroup_faithful D H
  exact rsq_exists_manifold (E := ℂ) (Module.finrank_self ℂ) (subgroup_holomorphic D H)

/-- Two types with surjections from a common type whose fibre relations agree have the same
cardinality. -/
theorem natCard_eq_of_surj {α β γ : Type*} (f : γ → α) (g : γ → β)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a b, f a = f b ↔ g a = g b) : Nat.card α = Nat.card β := by
  refine Nat.card_eq_of_bijective (fun a ↦ g (Function.surjInv hf a)) ⟨fun a a' e ↦ ?_, fun b ↦ ?_⟩
  · have := (h _ _).2 e
    rwa [Function.surjInv_eq hf, Function.surjInv_eq hf] at this
  · obtain ⟨c, rfl⟩ := hg b
    refine ⟨f c, (h _ _).1 ?_⟩
    rw [Function.surjInv_eq hf]

/-- Double cosets two ways: `#(H-orbits on G/K) = #(K-orbits on G/H)` (`HaK ↦ Ka⁻¹H`). -/
theorem card_orbits_swap {G : Type} [Group G] (H K : Subgroup G) :
    Nat.card (Quotient (MulAction.orbitRel H (G ⧸ K))) =
      Nat.card (Quotient (MulAction.orbitRel K (G ⧸ H))) := by
  refine natCard_eq_of_surj
    (fun a : G ↦ (Quotient.mk _ (a : G ⧸ K) : Quotient (MulAction.orbitRel H (G ⧸ K))))
    (fun a : G ↦ (Quotient.mk _ ((a⁻¹ : G) : G ⧸ H) : Quotient (MulAction.orbitRel K (G ⧸ H))))
    ?_ ?_ ?_
  · intro q
    induction q using Quotient.inductionOn with | h c => ?_
    induction c using QuotientGroup.induction_on with | H x => exact ⟨x, rfl⟩
  · intro q
    induction q using Quotient.inductionOn with | h c => ?_
    induction c using QuotientGroup.induction_on with | H x => exact ⟨x⁻¹, by simp⟩
  · intro a b
    simp only [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨h, hh⟩, hab⟩
      rw [Subgroup.mk_smul, MulAction.Quotient.smul_coe, QuotientGroup.eq] at hab
      refine ⟨⟨a⁻¹ * h * b, ?_⟩, ?_⟩
      · have := K.inv_mem hab
        simpa [mul_assoc] using this
      · rw [Subgroup.mk_smul, MulAction.Quotient.smul_coe, QuotientGroup.eq]
        simp [mul_assoc, hh]
    · rintro ⟨⟨k, hk⟩, hab⟩
      rw [Subgroup.mk_smul, MulAction.Quotient.smul_coe, QuotientGroup.eq] at hab
      refine ⟨⟨a * k * b⁻¹, ?_⟩, ?_⟩
      · have := H.inv_mem hab
        simpa [mul_assoc] using this
      · rw [Subgroup.mk_smul, MulAction.Quotient.smul_coe, QuotientGroup.eq]
        simp [mul_assoc, hk]

/-- Burnside, stabilizer form: `Σ_x |A_x| = #(orbits) · |A|`. -/
theorem sum_card_stabilizer {A X : Type} [Group A] [MulAction A X] [Fintype A] [Fintype X] :
    ∑ x : X, Nat.card (MulAction.stabilizer A x) =
      Nat.card (Quotient (MulAction.orbitRel A X)) * Nat.card A := by
  classical
  let e : (Σ x : X, MulAction.stabilizer A x) ≃ Σ g : A, MulAction.fixedBy X g :=
    (Equiv.subtypeProdEquivSigmaSubtype fun (x : X) (a : A) ↦ a ∈ MulAction.stabilizer A x).symm.trans
      (((Equiv.prodComm X A).subtypeEquiv fun _ ↦ Iff.rfl).trans
        (Equiv.subtypeProdEquivSigmaSubtype fun (g : A) (x : X) ↦ x ∈ MulAction.fixedBy X g))
  calc ∑ x : X, Nat.card (MulAction.stabilizer A x)
      = Nat.card (Σ x : X, MulAction.stabilizer A x) := Nat.card_sigma.symm
    _ = Nat.card (Σ g : A, MulAction.fixedBy X g) := Nat.card_congr e
    _ = ∑ g : A, Fintype.card (MulAction.fixedBy X g) := by
      rw [Nat.card_sigma]
      simp only [Nat.card_eq_fintype_card]
    _ = Fintype.card (Quotient (MulAction.orbitRel A X)) * Fintype.card A := by
      convert MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group A X
    _ = _ := by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- The stabilizer of the rotation point is generated by the local generator. -/
theorem stabilizer_eq_zpowers {G : Type} [Group G] [Finite G] {n : ℕ} (D : GaloisCurveCover G n)
    (j : Fin n) (x : D.C) (hx : b4_IsRotGen ℂ x (D.root j)) :
    MulAction.stabilizer G x = Subgroup.zpowers (D.root j) := by
  refine (Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hx.1) ?_).symm
  rw [Nat.card_zpowers, hx.2.1]

/-- A point off the branch values has trivial stabilizer in `H` as well. -/
theorem card_stabilizer_subgroup_eq_one {G : Type} [Group G] {n : ℕ} (D : GaloisCurveCover G n)
    (H : Subgroup G) (x : D.C) (hx : D.map x ∉ Set.range D.branch) :
    Nat.card (MulAction.stabilizer H x) = 1 := by
  have h := D.unramified_elsewhere x hx
  rw [Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  intro g hg
  have hg' : (g : G) ∈ MulAction.stabilizer G x := hg
  rw [h, Subgroup.mem_bot] at hg'
  exact Subtype.ext hg'

/-- A point off the branch values has trivial stabilizer. -/
theorem card_stabilizer_eq_one {G : Type} [Group G] {n : ℕ} (D : GaloisCurveCover G n)
    (x : D.C) (hx : D.map x ∉ Set.range D.branch) :
    Nat.card (MulAction.stabilizer G x) = 1 := by
  rw [D.unramified_elsewhere x hx, Subgroup.card_bot]

/-- The fibre over a branch value is the orbit of the rotation point. -/
theorem fibre_eq_range {G : Type} [Group G] {n : ℕ} (D : GaloisCurveCover G n) (j : Fin n)
    (x : D.C) (hx : D.map x = D.branch j) :
    D.map ⁻¹' {D.branch j} = Set.range (MulAction.ofQuotientStabilizer G x) := by
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · intro hy
    obtain ⟨g, rfl⟩ := D.galois.2 x y (hx.trans hy.symm)
    exact ⟨(g : G ⧸ MulAction.stabilizer G x), rfl⟩
  · rintro ⟨c, rfl⟩
    induction c using QuotientGroup.induction_on with | H g => ?_
    change D.map (g • x) = D.branch j
    rw [D.galois.1, hx]

/-- Each fibre is finite. -/
theorem fibre_finite {G : Type} [Group G] [Finite G] {n : ℕ} (D : GaloisCurveCover G n)
    (j : Fin n) : (D.map ⁻¹' {D.branch j}).Finite := by
  obtain ⟨x, hx, _⟩ := D.rotation j
  rw [fibre_eq_range D j x hx]
  exact Set.finite_range _

/-- **Fibre contribution.** Over `p_j`: `Σ_x (|G_x| − |H_x|) = |G| − |H| · #(⟨g_j⟩-orbits on G/H)`. -/
theorem fibre_sum {G : Type} [Group G] [Finite G] {n : ℕ} (D : GaloisCurveCover G n)
    (H : Subgroup G) (j : Fin n) :
    ∑ᶠ x ∈ D.map ⁻¹' {D.branch j},
        ((Nat.card (MulAction.stabilizer G x) : ℤ) - Nat.card (MulAction.stabilizer H x)) =
      Nat.card G - Nat.card H *
        Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (D.root j)) (G ⧸ H))) := by
  classical
  obtain ⟨x, hx, hrot⟩ := D.rotation j
  set K := MulAction.stabilizer G x with hKdef
  have hK : K = Subgroup.zpowers (D.root j) := stabilizer_eq_zpowers D j x hrot
  haveI : Fintype (G ⧸ K) := Fintype.ofFinite _
  haveI : Fintype H := Fintype.ofFinite _
  haveI : Fintype G := Fintype.ofFinite _
  rw [fibre_eq_range D j x hx, finsum_mem_range (MulAction.injective_ofQuotientStabilizer G x),
    finsum_eq_sum_of_fintype, Finset.sum_sub_distrib]
  have hA : ∀ c : G ⧸ K,
      Nat.card (MulAction.stabilizer G (MulAction.ofQuotientStabilizer G x c)) = Nat.card K := by
    intro c
    induction c using QuotientGroup.induction_on with | H g => ?_
    exact Nat.card_congr (MulAction.stabilizerEquivStabilizerOfOrbitRel
      (show MulAction.orbitRel G D.C (g • x) x from MulAction.mem_orbit x g)).toEquiv
  have hB : ∀ c : G ⧸ K,
      Nat.card (MulAction.stabilizer H (MulAction.ofQuotientStabilizer G x c)) =
        Nat.card (MulAction.stabilizer H c) := by
    intro c
    have hs : MulAction.stabilizer H (MulAction.ofQuotientStabilizer G x c) =
        MulAction.stabilizer H c := by
      ext h
      simp only [MulAction.mem_stabilizer_iff]
      rw [Subgroup.smul_def, Subgroup.smul_def, ← MulAction.ofQuotientStabilizer_smul]
      exact (MulAction.injective_ofQuotientStabilizer G x).eq_iff
    rw [hs]
  have hswap : Nat.card (Quotient (MulAction.orbitRel H (G ⧸ K))) =
      Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (D.root j)) (G ⧸ H))) :=
    (card_orbits_swap H K).trans (by rw [hK])
  have hG : Nat.card G = Nat.card (G ⧸ K) * Nat.card K :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup K
  simp only [hA, hB]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_sum, sum_card_stabilizer,
    hswap, hG, Fintype.card_eq_nat_card]
  push_cast
  ring

end QuotientCurveGenusProofs

theorem rsq_quotient_genus_eq_aux {G : Type} [Group G] [Finite G] {n : ℕ}
    (D : GaloisCurveCover G n) (H : Subgroup G)
    [ChartedSpace ℂ (rsq_Quot H D.C)] [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot H D.C)]
    (hπ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj H D.C)) :
    2 * (Module.finrank ℂ (b3_HolForm ℂ (rsq_Quot H D.C)) : ℤ) - 2 =
      -2 * (Nat.card (G ⧸ H) : ℤ) + ∑ j : Fin n, ((Nat.card (G ⧸ H) : ℤ) -
        Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (D.root j)) (G ⧸ H)))) := by
  classical
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  haveI := QuotientCurveGenusProofs.subgroup_faithful D H
  haveI := rsq_t2Space (H := H) (X := D.C) hE fun g ↦ (D.holomorphic_action g).continuous
  obtain ⟨x₀⟩ := (inferInstance : Nonempty D.C)
  -- Riemann–Hurwitz for `C → C/H`
  have h1 := b4_riemannHurwitz hE hE (rsq_proj H D.C) hπ (rsq_proj_nonconstant hE)
    (rsq_proj H D.C x₀)
  rw [b4_fiberDegree_galois hE hE (QuotientCurveGenusProofs.subgroup_holomorphic D H) _ hπ
    (rsq_proj_isGaloisCover H D.C)] at h1
  simp_rw [b4_ramIndex_galois hE hE (QuotientCurveGenusProofs.subgroup_holomorphic D H) _ hπ
    (rsq_proj_isGaloisCover H D.C)] at h1
  -- Riemann–Hurwitz for `C → ℙ¹`
  have hY : Module.finrank ℂ (b3_HolForm ℂ (OnePoint ℂ)) = 0 := by
    have hz : b3_HolForm ℂ (OnePoint ℂ) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun θ hθ ↦ b4cov_sphere_form_eq_zero θ hθ
    rw [hz, finrank_bot]
  have hnc : ∃ x x' : D.C, D.map x ≠ D.map x' := by
    obtain ⟨x, hx⟩ := D.surjective OnePoint.infty
    obtain ⟨x', hx'⟩ := D.surjective ((0 : ℂ) : OnePoint ℂ)
    exact ⟨x, x', by rw [hx, hx']; exact OnePoint.infty_ne_coe 0⟩
  have h2 := b4_riemannHurwitz hE hE D.map D.holomorphic_map hnc (D.map x₀)
  rw [b4_fiberDegree_galois hE hE D.holomorphic_action _ D.holomorphic_map D.galois, hY] at h2
  simp_rw [b4_ramIndex_galois hE hE D.holomorphic_action _ D.holomorphic_map D.galois] at h2
  -- the ramified points lie over the branch values
  set T : Set D.C := ⋃ j, D.map ⁻¹' {D.branch j} with hTdef
  have hT : T.Finite := Set.finite_iUnion fun j ↦ QuotientCurveGenusProofs.fibre_finite D j
  have hoff : ∀ x, x ∉ T → D.map x ∉ Set.range D.branch := by
    rintro x hxT ⟨j, hj⟩
    exact hxT (Set.mem_iUnion.2 ⟨j, hj.symm⟩)
  have sG : ∑ᶠ x : D.C, ((Nat.card (MulAction.stabilizer G x) : ℤ) - 1) =
      ∑ᶠ x ∈ T, ((Nat.card (MulAction.stabilizer G x) : ℤ) - 1) := by
    rw [← finsum_mem_univ]
    refine finsum_mem_inter_support_eq' _ _ _ fun x hx ↦ ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    by_contra hxT
    exact hx (by simp only [QuotientCurveGenusProofs.card_stabilizer_eq_one D x (hoff x hxT), Nat.cast_one, sub_self])
  have sH : ∑ᶠ x : D.C, ((Nat.card (MulAction.stabilizer H x) : ℤ) - 1) =
      ∑ᶠ x ∈ T, ((Nat.card (MulAction.stabilizer H x) : ℤ) - 1) := by
    rw [← finsum_mem_univ]
    refine finsum_mem_inter_support_eq' _ _ _ fun x hx ↦ ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    by_contra hxT
    exact hx (by simp only [QuotientCurveGenusProofs.card_stabilizer_subgroup_eq_one D H x (hoff x hxT), Nat.cast_one, sub_self])
  have hdiff : ∑ᶠ x ∈ T, ((Nat.card (MulAction.stabilizer G x) : ℤ) - 1) -
      ∑ᶠ x ∈ T, ((Nat.card (MulAction.stabilizer H x) : ℤ) - 1) =
      ∑ j : Fin n, ((Nat.card G : ℤ) - Nat.card H *
        Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (D.root j)) (G ⧸ H)))) := by
    rw [← finsum_mem_sub_distrib _ _ hT]
    have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin n ↦ D.map ⁻¹' {D.branch j}) := by
      intro i j hij
      refine Set.disjoint_left.2 fun x hi hj ↦ hij (D.branch_injective ?_)
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hi hj
      exact hi.symm.trans hj
    rw [hTdef, finsum_mem_iUnion hdisj fun j ↦ QuotientCurveGenusProofs.fibre_finite D j, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← QuotientCurveGenusProofs.fibre_sum D H j]
    exact finsum_mem_congr rfl fun x _ ↦ by ring
  have hGH : (Nat.card G : ℤ) = Nat.card (G ⧸ H) * Nat.card H := by
    exact_mod_cast Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have hHpos : (Nat.card H : ℤ) ≠ 0 := by
    have : 0 < Nat.card H := Nat.card_pos
    exact_mod_cast this.ne'
  have hsum : ∑ j : Fin n, ((Nat.card G : ℤ) - Nat.card H *
        Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (D.root j)) (G ⧸ H)))) =
      Nat.card H * ∑ j : Fin n, ((Nat.card (G ⧸ H) : ℤ) -
        Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (D.root j)) (G ⧸ H)))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hGH]; ring
  apply mul_left_cancel₀ hHpos
  have key : (Nat.card H : ℤ) * (2 * (Module.finrank ℂ (b3_HolForm ℂ (rsq_Quot H D.C)) : ℤ) - 2) =
      -2 * Nat.card G + (∑ᶠ x ∈ T, ((Nat.card (MulAction.stabilizer G x) : ℤ) - 1) -
        ∑ᶠ x ∈ T, ((Nat.card (MulAction.stabilizer H x) : ℤ) - 1)) := by
    rw [sG] at h2
    rw [sH] at h1
    push_cast at h1 h2
    linarith
  rw [key, hdiff, hsum, hGH]
  ring

theorem supplierCyclicChartTower_proj_holomorphic_aux {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : GaloisCurveCover G n} {S : SupplierChartData G} (R : SupplierCyclicChartTower D S h) :
    letI := R.chartZ
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj S.H D.C) := by
  letI := R.chartZ
  haveI := R.integralC
  haveI := R.smoothC
  haveI := R.projectiveC
  haveI := R.integralY
  haveI := R.smoothY
  haveI := R.projectiveY
  haveI := R.integralZ
  haveI := R.smoothZ
  haveI := R.projectiveZ
  have hcomp : rsq_proj S.H D.C =
      R.eZ.symm ∘ (Point.map R.p₀ ∘ Point.map R.qC) ∘ R.eC := by
    funext x
    simp only [Function.comp_apply, R.q_square, R.p_square, Homeomorph.symm_apply_apply]
    rfl
  rw [hcomp]
  exact R.eZ_inv_holomorphic.comp
    ((HodgeLean.Adapters.spec_contMDiff_pointMap R.Y R.Z
      (TopologicalSpace.dim R.Y.left) (TopologicalSpace.dim R.Z.left) R.p₀).comp
      ((HodgeLean.Adapters.spec_contMDiff_pointMap R.C₀ R.Y
        (TopologicalSpace.dim R.C₀.left) (TopologicalSpace.dim R.Y.left) R.qC).comp R.eC_holomorphic))

end HodgeLean.Foundations.Program.G34Native
