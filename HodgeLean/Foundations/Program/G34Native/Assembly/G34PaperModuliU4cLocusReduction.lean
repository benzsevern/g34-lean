module

public import HodgeLean.Foundations.AnalyticSubset
public import HodgeLean.Foundations.AnalyticAlbanese.Realization.Basic

/-! # Analytic and integral reductions for the U4c-2 coincidence locus
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Set TopologicalSpace Topology
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.AnalyticAlbanese.Realization
open scoped TensorProduct ContDiff

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cLocusReduction

/-- A plane family described by the range of a holomorphic retraction in each base chart.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II* (1968), §1(a), Thm. 1.1
(checked against source), in local subbundle coordinates. -/
def HasLocalProjections {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    (P : M → Submodule ℂ (Fin n → ℂ)) : Prop :=
  ∀ x : M, ∃ U : Set E, IsOpen U ∧ chartAt E x x ∈ U ∧ U ⊆ (chartAt E x).target ∧
    ∃ π : E → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ), AnalyticOnNhd ℂ π U ∧
      ∀ z ∈ U, let W := P ((chartAt E x).symm z)
        (π z).toLinearMap.range = W ∧ ∀ v ∈ W, π z v = v

private theorem range_eq_iff_cross_eq {n : ℕ} {P Q : Submodule ℂ (Fin n → ℂ)}
    (p q : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    (hp : p.toLinearMap.range = P) (hq : q.toLinearMap.range = Q)
    (hp' : ∀ v ∈ P, p v = v) (hq' : ∀ v ∈ Q, q v = v) :
    P = Q ↔ p.comp q = q ∧ q.comp p = p := by
  have hp_mem v : p v ∈ P := hp ▸ LinearMap.mem_range_self _ v
  have hq_mem v : q v ∈ Q := hq ▸ LinearMap.mem_range_self _ v
  constructor
  · intro h
    exact ⟨ContinuousLinearMap.ext fun v ↦ hp' _ (h.symm ▸ hq_mem v),
      ContinuousLinearMap.ext fun v ↦ hq' _ (h ▸ hp_mem v)⟩
  · rintro ⟨hpq, hqp⟩
    apply le_antisymm
    · intro v hv
      have he := congrArg (fun L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) ↦ L v) hqp
      change q (p v) = p v at he
      rw [hp' v hv] at he
      exact he ▸ hq_mem v
    · intro v hv
      have he := congrArg (fun L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) ↦ L v) hpq
      change p (q v) = q v at he
      rw [hq' v hv] at he
      exact he ▸ hp_mem v

private theorem closedAnalytic_of_equations_at_every_point {E M ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [Finite ι]
    {Z : Set M}
    (h : ∀ x : M, ∃ U : Set E, IsOpen U ∧ chartAt E x x ∈ U ∧ U ⊆ (chartAt E x).target ∧
      ∃ f : ι → E → ℂ, (∀ i, AnalyticOnNhd ℂ (f i) U) ∧
        ∀ z ∈ U, (chartAt E x).symm z ∈ Z ↔ ∀ i, f i z = 0) :
    IsClosedAnalytic E Z := by
  refine isClosedAnalytic_iff_finite.mpr ⟨?_, fun x _ ↦ ?_⟩
  · apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, hxU, _, f, hf, hz⟩ := h x
    let e := chartAt E x
    have hs : x ∈ e.source := mem_chart_source E x
    have hn : ¬ ∀ i, f i (e x) = 0 := by
      intro hall
      exact hx ((e.left_inv hs) ▸ (hz _ hxU).mpr hall)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    let W := U ∩ f i ⁻¹' ({0} : Set ℂ)ᶜ
    have hw : IsOpen W :=
      (hf i).continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
    have ho : IsOpen (e.source ∩ e ⁻¹' W) :=
      e.continuousOn.isOpen_inter_preimage e.open_source hw
    refine Filter.mem_of_superset (ho.mem_nhds ⟨hs, hxU, hi⟩) ?_
    intro y hy hyZ
    have hy' : e.symm (e y) ∈ Z := (e.left_inv hy.1).symm ▸ hyZ
    exact hy.2.2 ((hz _ hy.2.1).mp hy' i)
  · obtain ⟨U, hU, hxU, ht, f, hf, hz⟩ := h x
    exact ⟨U, hU, hxU, ht, ι, inferInstance, f, hf, hz⟩

/-- The equality locus of two locally holomorphically projected plane families is closed analytic.
Source: Schnell, *Complex Manifolds* (2024 lecture notes), Def. 3.2 and §3
(checked against source), using the two cross-compositions of the local projections. -/
theorem closedAnalytic_eq_of_localProjections {E M : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    {n : ℕ} {P Q : M → Submodule ℂ (Fin n → ℂ)}
    (hP : HasLocalProjections (E := E) P) (hQ : HasLocalProjections (E := E) Q) :
    IsClosedAnalytic E {x | P x = Q x} := by
  let V := Fin n → ℂ
  let coordinates : (V →L[ℂ] V) → Fin n × Fin n → ℂ :=
    fun L ij ↦ L (Pi.basisFun ℂ (Fin n) ij.1) ij.2
  have hext (L : V →L[ℂ] V) : (∀ ij, coordinates L ij = 0) ↔ L = 0 := by
    constructor
    · intro h
      have hL : L.toLinearMap = 0 :=
        (Pi.basisFun ℂ (Fin n)).ext fun i ↦ funext fun j ↦ h (i, j)
      exact ContinuousLinearMap.ext (LinearMap.congr_fun hL)
    · rintro rfl ij
      rfl
  apply closedAnalytic_of_equations_at_every_point (ι := Bool × (Fin n × Fin n))
  intro x
  obtain ⟨U, hu, hxU, htU, p, hp, hp'⟩ := hP x
  obtain ⟨W, hw, hxW, _, q, hq, hq'⟩ := hQ x
  let difference : Bool → E → (V →L[ℂ] V) := fun side z ↦
    if side then (p z).comp (q z) - q z else (q z).comp (p z) - p z
  refine ⟨U ∩ W, hu.inter hw, ⟨hxU, hxW⟩, inter_subset_left.trans htU,
    fun k z ↦ coordinates (difference k.1 z) k.2, ?_, ?_⟩
  · rintro ⟨side, i, j⟩ z hz
    have hpz : ContDiffAt ℂ ω p z := (hp z hz.1).contDiffAt
    have hqz : ContDiffAt ℂ ω q z := (hq z hz.2).contDiffAt
    have hd : ContDiffAt ℂ ω (difference side) z := by
      cases side
      · exact (hqz.clm_comp hpz).sub hpz
      · exact (hpz.clm_comp hqz).sub hqz
    exact ((ContinuousLinearMap.proj j).contDiff.contDiffAt.comp z
      (hd.clm_apply contDiffAt_const)).analyticAt
  · intro z hz
    have ⟨hpr, hpf⟩ := hp' z hz.1
    have ⟨hqr, hqf⟩ := hq' z hz.2
    change P ((chartAt E x).symm z) = Q ((chartAt E x).symm z) ↔ _
    rw [range_eq_iff_cross_eq (p z) (q z) hpr hqr hpf hqf]
    constructor
    · rintro ⟨h₁, h₂⟩ ⟨side, ij⟩
      cases side
      · exact (hext _).mpr (sub_eq_zero.mpr h₂) ij
      · exact (hext _).mpr (sub_eq_zero.mpr h₁) ij
    · intro h
      exact ⟨sub_eq_zero.mp ((hext _).mp fun ij ↦ h (true, ij)),
        sub_eq_zero.mp ((hext _).mp fun ij ↦ h (false, ij))⟩

section Integral

variable {X Y : Over (Spec ↧ℂ)} [GrpObj X] [GrpObj Y]
  [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

/-- A rational degree-one cohomology class whose lattice periods are all integers.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1
(checked against source), the integer dual of the period lattice. -/
def HasIntegralPeriods (x : HQ X 1) : Prop :=
  ∀ l : abelianPeriodLattice X, ∃ z : ℤ, abelianPeriodEquiv X x l = (z : ℚ)

private def unscaled_pullback (E : HQ Y 1 →ₗ[ℚ] HQ X 1)
    (hInt : ∀ x, HasIntegralPeriods x → HasIntegralPeriods (E x))
    (hH : (complexHolomorphicH1 Y).map (E.baseChange ℂ) ≤ complexHolomorphicH1 X) :
    {f : X ⟶ Y // IsMonHom f ∧ homPullback f 1 = E} := by
  classical
  let T := (exists_period_matrix X Y E).choose
  have hT : periodAction X Y T = E := (exists_period_matrix X Y E).choose_spec
  have hentry (i : Fin (2 * dim Y.left)) (j : Fin (2 * dim X.left)) :
      ∃ z : ℤ, (z : ℚ) = T i j := by
    let b := abelianLatticeBasis Y
    let χ : abelianPeriodLattice Y →+ ℚ := (Int.castAddHom ℚ).comp
      { toFun := fun l ↦ b.repr l i
        map_zero' := by simp
        map_add' := by simp }
    let x := (abelianPeriodEquiv Y).symm χ
    have hx (l : abelianPeriodLattice Y) :
        abelianPeriodEquiv Y x l = (b.repr l i : ℚ) := by
      rw [LinearEquiv.apply_symm_apply]
      rfl
    have hb (k : Fin (2 * dim Y.left)) :
        abelianPeriod Y x (b k) = if k = i then 1 else 0 := by
      rw [← periodEquiv_apply, hx, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    obtain ⟨z, hz⟩ := hInt x (fun l ↦ ⟨b.repr l i, hx l⟩) (abelianLatticeBasis X j)
    refine ⟨z, hz.symm.trans ?_⟩
    rw [periodEquiv_apply, ← hT, periodAction_basis]
    simp [hb, b, mul_ite]
  let B := fun i j ↦ (hentry i j).choose
  have hB (i j) : (B i j : ℚ) = T i j := (hentry i j).choose_spec
  have hB' (i j) : (B i j : ℚ) = (↑(1 : ℕ) : ℚ) * T i j := by
    simpa only [Nat.cast_one, one_mul] using hB i j
  have hdual (x : HQ Y 1) (l : abelianPeriodLattice X) :
      abelianPeriod X (E x) l = abelianPeriod Y x (periodLatticeMap X Y B l) := by
    simpa only [Nat.cast_one, one_smul, hT] using
      (integral_period_action X Y T 1 B hB' x l).symm
  let lift := cross_hodge_lift X Y E (periodLatticeMap X Y B) hdual hH
  let A := lift.choose
  have hA := lift.choose_spec
  let algebraized := (algebraize_integral X Y A (fun l ↦ by
    rw [hA]; exact (periodLatticeMap X Y B l).property)).exists
  let f := algebraized.choose
  have hf := algebraized.choose_spec.1
  have hExp := algebraized.choose_spec.2
  exact ⟨f, hf, by
    simpa only [Nat.cast_one, one_smul, hT] using
      (singular_HQ_square X Y T 1 Nat.one_pos B hB' A hA f hExp).2.1⟩

private theorem unscaled_pullback_spec (E : HQ Y 1 →ₗ[ℚ] HQ X 1)
    (hInt : ∀ x, HasIntegralPeriods x → HasIntegralPeriods (E x))
    (hH : (complexHolomorphicH1 Y).map (E.baseChange ℂ) ≤ complexHolomorphicH1 X) :
    homPullback (unscaled_pullback E hInt hH).val 1 = E :=
  (unscaled_pullback E hInt hH).property.2

/-- A degree-one Hodge equivalence preserving the integral periods in both directions
is the exact pullback of a pointed scheme isomorphism, algebraized from its linear lift.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Prop. 1.2.1 and
App. A, Cor. A.4 (checked against source), `cross_hodge_lift`, `algebraize_integral`. -/
@[no_expose] def pointedIso_of_integral_hodge_equiv (e : HQ Y 1 ≃ₗ[ℚ] HQ X 1)
    (hInt : ∀ x, HasIntegralPeriods x ↔ HasIntegralPeriods (e x))
    (hH : (complexHolomorphicH1 Y).map (e.toLinearMap.baseChange ℂ) = complexHolomorphicH1 X) :
    {f : X ≅ Y // IsMonHom f.hom ∧ homPullback f.hom 1 = e.toLinearMap} := by
  have hleft : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
    LinearMap.ext e.symm_apply_apply
  have hright : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext e.apply_symm_apply
  have hH' : (complexHolomorphicH1 X).map (e.symm.toLinearMap.baseChange ℂ) =
      complexHolomorphicH1 Y := by
    rw [← hH, ← Submodule.map_comp, ← LinearMap.baseChange_comp, hleft,
      LinearMap.baseChange_id, Submodule.map_id]
  let fh := unscaled_pullback e.toLinearMap (fun x ↦ (hInt x).mp) hH.le
  let f := fh.val
  have hp : homPullback f 1 = e.toLinearMap :=
    unscaled_pullback_spec e.toLinearMap (fun x ↦ (hInt x).mp) hH.le
  have hInt' (x : HQ X 1) (hx : HasIntegralPeriods x) : HasIntegralPeriods (e.symm x) :=
    (hInt (e.symm x)).mpr ((e.apply_symm_apply x).symm ▸ hx)
  let gh := unscaled_pullback e.symm.toLinearMap hInt' hH'.le
  let g := gh.val
  have hq : homPullback g 1 = e.symm.toLinearMap :=
    unscaled_pullback_spec e.symm.toLinearMap hInt' hH'.le
  letI : IsMonHom f := fh.property.1
  letI : IsMonHom g := gh.property.1
  have hhom {Z : Over (Spec ↧ℂ)} [GrpObj Z] [IsIntegral Z.left] [Smooth Z.hom]
      [IsProjective Z.hom] (k : Z ⟶ Z) [IsMonHom k] (hk : homPullback k 1 = LinearMap.id) :
      k = 𝟙 Z := by
    let a : AbelianEnd Z := ⟨k, inferInstance⟩
    let b : AbelianEnd Z := ⟨𝟙 Z, inferInstance⟩
    have he : abelianEndAction Z a = abelianEndAction Z b := by
      change homPullback k 1 = homPullback (𝟙 Z) 1
      rw [hk, spec_homPullback_id]
    exact congrArg AbelianEnd.hom (spec_abelianEndAction_injective Z he)
  have hfg : f ≫ g = 𝟙 X := hhom _ (by rw [spec_homPullback_comp, hp, hq, hright])
  have hgf : g ≫ f = 𝟙 Y := hhom _ (by rw [spec_homPullback_comp, hq, hp, hleft])
  exact ⟨⟨f, g, hfg, hgf⟩, fh.property.1, hp⟩

/-- A degree-one Hodge equivalence preserving the integral periods in both directions
is the exact pullback of a scheme isomorphism.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Prop. 1.2.1 and
App. A, Cor. A.4 (checked against source), `cross_hodge_lift`, `algebraize_integral`. -/
theorem iso_of_integral_hodge_equiv (e : HQ Y 1 ≃ₗ[ℚ] HQ X 1)
    (hInt : ∀ x, HasIntegralPeriods x ↔ HasIntegralPeriods (e x))
    (hH : (complexHolomorphicH1 Y).map (e.toLinearMap.baseChange ℂ) = complexHolomorphicH1 X) :
    ∃ f : X ≅ Y, homPullback f.hom 1 = e.toLinearMap := by
  obtain ⟨f, _, hp⟩ := pointedIso_of_integral_hodge_equiv e hInt hH
  exact ⟨f, hp⟩

end Integral

#print axioms HasLocalProjections
#print axioms HasIntegralPeriods
#print axioms closedAnalytic_eq_of_localProjections
#print axioms pointedIso_of_integral_hodge_equiv
#print axioms iso_of_integral_hodge_equiv

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cLocusReduction
