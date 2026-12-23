module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part02Part1

@[expose] public section
set_option maxHeartbeats 400000
noncomputable section
open Manifold Set Filter Topology
open TauCeti.Contour
open MeasureTheory
open scoped ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]

/-- RiemannRochTop: the once-punctured sphere is contractible. -/
lemma RiemannRochTop_single_puncture_contractible (p : OnePoint ℂ) :
    ContractibleSpace {y : OnePoint ℂ // y ≠ p} := by
  have : ContractibleSpace {y : OnePoint ℂ // y ≠ OnePoint.infty} := by
    change ContractibleSpace ↥({OnePoint.infty}ᶜ : Set (OnePoint ℂ))
    rw [OnePoint.compl_infty]
    exact OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm.contractibleSpace
  obtain ⟨e, he⟩ := RiemannRochTop_move_puncture p
  exact (e.subtype (p := fun y ↦ y ≠ p) (q := fun y ↦ y ≠ OnePoint.infty)
    (fun y ↦ by rw [← he, e.injective.ne_iff])).contractibleSpace

/-- RiemannRochTop: every continuous circle map into the sphere is nullhomotopic. -/
lemma RiemannRochTop_sphere_circle_nullhomotopic (f : C(UnitAddCircle, OnePoint ℂ)) :
    f.Nullhomotopic := by
  obtain ⟨γ, q, hγq, h⟩ := b3Rest_exists_homotopic_smoothLoop (E := ℂ) f
  obtain ⟨p, hp⟩ := RiemannRochTop_smooth_curve_omits (by simp) γ.1 γ.2.2
  have hq : ∀ t, q t ≠ p := by
    intro t
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [← hγq t]
    exact hp t
  let q' : C(UnitAddCircle, {y : OnePoint ℂ // y ≠ p}) :=
    ⟨fun t ↦ ⟨q t, hq t⟩, by fun_prop⟩
  have : ContractibleSpace {y : OnePoint ℂ // y ≠ p} :=
    RiemannRochTop_single_puncture_contractible p
  have hn : q'.Nullhomotopic := (id_nullhomotopic _).comp_left q'
  obtain ⟨z, hz⟩ := hn.comp_right ⟨Subtype.val, continuous_subtype_val⟩
  exact ⟨z, ContinuousMap.Homotopic.trans h hz⟩

/-- RiemannRochTop: a nullhomotopic map sends every loop to a nullhomotopic loop. -/
lemma RiemannRochTop_nullhomotopic_map_loop {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (hf : f.Nullhomotopic)
    {x : X} (δ : Path x x) : (δ.map f.continuous).Homotopic (Path.refl (f x)) := by
  obtain ⟨z, ⟨H⟩⟩ := hf
  have hconst : δ.map (ContinuousMap.const X z).continuous = Path.refl z := by
    ext t
    rfl
  have hh := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H δ)
  rw [hconst] at hh
  change (Path.Homotopic.Quotient.mk (δ.map f.continuous)).trans
      (Path.Homotopic.Quotient.mk (H.evalAt x)) =
    (Path.Homotopic.Quotient.mk (H.evalAt x)).trans (Path.Homotopic.Quotient.refl z) at hh
  have hh := hh.trans (Path.Homotopic.Quotient.trans_refl _)
  have hh' := congrArg (fun q ↦ q.trans (Path.Homotopic.Quotient.mk (H.evalAt x)).symm) hh
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using hh'

/-- RiemannRochTop: every based loop factors through the standard circle parameter. -/
lemma RiemannRochTop_path_circle_factor {X : Type} [TopologicalSpace X] {x : X}
    (γ : Path x x) : ∃ f : C(UnitAddCircle, X),
      ∀ t : unitInterval, f ((t : ℝ) : UnitAddCircle) = γ t := by
  let f : C(UnitAddCircle, X) := ⟨AddCircle.liftIco 1 0 γ.extend,
    AddCircle.liftIco_zero_continuous (by simp) γ.extend.continuous.continuousOn⟩
  refine ⟨f, fun t ↦ ?_⟩
  by_cases ht : t = 1
  · subst t
    change AddCircle.liftIco 1 0 γ.extend ((1 : ℝ) : UnitAddCircle) = γ 1
    rw [AddCircle.coe_period]
    change AddCircle.liftIco 1 0 γ.extend ((0 : ℝ) : UnitAddCircle) = γ 1
    rw [AddCircle.liftIco_zero_coe_apply (by norm_num), γ.extend_zero, γ.target]
  · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun he ↦ ht (Subtype.ext he))
    exact (AddCircle.liftIco_zero_coe_apply ⟨t.property.1, hlt⟩).trans (γ.extend_extends' t)

/-- RiemannRochTop: the sphere is simply connected. -/
lemma RiemannRochTop_sphere_simplyConnected : SimplyConnectedSpace (OnePoint ℂ) := by
  have : LocallyPathConnectedSpace (OnePoint ℂ) := ChartedSpace.locallyPathConnectedSpace ℂ _
  have : PathConnectedSpace (OnePoint ℂ) := PathConnectedSpace.of_locallyPathConnectedSpace
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x γ ↦ ?_⟩
  obtain ⟨f, hf⟩ := RiemannRochTop_path_circle_factor γ
  let δ : Path (0 : UnitAddCircle) 0 :=
    ⟨⟨fun t ↦ ((t : ℝ) : UnitAddCircle), by fun_prop⟩, by simp, by simp⟩
  have h := RiemannRochTop_nullhomotopic_map_loop f
    (RiemannRochTop_sphere_circle_nullhomotopic f) δ
  have hx : x = f 0 := γ.source.symm.trans (hf 0).symm
  have hm : (δ.map f.continuous).cast hx hx = γ := by
    ext t
    exact hf t
  have hc : (Path.refl (f 0)).cast hx hx = Path.refl x := by
    ext t
    exact hx.symm
  simpa only [hm, hc] using h.pathCast hx hx

/-- RiemannRochTop: the sphere with one point removed is simply connected. -/
lemma RiemannRochTop_single_puncture (p : OnePoint ℂ) :
    IsSimplyConnected ({p}ᶜ : Set (OnePoint ℂ)) := by
  have hplane : IsSimplyConnected (Set.univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
  have hinfty : IsSimplyConnected ({OnePoint.infty}ᶜ : Set (OnePoint ℂ)) := by
    rw [OnePoint.compl_infty, ← Set.image_univ]
    exact OnePoint.isOpenEmbedding_coe.isEmbedding.isSimplyConnected_image.mpr hplane
  obtain ⟨e, he⟩ := RiemannRochTop_move_puncture p
  have hpre : e ⁻¹' ({OnePoint.infty}ᶜ : Set (OnePoint ℂ)) = {p}ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
      ← he, e.injective.eq_iff]
  rw [← hpre]
  exact e.isSimplyConnected_preimage.mpr hinfty

/-- RiemannRochTop: every loop class on a once-punctured sphere is the identity. -/
lemma RiemannRochTop_single_puncture_loop (p : OnePoint ℂ)
    (y₀ : {y : OnePoint ℂ // y ≠ p})
    (γ : FundamentalGroup {y : OnePoint ℂ // y ≠ p} y₀) : γ = 1 := by
  have : SimplyConnectedSpace {y : OnePoint ℂ // y ≠ p} :=
    RiemannRochTop_single_puncture p
  exact Subsingleton.elim _ _

/-- RiemannRochTop: the puncture presentation for a sphere with one point removed. -/
lemma RiemannRochTop_single_puncture_presentation (b : Fin 1 → OnePoint ℂ)
    (y₀ : {y : OnePoint ℂ // y ∉ Set.range b}) :
    ∃ γ : Fin 1 → FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} y₀,
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (k : Fin 1 → H), (List.ofFn k).prod = 1 →
        ∃! φ : FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} y₀ →* H,
          ∀ j, φ (γ j) = k j) := by
  have hrange : Set.range b = {b 0} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      exact congrArg b (Subsingleton.elim j 0)
    · intro hx
      exact ⟨0, hx.symm⟩
  have hsimply : SimplyConnectedSpace {y : OnePoint ℂ // y ∉ Set.range b} := by
    change IsSimplyConnected (Set.range b)ᶜ
    rw [hrange]
    exact RiemannRochTop_single_puncture (b 0)
  refine ⟨fun _ ↦ 1, by simp, ?_⟩
  intro H _ k hk
  have hk0 : k 0 = 1 := by simpa using hk
  have hkall : ∀ j, k j = 1 := fun j ↦ (congrArg k (Subsingleton.elim j 0)).trans hk0
  refine ⟨1, fun j ↦ (hkall j).symm, ?_⟩
  intro φ _
  ext x
  have hx : x = 1 := Subsingleton.elim _ _
  simp only [hx, map_one]

/-- RiemannRochTop: a connected quotient covering of the once-punctured sphere has trivial group. -/
lemma RiemannRochTop_single_puncture_cover (p : OnePoint ℂ)
    {U G : Type} [TopologicalSpace U] [PathConnectedSpace U] [Group G] [MulAction G U]
    (f : U → {y : OnePoint ℂ // y ≠ p}) (hf : IsQuotientCoveringMap f G) :
    ∀ g : G, g = 1 := by
  let u : U := Classical.choice inferInstance
  let e : f ⁻¹' {f u} := ⟨u, rfl⟩
  intro g
  obtain ⟨γ, hγ⟩ := hf.fundamentalGroupToMulOpposite_surjective e (MulOpposite.op g)
  rw [RiemannRochTop_single_puncture_loop p (f u) γ, map_one] at hγ
  exact MulOpposite.op_injective hγ.symm

/-- RiemannRochTop: lifted loops with the same class and initial point have the same deck element. -/
lemma RiemannRochTop_lift_deck_eq {X U G : Type}
    [TopologicalSpace X] [TopologicalSpace U] [Group G] [MulAction G U]
    (f : U → X) (hf : IsQuotientCoveringMap f G) {x : X}
    (c d : Path x x) (hcd : FundamentalGroup.fromPath ⟦c⟧ = FundamentalGroup.fromPath ⟦d⟧)
    (Γ Δ : C(unitInterval, U)) (k l : G)
    (hΓ : ∀ t, f (Γ t) = c t) (hΔ : ∀ t, f (Δ t) = d t)
    (hstart : Γ 0 = Δ 0) (hΓend : Γ 1 = k • Γ 0) (hΔend : Δ 1 = l • Δ 0) :
    k = l := by
  let e : f ⁻¹' {x} := ⟨Γ 0, (hΓ 0).trans c.source⟩
  have hk := hf.fundamentalGroupToMulOpposite_apply_mk_eq (e := e)
    (funext hΓ) rfl hΓend
  have hl := hf.fundamentalGroupToMulOpposite_apply_mk_eq (e := e)
    (funext hΔ) hstart.symm (hΔend.trans (congrArg (fun u ↦ l • u) hstart.symm))
  exact MulOpposite.op_injective (hk.symm.trans ((congrArg
    (hf.fundamentalGroupToMulOpposite e) hcd).trans hl))

/-- RiemannRochTop: a finite Galois map is a covering away from nontrivial stabilizers. -/
lemma RiemannRochTop_galois_coveringOn [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {G : Type} [Group G] [Finite G] [MulAction G C]
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (B : Set (OnePoint ℂ))
    (hfree : ∀ x, f x ∉ B → MulAction.stabilizer G x = ⊥) :
    IsCoveringMapOn f Bᶜ := by
  letI : ContinuousConstSMul G C := ⟨fun g ↦ (hG g).continuous⟩
  have hsurj : Function.Surjective f := b4cov_surjective (by simp) f hf
    (b4cov_nonconst_of_galois hE f hgal (Classical.choice inferInstance))
  have hquot : IsQuotientMap f := hf.continuous.isClosedMap.isQuotientMap hf.continuous hsurj
  have horbit : ∀ {x y : C}, f x = f y ↔ x ∈ MulAction.orbit G y := by
    intro x y
    constructor
    · intro hxy
      obtain ⟨g, hg⟩ := hgal.2 y x hxy.symm
      exact ⟨g, hg⟩
    · rintro ⟨g, rfl⟩
      exact hgal.1 g y
  apply (hquot.isCoveringMapOn_of_properlyDiscontinuousSMul horbit).mono
  intro y hy
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨x, hfree x hy, rfl⟩

/-- RiemannRochTop: homotopic paths lifted over a covering locus have equal endpoints. -/
lemma RiemannRochTop_coveringOn_lift_endpoint {X U : Type}
    [TopologicalSpace X] [TopologicalSpace U] (f : U → X) (B : Set X)
    (hf : IsCoveringMapOn f Bᶜ) {x : ↥(Bᶜ)}
    (c d : Path x x) (hcd : FundamentalGroup.fromPath ⟦c⟧ = FundamentalGroup.fromPath ⟦d⟧)
    (Γ Δ : C(unitInterval, U)) (hΓ : ∀ t, f (Γ t) = (c t : X))
    (hΔ : ∀ t, f (Δ t) = (d t : X)) (hstart : Γ 0 = Δ 0) : Γ 1 = Δ 1 := by
  let p := Bᶜ.restrictPreimage f
  have hp : IsCoveringMap p := hf.isCoveringMap_restrictPreimage
  let Γ' : C(unitInterval, f ⁻¹' Bᶜ) :=
    ⟨fun t ↦ ⟨Γ t, by change f (Γ t) ∈ Bᶜ; rw [hΓ t]; exact (c t).property⟩,
      by fun_prop⟩
  let Δ' : C(unitInterval, f ⁻¹' Bᶜ) :=
    ⟨fun t ↦ ⟨Δ t, by change f (Δ t) ∈ Bᶜ; rw [hΔ t]; exact (d t).property⟩,
      by fun_prop⟩
  have hΓ' : p ∘ Γ' = c := funext fun t ↦ Subtype.ext (hΓ t)
  have hΔ' : p ∘ Δ' = d := funext fun t ↦ Subtype.ext (hΔ t)
  let e : p ⁻¹' {x} := ⟨Γ' 0, (congrFun hΓ' 0).trans c.source⟩
  have h₁ := hp.monodromy_eq_apply_one (e := e) hΓ' rfl
  have h₂ := hp.monodromy_eq_apply_one (e := e) hΔ' (Subtype.ext hstart.symm)
  have heq : (⟦c⟧ : Path.Homotopic.Quotient x x) = ⟦d⟧ :=
    congrArg (fun γ : FundamentalGroup ↥(Bᶜ) x ↦ γ.asHom) hcd
  exact congrArg Subtype.val (h₁.symm.trans ((congrArg
    (fun γ ↦ (hp.monodromy γ e : f ⁻¹' Bᶜ)) heq).trans h₂))

/-- RiemannRochTop: changing a loop representative preserves both endpoints of a lift. -/
lemma RiemannRochTop_coveringOn_replace_loop {X U : Type}
    [TopologicalSpace X] [TopologicalSpace U] (f : U → X) (B : Set X)
    (hf : IsCoveringMapOn f Bᶜ) {x : ↥(Bᶜ)}
    (c d : Path x x) (hcd : FundamentalGroup.fromPath ⟦c⟧ = FundamentalGroup.fromPath ⟦d⟧)
    (Γ : C(unitInterval, U)) (hΓ : ∀ t, f (Γ t) = (c t : X)) :
    ∃ Δ : C(unitInterval, U), (∀ t, f (Δ t) = (d t : X)) ∧
      Δ 0 = Γ 0 ∧ Δ 1 = Γ 1 := by
  let p := Bᶜ.restrictPreimage f
  have hp : IsCoveringMap p := hf.isCoveringMap_restrictPreimage
  let u : f ⁻¹' Bᶜ := ⟨Γ 0, by rw [Set.mem_preimage, hΓ 0]; exact (c 0).property⟩
  have hu : d 0 = p u := by
    apply Subtype.ext
    change (d 0 : X) = f (Γ 0)
    rw [hΓ 0, c.source, d.source]
  let Δ' := hp.liftPath d u hu
  let Δ : C(unitInterval, U) := ⟨fun t ↦ (Δ' t).val, by fun_prop⟩
  have hΔ : ∀ t, f (Δ t) = (d t : X) := fun t ↦
    congrArg Subtype.val (congrFun (hp.liftPath_lifts d u hu) t)
  have hstart : Δ 0 = Γ 0 := congrArg Subtype.val (hp.liftPath_zero d u hu)
  refine ⟨Δ, hΔ, hstart, ?_⟩
  exact (RiemannRochTop_coveringOn_lift_endpoint f B hf c d hcd Γ Δ hΓ hΔ
    hstart.symm).symm

/-- RiemannRochTop: conjugating an action transports its rotation generator. -/
lemma RiemannRochTop_rotGen_conjugate {G : Type} [Group G] [MulAction G C]
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (x : C) (g k : G) (hk : b4_IsRotGen E x k) :
    b4_IsRotGen E (g • x) (g * k * g⁻¹) := by
  have hord : orderOf (g * k * g⁻¹) = orderOf k := by
    simpa only [MulAut.conj_apply] using (MulAut.conj g).orderOf_eq k
  have hcard : Nat.card (MulAction.stabilizer G x) =
      Nat.card (MulAction.stabilizer G (g • x)) :=
    Nat.card_congr (MulAction.stabilizerEquivStabilizer (g := g) (a := x) rfl).toEquiv
  refine ⟨by simp only [mul_smul, inv_smul_smul, hk.1], hord.trans (hk.2.1.trans hcard), ?_⟩
  intro v
  let a : C → C := fun z ↦ g • z
  let b : C → C := fun z ↦ g⁻¹ • z
  let c : C → C := fun z ↦ k • z
  have ha : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω a := hG g
  have hb : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω b := hG g⁻¹
  have hc : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω c := hG k
  have hcomp : (fun z : C ↦ (g * k * g⁻¹) • z) = a ∘ c ∘ b := by
    funext z
    simp only [a, b, c, Function.comp_apply, mul_smul]
  have hbx : b (g • x) = x := inv_smul_smul g x
  have hcx : c x = x := hk.1
  have hab : a ∘ b = id := funext (smul_inv_smul g)
  have hchain := mfderiv_comp (g • x)
    ((ha _).mdifferentiableAt (by simp))
    (((hc.comp hb) _).mdifferentiableAt (by simp))
  rw [mfderiv_comp (g • x) ((hc _).mdifferentiableAt (by simp))
    ((hb _).mdifferentiableAt (by simp))] at hchain
  simp only [Function.comp_apply] at hchain
  have hinv := mfderiv_comp (g • x) ((ha _).mdifferentiableAt (by simp))
    ((hb _).mdifferentiableAt (by simp))
  rw [hab, mfderiv_id, hbx] at hinv
  let A : E →L[ℂ] E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) a x
  let B : E →L[ℂ] E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) b (g • x)
  let T : E →L[ℂ] E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) c x
  have hchain' : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (a ∘ c ∘ b) (g • x) : E →L[ℂ] E) =
      A.comp (T.comp B) := by
    convert hchain using 1 <;> rw [hbx, hcx]
    rfl
  have hv := congrArg (fun T : E →L[ℂ] E ↦ T v) hinv
  change v = A (B v) at hv
  rw [hcomp]
  calc
    _ = A (T (B v)) := congrArg (fun L : E →L[ℂ] E ↦ L v) hchain'
    _ = A (Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ)) • B v) :=
      congrArg A (hk.2.2 (B v))
    _ = Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ)) • v := by
      rw [map_smul, ← hv]
    _ = _ := by rw [hord]

/-- RiemannRochTop: translating the initial point conjugates the deck element of a lifted loop. -/
lemma RiemannRochTop_lift_deck_conjugate {X U G : Type}
    [TopologicalSpace X] [TopologicalSpace U] [Group G] [MulAction G U]
    (f : U → X) (B : Set X) (hf : IsCoveringMapOn f Bᶜ)
    (hG : ∀ g : G, Continuous (fun u : U ↦ g • u))
    (hinv : ∀ (g : G) (u : U), f (g • u) = f u)
    {x : ↥(Bᶜ)} (c d : Path x x)
    (hcd : FundamentalGroup.fromPath ⟦c⟧ = FundamentalGroup.fromPath ⟦d⟧)
    (Γ Δ : C(unitInterval, U)) (g k l : G)
    (hΓ : ∀ t, f (Γ t) = (c t : X)) (hΔ : ∀ t, f (Δ t) = (d t : X))
    (hstart : Γ 0 = g • Δ 0) (hΓend : Γ 1 = k • Γ 0) (hΔend : Δ 1 = l • Δ 0)
    (hfree : MulAction.stabilizer G (Γ 0) = ⊥) : k = g * l * g⁻¹ := by
  let Δ' : C(unitInterval, U) := ⟨fun t ↦ g • Δ t, (hG g).comp Δ.continuous⟩
  have hΔ' : ∀ t, f (Δ' t) = (d t : X) := fun t ↦ (hinv g (Δ t)).trans (hΔ t)
  have hend := RiemannRochTop_coveringOn_lift_endpoint f B hf c d hcd Γ Δ'
    hΓ hΔ' hstart
  have heq : k • Γ 0 = (g * l * g⁻¹) • Γ 0 := by
    calc
      k • Γ 0 = Γ 1 := hΓend.symm
      _ = g • Δ 1 := hend
      _ = g • (l • Δ 0) := congrArg (fun u ↦ g • u) hΔend
      _ = (g * l * g⁻¹) • Γ 0 := by rw [hstart]; simp only [mul_smul, inv_smul_smul]
  have hmem : k⁻¹ * (g * l * g⁻¹) ∈ MulAction.stabilizer G (Γ 0) := by
    change (k⁻¹ * (g * l * g⁻¹)) • Γ 0 = Γ 0
    rw [mul_smul, ← heq, inv_smul_smul]
  have hunit : k⁻¹ * (g * l * g⁻¹) = 1 := by
    simpa only [hfree, Subgroup.mem_bot] using hmem
  exact inv_mul_eq_one.mp hunit

/-- RiemannRochTop: a reference lift determines the rotation clause for every loop in its class. -/
lemma RiemannRochTop_rotGen_of_reference_lift [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {G : Type} [Group G] [Finite G] [MulAction G C]
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (B : Set (OnePoint ℂ))
    (hfree : ∀ x, f x ∉ B → MulAction.stabilizer G x = ⊥)
    {y : ↥(Bᶜ)} (c d : Path y y)
    (hcd : FundamentalGroup.fromPath ⟦c⟧ = FundamentalGroup.fromPath ⟦d⟧)
    (Γ Δ : C(unitInterval, C)) (k l : G)
    (hΓ : ∀ t, f (Γ t) = (c t : OnePoint ℂ))
    (hΔ : ∀ t, f (Δ t) = (d t : OnePoint ℂ))
    (hΓend : Γ 1 = k • Γ 0) (hΔend : Δ 1 = l • Δ 0)
    (p : C) (hl : b4_IsRotGen E p l) :
    ∃ q, f q = f p ∧ b4_IsRotGen E q k := by
  have hbase : f (Δ 0) = f (Γ 0) := by rw [hΔ 0, hΓ 0, c.source, d.source]
  obtain ⟨g, hg⟩ := hgal.2 (Δ 0) (Γ 0) hbase
  have hfree₀ : MulAction.stabilizer G (Γ 0) = ⊥ := by
    apply hfree
    rw [hΓ 0]
    exact (c 0).property
  have hk := RiemannRochTop_lift_deck_conjugate f B
    (RiemannRochTop_galois_coveringOn hE hG f hf hgal B hfree)
    (fun g ↦ (hG g).continuous) hgal.1 c d hcd Γ Δ g k l hΓ hΔ hg.symm hΓend hΔend hfree₀
  refine ⟨g • p, hgal.1 g p, ?_⟩
  rw [hk]
  exact RiemannRochTop_rotGen_conjugate hG p g l hl

/-- RiemannRochTop: near a point, only stabilizer elements can identify two points of the neighborhood. -/
lemma RiemannRochTop_local_stabilizer [T2Space C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hG : ∀ g : G, Continuous (fun y : C ↦ g • y)) (x : C) :
    ∃ U : Set C, IsOpen U ∧ x ∈ U ∧
      ∀ (g : G) (y : C), y ∈ U → g • y ∈ U → g • x = x := by
  have hlocal : ∀ g : G, ∃ U : Set C, IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, g • y ∈ U → g • x = x) := by
    intro g
    by_cases hg : g • x = x
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ _ ↦ hg⟩
    obtain ⟨V, W, hV, hW, hxV, hgxW, hdis⟩ := t2_separation (Ne.symm hg)
    refine ⟨V ∩ (fun y : C ↦ g • y) ⁻¹' W, hV.inter (hW.preimage (hG g)),
      ⟨hxV, hgxW⟩, ?_⟩
    intro y hy hgy
    exact False.elim (Set.disjoint_left.mp hdis hgy.1 hy.2)
  choose U hU hxU hprop using hlocal
  refine ⟨⋂ g, U g, isOpen_iInter_of_finite hU, Set.mem_iInter.mpr hxU, ?_⟩
  intro g y hy hgy
  exact hprop g y (Set.mem_iInter.mp hy g) (Set.mem_iInter.mp hgy g)

/-- RiemannRochTop: the rotation generator generates the entire stabilizer. -/
lemma RiemannRochTop_rotGen_zpowers {G : Type} [Group G] [Finite G] [MulAction G C]
    (x : C) (k : G) (hk : b4_IsRotGen E x k) :
    Subgroup.zpowers k = MulAction.stabilizer G x := by
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hk.1)
  rw [Nat.card_zpowers, hk.2.1]

/-- RiemannRochTop: fibers near a branch point are exactly the orbits of its rotation generator. -/
lemma RiemannRochTop_local_cyclic_fibers [T2Space C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hG : ∀ g : G, Continuous (fun y : C ↦ g • y))
    {Y : Type} (f : C → Y) (hgal : b4_IsGaloisCover G f)
    (x : C) (k : G) (hk : b4_IsRotGen E x k) :
    ∃ U : Set C, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U,
        f y = f z ↔ ∃ m : ℕ, m < orderOf k ∧ z = k ^ m • y := by
  obtain ⟨U, hU, hx, hlocal⟩ := RiemannRochTop_local_stabilizer hG x
  refine ⟨U, hU, hx, fun y hy z hz ↦ ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨g, hg⟩ := hgal.2 y z h
    have hfix : g ∈ MulAction.stabilizer G x := hlocal g y hy (hg ▸ hz)
    rw [← RiemannRochTop_rotGen_zpowers x k hk] at hfix
    obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hfix)
    exact ⟨m, Finset.mem_range.mp hm, by rw [heq]; exact hg.symm⟩
  · rintro ⟨m, _, rfl⟩
    exact (hgal.1 (k ^ m) y).symm

/-- RiemannRochTop: weighted cyclic averaging produces an equivariant coordinate function. -/
lemma RiemannRochTop_cyclic_average_equivariant {G : Type} [Group G] [MulAction G C]
    (k : G) (n : ℕ) (hkn : k ^ n = 1) (ζ : ℂ) (hζ : ζ ≠ 0) (hζn : ζ ^ n = 1)
    (φ : C → E) (y : C) :
    (∑ j ∈ Finset.range n, (ζ⁻¹) ^ j • φ (k ^ j • (k • y))) =
      ζ • ∑ j ∈ Finset.range n, (ζ⁻¹) ^ j • φ (k ^ j • y) := by
  let F : ℕ → E := fun j ↦ (ζ⁻¹) ^ j • φ (k ^ j • y)
  have hterm : ∀ j, (ζ⁻¹) ^ j • φ (k ^ j • (k • y)) = ζ • F (j + 1) := by
    intro j
    rw [show k ^ j • (k • y) = k ^ (j + 1) • y by rw [pow_succ, mul_smul]]
    simp only [F, smul_smul]
    congr 1
    rw [pow_succ]
    field_simp [hζ]
  have hlast : F n = F 0 := by
    simp only [F, inv_pow, hζn, inv_one, hkn, one_smul, pow_zero, one_pow]
  have hshift : (∑ j ∈ Finset.range n, F (j + 1)) = ∑ j ∈ Finset.range n, F j := by
    have h₁ := Finset.sum_range_succ F n
    have h₂ := Finset.sum_range_succ' F n
    rw [hlast] at h₁
    exact add_right_cancel (h₂.symm.trans h₁)
  simp_rw [hterm]
  rw [← Finset.smul_sum, hshift]

/-- RiemannRochTop: the normalized weighted coordinate average has identity derivative. -/
lemma RiemannRochTop_cyclic_average_derivative {G : Type} [Group G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (x : C) (k : G) (hk : k • x = x) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hrot : b4cov_lam hE x k = ζ) (n : ℕ) (hn : 0 < n) :
    let φ := extChartAt 𝓘(ℂ, E) x
    HasStrictFDerivAt
      (fun z : E ↦ (n : ℂ)⁻¹ • ∑ j ∈ Finset.range n,
        (ζ⁻¹) ^ j • φ (k ^ j • φ.symm z))
      (ContinuousLinearMap.id ℂ E) (φ x) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  have := FiniteDimensional.complete ℂ E
  dsimp only
  let φ := extChartAt 𝓘(ℂ, E) x
  have hpow : ∀ j : ℕ, k ^ j • x = x := by
    intro j
    induction j with
    | zero => simp only [pow_zero, one_smul]
    | succ j ih => rw [pow_succ, mul_smul, hk, ih]
  have hrotpow : ∀ j : ℕ, b4cov_lam hE x (k ^ j) = ζ ^ j := by
    intro j
    induction j with
    | zero => simpa only [pow_zero] using (b4cov_lam_one hE (G := G) x)
    | succ j ih => rw [pow_succ, b4cov_lam_mul hE hG x _ _ hk, ih, hrot, pow_succ]
  have hder : ∀ j : ℕ, b4cov_der E x (k ^ j) =
      ζ ^ j • ContinuousLinearMap.id ℂ E := by
    intro j
    ext v
    rw [b4cov_der_apply hE, hrotpow]
    rfl
  have hGj : ∀ j : ℕ, HasStrictFDerivAt
      (fun z : E ↦ (ζ⁻¹) ^ j • φ (k ^ j • φ.symm z))
      (ContinuousLinearMap.id ℂ E) (φ x) := by
    intro j
    have han := b4cov_analyticAt_chart (fun y : C ↦ k ^ j • y) (hG _) x x (φ x)
      (mem_extChartAt_target x) (by
        simp only [φ, extChartAt_to_inv, hpow]
        exact mem_extChartAt_source x)
    have hmd := ((hG (k ^ j)) x).mdifferentiableAt (by simp)
    have hab := hmd.mfderiv_abuse
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ] at hab
    have hw : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x (fun y : C ↦ k ^ j • y) =
        φ ∘ (fun y : C ↦ k ^ j • y) ∘ φ.symm := by
      simp only [writtenInExtChartAt, hpow, φ]
    rw [hw] at hab
    have hd : fderiv ℂ (φ ∘ (fun y : C ↦ k ^ j • y) ∘ φ.symm) (φ x) =
        ζ ^ j • ContinuousLinearMap.id ℂ E := by
      rw [← hab]
      exact hder j
    have hh := han.hasStrictFDerivAt.const_smul ((ζ⁻¹) ^ j)
    rw [hd, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero j hζ), one_smul] at hh
    convert hh using 1
    funext z
    simp only [Pi.smul_apply, Function.comp_apply, inv_pow] <;> rfl
  have hsum := (HasStrictFDerivAt.sum (u := Finset.range n) fun j _ ↦ hGj j).const_smul
    ((n : ℂ)⁻¹)
  convert hsum using 1
  · funext z
    simp only [φ, Pi.smul_apply, Finset.sum_apply]
  · rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

/-- RiemannRochTop: the weighted coordinate average is holomorphic at a fixed point. -/
lemma RiemannRochTop_cyclic_average_holomorphic {G : Type} [Group G] [MulAction G C]
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (x : C) (k : G) (hk : k • x = x) (ζ : ℂ) (n : ℕ) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω
      (fun y : C ↦ (n : ℂ)⁻¹ •
        ∑ j ∈ Finset.range n, (ζ⁻¹) ^ j • (chartAt E x) (k ^ j • y)) x := by
  have hpow : ∀ j : ℕ, k ^ j • x = x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => simp only [pow_succ', mul_smul, ih, hk]
  have hj : ∀ j : ℕ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω
      (fun y : C ↦ (ζ⁻¹) ^ j • (chartAt E x) (k ^ j • y)) x := by
    intro j
    have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E x) (k ^ j • x) := by
      rw [hpow]
      exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
        (mem_chart_source E x)
    exact (contMDiffAt_const (I' := 𝓘(ℂ, ℂ))).smul (hc.comp x (hG (k ^ j) x))
  exact (contMDiffAt_const (I' := 𝓘(ℂ, ℂ))).smul
    (ContMDiffAt.sum (fun j (_ : j ∈ Finset.range n) ↦ hj j))

/-- RiemannRochTop: periodic holomorphic actions have biholomorphic rotation coordinates at fixed points. -/
lemma RiemannRochTop_local_biholomorphic_rotation_coordinates {G : Type} [Group G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (x : C) (k : G) (hk : k • x = x) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hrot : b4cov_lam hE x k = ζ) (n : ℕ) (hn : 0 < n)
    (hkn : k ^ n = 1) (hζn : ζ ^ n = 1) :
    ∃ e : OpenPartialHomeomorph C E, x ∈ e.source ∧ e x = 0 ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e x ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm 0 ∧
      ∀ᶠ y in 𝓝 x, e (k • y) = ζ • e y := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  have := FiniteDimensional.complete ℂ E
  let φ := chartAt E x
  let ψ : C → E := fun y ↦ (n : ℂ)⁻¹ •
    ∑ j ∈ Finset.range n, (ζ⁻¹) ^ j • φ (k ^ j • y)
  let Ψ : E → E := ψ ∘ φ.symm
  have hψ : ∀ y, ψ (k • y) = ζ • ψ y := by
    intro y
    change (n : ℂ)⁻¹ • _ = ζ • ((n : ℂ)⁻¹ • _)
    rw [RiemannRochTop_cyclic_average_equivariant k n hkn ζ hζ hζn φ y, smul_comm]
  have hψx : ψ x = ζ • ψ x := by simpa only [hk] using hψ x
  have hD : HasStrictFDerivAt Ψ
      ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) (φ x) := by
    simpa only [ContinuousLinearEquiv.coe_refl, Ψ, ψ, φ, extChartAt_coe,
      extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_def, id_eq] using
      (RiemannRochTop_cyclic_average_derivative hE hG x k hk ζ hζ hrot n hn)
  let P := hD.toOpenPartialHomeomorph Ψ
  have hP : (P : E → E) = Ψ := hD.toOpenPartialHomeomorph_coe
  let e₀ := φ.trans P
  have hx₀ : x ∈ e₀.source :=
    ⟨mem_chart_source E x, hD.mem_toOpenPartialHomeomorph_source⟩
  have he₀ : ∀ y ∈ φ.source, e₀ y = ψ y := by
    intro y hy
    change P (φ y) = ψ y
    rw [hP]
    change ψ (φ.symm (φ y)) = ψ y
    rw [φ.left_inv hy]
  let e := e₀.trans (Homeomorph.addRight (-e₀ x)).toOpenPartialHomeomorph
  have he : ∀ y, e y = e₀ y + -e₀ x := fun _ ↦ rfl
  have hψhol : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω ψ x :=
    RiemannRochTop_cyclic_average_holomorphic hG x k hk ζ n
  have hehol : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e x := by
    apply (hψhol.add (contMDiffAt_const (c := -ψ x))).congr_of_eventuallyEq
    filter_upwards [φ.open_source.mem_nhds (mem_chart_source E x)] with y hy
    rw [he, he₀ y hy, he₀ x (mem_chart_source E x)]
    rfl
  have hφsym : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω φ.symm (φ x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      (φ.map_source (mem_chart_source E x))
  have hΨhol : ContDiffAt ℂ ω Ψ (φ x) := by
    have hψ' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω ψ (φ.symm (φ x)) := by
      rw [φ.left_inv (mem_chart_source E x)]
      exact hψhol
    exact (hψ'.comp (φ x) hφsym).contDiffAt
  have hPP : P.symm (P (φ x)) = φ x := P.left_inv hD.mem_toOpenPartialHomeomorph_source
  have hPinv : ContDiffAt ℂ ω P.symm (P (φ x)) := by
    apply P.contDiffAt_symm (f₀' := ContinuousLinearEquiv.refl ℂ E)
      (P.map_source hD.mem_toOpenPartialHomeomorph_source)
    · rw [hPP, hP]
      exact hD.hasFDerivAt
    · rw [hPP, hP]
      exact hΨhol
  have he₀inv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e₀.symm (e₀ x) := by
    have hφ' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω φ.symm (P.symm (P (φ x))) := by
      rw [hPP]
      exact hφsym
    exact hφ'.comp (P (φ x)) hPinv.contMDiffAt
  have heinv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm 0 := by
    have ht : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun z : E ↦ z + e₀ x) 0 :=
      contMDiffAt_id.add contMDiffAt_const
    have hb : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e₀.symm (0 + e₀ x) := by
      simpa only [zero_add] using he₀inv
    convert hb.comp 0 ht using 1
    funext z
    change e₀.symm (z + - -e₀ x) = e₀.symm (z + e₀ x)
    rw [neg_neg]
  refine ⟨e, ⟨hx₀, Set.mem_univ _⟩, by rw [he, add_neg_cancel], hehol, heinv, ?_⟩
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ φ.source := φ.open_source.mem_nhds (mem_chart_source E x)
  have hknear : ∀ᶠ y in 𝓝 x, k • y ∈ φ.source :=
    (hG k).continuous.continuousAt.preimage_mem_nhds (by rw [hk]; exact hnear)
  filter_upwards [hnear, hknear] with y hy hky
  rw [he, he, he₀ y hy, he₀ (k • y) hky, he₀ x (mem_chart_source E x), hψ,
    smul_add, smul_neg, ← hψx]

/-- RiemannRochTop: a periodic holomorphic group element has local rotation coordinates. -/
lemma RiemannRochTop_local_rotation_coordinates {G : Type} [Group G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (x : C) (k : G) (hk : k • x = x) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hrot : b4cov_lam hE x k = ζ) (n : ℕ) (hn : 0 < n)
    (hkn : k ^ n = 1) (hζn : ζ ^ n = 1) :
    ∃ e : OpenPartialHomeomorph C E, x ∈ e.source ∧ e x = 0 ∧
      ∀ᶠ y in 𝓝 x, e (k • y) = ζ • e y := by
  obtain ⟨e, hx, he, _, _, hlocal⟩ :=
    RiemannRochTop_local_biholomorphic_rotation_coordinates hE hG x k hk ζ hζ hrot n hn hkn hζn
  exact ⟨e, hx, he, hlocal⟩

/-- RiemannRochTop: local rotation coordinates intertwine the inverse chart on a small ball. -/
lemma RiemannRochTop_inverse_rotation_ball {G : Type} [Group G] [MulAction G C]
    (e : OpenPartialHomeomorph C E) (x : C) (hx : x ∈ e.source) (he : e x = 0)
    (k : G) (hk : k • x = x) (hcont : Continuous (fun y : C ↦ k • y)) (ζ : ℂ)
    (hrot : ∀ᶠ y in 𝓝 x, e (k • y) = ζ • e y) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.ball (0 : E) ε ⊆ e.target ∧
      ∀ z ∈ Metric.ball (0 : E) ε, e.symm (ζ • z) = k • e.symm z := by
  have hz : (0 : E) ∈ e.target := he ▸ e.map_source hx
  have hinv : e.symm (0 : E) = x := by rw [← he, e.left_inv hx]
  have hc := e.continuousAt_symm hz
  have hc' : Tendsto e.symm (𝓝 (0 : E)) (𝓝 x) := by
    simpa only [hinv] using hc.tendsto
  have h₁ : ∀ᶠ z in 𝓝 (0 : E), z ∈ e.target := e.open_target.mem_nhds hz
  have h₂ : ∀ᶠ z in 𝓝 (0 : E), e (k • e.symm z) = ζ • e (e.symm z) :=
    hc'.eventually hrot
  have h₃ : ∀ᶠ z in 𝓝 (0 : E), k • e.symm z ∈ e.source :=
    (hcont.continuousAt.comp hc).preimage_mem_nhds
      (by rw [Function.comp_apply, hinv, hk]; exact e.open_source.mem_nhds hx)
  have hall : ∀ᶠ z in 𝓝 (0 : E), z ∈ e.target ∧ e.symm (ζ • z) = k • e.symm z := by
    filter_upwards [h₁, h₂, h₃] with z hz hzrot hzsrc
    refine ⟨hz, ?_⟩
    rw [e.right_inv hz] at hzrot
    rw [← hzrot, e.left_inv hzsrc]
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff_ball.mp hall
  exact ⟨ε, hε, fun z hz ↦ (hall z hz).1, fun z hz ↦ (hall z hz).2⟩

/-- RiemannRochTop: inverse rotation coordinates intertwine all powers on the same ball. -/
lemma RiemannRochTop_inverse_rotation_pow {G : Type} [Group G] [MulAction G C]
    (e : OpenPartialHomeomorph C E) (k : G) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (ε : ℝ)
    (hrot : ∀ z ∈ Metric.ball (0 : E) ε, e.symm (ζ • z) = k • e.symm z)
    (m : ℕ) (z : E) (hz : z ∈ Metric.ball (0 : E) ε) :
    e.symm (ζ ^ m • z) = k ^ m • e.symm z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hz' : ζ ^ m • z ∈ Metric.ball (0 : E) ε := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_smul, norm_pow, hζ,
        one_pow, one_mul] using hz
    simpa only [pow_succ', mul_smul] using
      (hrot (ζ ^ m • z) hz').trans (congrArg (fun y : C ↦ k • y) ih)

/-- RiemannRochTop: a circular coordinate arc lifts to a path with the specified rotation endpoint. -/
lemma RiemannRochTop_rotation_arc {G : Type} [Group G] [MulAction G C]
    (e : OpenPartialHomeomorph C E) (x : C) (he : e x = 0) (k : G) (θ ε : ℝ)
    (hball : Metric.ball (0 : E) ε ⊆ e.target)
    (hrot : ∀ z ∈ Metric.ball (0 : E) ε,
      e.symm (Complex.exp (θ * Complex.I) • z) = k • e.symm z)
    (v : E) (hv : v ∈ Metric.ball (0 : E) ε) (hv0 : v ≠ 0) :
    ∃ Γ : C(unitInterval, C), Γ 0 = e.symm v ∧ Γ 1 = k • Γ 0 ∧
      ∀ t, Γ t ∈ e.source ∧ Γ t ≠ x := by
  let q : unitInterval → E := fun t ↦
    Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I) • v
  have hq : Continuous q := by fun_prop
  have hnorm : ∀ t, ‖q t‖ = ‖v‖ := by
    intro t
    simp only [q, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hqb : ∀ t, q t ∈ Metric.ball (0 : E) ε := by
    intro t
    simpa only [Metric.mem_ball, dist_zero_right, hnorm t] using hv
  have hqc : Continuous (e.symm ∘ q) :=
    e.continuousOn_invFun.comp_continuous hq (fun t ↦ hball (hqb t))
  let Γ : C(unitInterval, C) := ⟨e.symm ∘ q, hqc⟩
  have hzero : Γ 0 = e.symm v := by
    change e.symm (q 0) = e.symm v
    simp [q]
  refine ⟨Γ, hzero, ?_, fun t ↦ ⟨e.map_target (hball (hqb t)), ?_⟩⟩
  · rw [hzero]
    change e.symm (q 1) = k • e.symm v
    simpa [q] using hrot v hv
  · intro ht
    have hz : q t = 0 := by
      calc
        q t = e (e.symm (q t)) := (e.right_inv (hball (hqb t))).symm
        _ = e x := congrArg e ht
        _ = 0 := he
    have hnonzero : q t ≠ 0 := smul_ne_zero (Complex.exp_ne_zero _) hv0
    exact hnonzero hz

/-- RiemannRochTop: a stabilizer rotation generator acts by its primitive root in inverse coordinates. -/
lemma RiemannRochTop_rotGen_coordinates {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (x : C) (k : G) (hk : b4_IsRotGen E x k) :
    ∃ e : OpenPartialHomeomorph C E, x ∈ e.source ∧ e x = 0 ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e x ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm 0 ∧
      ∃ ε : ℝ, 0 < ε ∧ Metric.ball (0 : E) ε ⊆ e.target ∧
        ∀ z ∈ Metric.ball (0 : E) ε,
          e.symm (Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ)) • z) =
            k • e.symm z := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ))
  have hn : 0 < orderOf k := orderOf_pos k
  have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζn : ζ ^ orderOf k = 1 := (Complex.isPrimitiveRoot_exp (orderOf k) hn.ne').pow_eq_one
  have hrot : b4cov_lam hE x k = ζ := b4cov_lam_eq_of_apply hE x k ζ hk.2.2
  obtain ⟨e, hx, he, hehol, heinv, hlocal⟩ :=
    RiemannRochTop_local_biholomorphic_rotation_coordinates hE hG x k hk.1
    ζ hζ hrot (orderOf k) hn (pow_orderOf_eq_one k) hζn
  exact ⟨e, hx, he, hehol, heinv, RiemannRochTop_inverse_rotation_ball e x hx he k hk.1
    (hG k).continuous ζ hlocal⟩

/-- RiemannRochTop: local fibers in rotation coordinates are precisely root-of-unity orbits. -/
lemma RiemannRochTop_rotGen_coordinate_fibers [T2Space C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    {Y : Type} (f : C → Y) (hgal : b4_IsGaloisCover G f)
    (x : C) (k : G) (hk : b4_IsRotGen E x k) :
    ∃ e : OpenPartialHomeomorph C E, x ∈ e.source ∧ e x = 0 ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e x ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm 0 ∧
      (∀ᶠ z in 𝓝 (0 : E),
        e.symm (Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ)) • z) = k • e.symm z) ∧
      ∃ ε : ℝ, 0 < ε ∧ Metric.ball (0 : E) ε ⊆ e.target ∧
        ∀ v ∈ Metric.ball (0 : E) ε, ∀ w ∈ Metric.ball (0 : E) ε,
          f (e.symm v) = f (e.symm w) ↔
            ∃ m : ℕ, m < orderOf k ∧
              w = Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ)) ^ m • v := by
  obtain ⟨U, hU, hxU, hfib⟩ :=
    RiemannRochTop_local_cyclic_fibers (fun g ↦ (hG g).continuous) f hgal x k hk
  obtain ⟨e, hx, he, hehol, heinv, ε, hε, _, hrot⟩ :=
    RiemannRochTop_rotGen_coordinates hE hG x k hk
  let d := e.restrOpen U hU
  have hxd : x ∈ d.source := ⟨hx, hxU⟩
  have hd : d x = 0 := he
  have hz : (0 : E) ∈ d.target := hd ▸ d.map_source hxd
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp d.open_target 0 hz
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ))
  have hζ : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (Complex.isPrimitiveRoot_exp (orderOf k) (orderOf_pos k).ne').pow_eq_one (orderOf_pos k).ne'
  have hball : Metric.ball (0 : E) (min ε δ) ⊆ d.target :=
    (Metric.ball_subset_ball (min_le_right ε δ)).trans hδball
  have hdrot : ∀ z ∈ Metric.ball (0 : E) (min ε δ), d.symm (ζ • z) = k • d.symm z := by
    intro z hz
    simpa only [d, OpenPartialHomeomorph.coe_restrOpen_symm] using
      hrot z (Metric.ball_subset_ball (min_le_left ε δ) hz)
  have hpow := RiemannRochTop_inverse_rotation_pow d k ζ hζ (min ε δ) hdrot
  have hdhol : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω d x := by
    simpa only [d, OpenPartialHomeomorph.coe_restrOpen] using hehol
  have hdinv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω d.symm 0 := by
    simpa only [d, OpenPartialHomeomorph.coe_restrOpen_symm] using heinv
  have hdnear : ∀ᶠ z in 𝓝 (0 : E), d.symm (ζ • z) = k • d.symm z := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hε hδ)] with z hz
    exact hdrot z hz
  refine ⟨d, hxd, hd, hdhol, hdinv, hdnear, min ε δ, lt_min hε hδ, hball, ?_⟩
  intro v hv w hw
  constructor
  · intro h
    obtain ⟨m, hm, heq⟩ := (hfib _ (d.map_target (hball hv)).2
      _ (d.map_target (hball hw)).2).mp h
    have hmv : ζ ^ m • v ∈ Metric.ball (0 : E) (min ε δ) := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_smul, norm_pow, hζ,
        one_pow, one_mul] using hv
    refine ⟨m, hm, ?_⟩
    have hi : d.symm w = d.symm (ζ ^ m • v) := heq.trans (hpow m v hv).symm
    simpa only [d.right_inv (hball hw), d.right_inv (hball hmv)] using congrArg d hi
  · rintro ⟨m, _, rfl⟩
    rw [hpow m v hv]
    exact (hgal.1 (k ^ m) (d.symm v)).symm

/-- RiemannRochTop: fibers of a power map are orbits of a primitive root. -/
lemma RiemannRochTop_power_fibers (n : ℕ) (hn : 0 < n) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ n) (v w : ℂ) :
    v ^ n = w ^ n ↔ ∃ m : ℕ, m < n ∧ w = ζ ^ m * v := by
  letI : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro h
    by_cases hv : v = 0
    · have hw : w = 0 := by
        by_contra hw
        apply pow_ne_zero n hw
        rw [← h, hv, zero_pow hn.ne']
      exact ⟨0, hn, by simp [hv, hw]⟩
    · have hratio : (w / v) ^ n = 1 := by
        rw [div_pow, ← h, div_self (pow_ne_zero _ hv)]
      obtain ⟨m, hm, heq⟩ := hζ.eq_pow_of_pow_eq_one hratio
      exact ⟨m, hm, by rw [heq, div_mul_cancel₀ _ hv]⟩
  · rintro ⟨m, _, rfl⟩
    rw [mul_pow, ← pow_mul, Nat.mul_comm m n, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

/-- RiemannRochTop: in a complex coordinate disk, Galois fibers coincide with power-map fibers. -/
lemma RiemannRochTop_local_power_fibers [T2Space C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    {Y : Type} (f : C → Y) (hgal : b4_IsGaloisCover G f)
    (x : C) (k : G) (hk : b4_IsRotGen E x k) :
    ∃ e : OpenPartialHomeomorph C ℂ, x ∈ e.source ∧ e x = 0 ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω e x ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω e.symm 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ),
        e.symm (Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ)) * z) = k • e.symm z) ∧
      ∃ ε : ℝ, 0 < ε ∧ Metric.ball (0 : ℂ) ε ⊆ e.target ∧
        ∀ v ∈ Metric.ball (0 : ℂ) ε, ∀ w ∈ Metric.ball (0 : ℂ) ε,
          f (e.symm v) = f (e.symm w) ↔ v ^ orderOf k = w ^ orderOf k := by
  obtain ⟨e, hx, he, hehol, heinv, hrot, ε, hε, hball, hfib⟩ :=
    RiemannRochTop_rotGen_coordinate_fibers hE hG f hgal x k hk
  let L := b4cov_lineEquiv hE
  let d := e.trans L.symm.toHomeomorph.toOpenPartialHomeomorph
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), L z ∈ Metric.ball (0 : E) ε :=
    L.continuous.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (0 : E) hε)
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  have hxd : x ∈ d.source := ⟨hx, Set.mem_univ _⟩
  have hd : d x = 0 := by change L.symm (e x) = 0; rw [he, map_zero]
  have hdhol : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω d x :=
    L.symm.contDiff.contDiffAt.contMDiffAt.comp x hehol
  have hdinv : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω d.symm 0 := by
    have hi : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm (L (0 : ℂ)) := by
      simpa only [map_zero] using heinv
    exact hi.comp 0 L.contDiff.contDiffAt.contMDiffAt
  have hL : Tendsto L (𝓝 (0 : ℂ)) (𝓝 (0 : E)) := by
    simpa only [map_zero] using L.continuous.tendsto (0 : ℂ)
  have hdrot : ∀ᶠ z in 𝓝 (0 : ℂ),
      d.symm (Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ)) * z) = k • d.symm z := by
    filter_upwards [hL.eventually hrot] with z hz
    change e.symm (L (Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ)) • z)) =
      k • e.symm (L z)
    rw [map_smul]
    exact hz
  refine ⟨d, hxd, hd, hdhol, hdinv, hdrot, δ, hδ, ?_, ?_⟩
  · intro z hz
    exact ⟨Set.mem_univ _, hball (hδball z hz)⟩
  · intro v hv w hw
    change f (e.symm (L v)) = f (e.symm (L w)) ↔ v ^ orderOf k = w ^ orderOf k
    rw [hfib _ (hδball v hv) _ (hδball w hw)]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ))
    have hroot := Complex.isPrimitiveRoot_exp (orderOf k) (orderOf_pos k).ne'
    constructor
    · rintro ⟨m, hm, heq⟩
      apply (RiemannRochTop_power_fibers (orderOf k) (orderOf_pos k) ζ hroot v w).mpr
      refine ⟨m, hm, L.injective ?_⟩
      change L w = L (ζ ^ m • v)
      rw [map_smul]
      exact heq
    · intro h
      obtain ⟨m, hm, heq⟩ :=
        (RiemannRochTop_power_fibers (orderOf k) (orderOf_pos k) ζ hroot v w).mp h
      refine ⟨m, hm, ?_⟩
      change L w = ζ ^ m • L v
      rw [← map_smul]
      exact congrArg L heq

/-- RiemannRochTop: analyticity descends through a positive complex power at the origin. -/
lemma RiemannRochTop_analytic_descends_power
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : ℂ → F) (n : ℕ) (hn : 0 < n)
    (hc : ContinuousAt f 0) (ha : AnalyticAt ℂ (fun z : ℂ ↦ f (z ^ n)) 0) :
    AnalyticAt ℂ f 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ha.eventually_analyticAt
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc
  have hnear : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ Metric.ball 0 (ε ^ n) :=
    Metric.ball_mem_nhds _ (pow_pos hε n)
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with w hw hwn
  have hw0 : w ≠ 0 := hwn
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w hn
  have hz0 : z ≠ 0 := by
    intro h
    apply hw0
    rw [← hz, h, zero_pow hn.ne']
  have hzball : z ∈ Metric.ball (0 : ℂ) ε := by
    have hp : ‖z‖ ^ n < ε ^ n := by
      rw [← norm_pow, hz]
      simpa only [Metric.mem_ball, dist_zero_right] using hw
    simpa only [Metric.mem_ball, dist_zero_right] using
      (pow_lt_pow_iff_left₀ (norm_nonneg z) hε.le hn.ne').mp hp
  have hd : deriv (fun z : ℂ ↦ z ^ n) z ≠ 0 := by
    rw [deriv_pow_field]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hz0)
  have hf : AnalyticAt ℂ f (z ^ n) :=
    (analyticAt_comp_iff_of_deriv_ne_zero (analyticAt_id.pow n) hd).mp (hball z hzball)
  rw [hz] at hf
  exact hf.differentiableAt

/-- RiemannRochTop: a nonconstant analytic germ has no critical points sufficiently near its center. -/
lemma RiemannRochTop_deriv_punctured_ne_zero (f : ℂ → ℂ) (x : ℂ)
    (ha : AnalyticAt ℂ f x) (hn : ¬ ∀ᶠ z in 𝓝 x, f z = f x) :
    ∀ᶠ z in 𝓝[≠] x, deriv f z ≠ 0 := by
  rcases ha.deriv.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    apply hn
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (ha.eventually_analyticAt.and hzero)
    have hd : DifferentiableOn ℂ f (Metric.ball x r) :=
      fun z hz ↦ (hball z hz).1.differentiableAt.differentiableWithinAt
    have hz : (Metric.ball x r).EqOn (deriv f) 0 := fun z hz ↦ (hball z hz).2
    filter_upwards [Metric.ball_mem_nhds x hr] with z hz'
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x r).isPreconnected
      hd hz hz' (Metric.mem_ball_self hr)
  · exact hne

/-- RiemannRochTop: a holomorphic local homeomorphism has a holomorphic inverse germ. -/
lemma RiemannRochTop_analytic_local_homeomorph_inverse
    (e : OpenPartialHomeomorph ℂ ℂ) (x : ℂ) (hx : x ∈ e.source)
    (ha : AnalyticAt ℂ e x) : AnalyticAt ℂ e.symm (e x) := by
  have hn : ¬ ∀ᶠ z in 𝓝 x, e z = e x := by
    intro h
    have hfalse : ∀ᶠ z in 𝓝[≠] x, False := by
      filter_upwards [nhdsWithin_le_nhds h,
        nhdsWithin_le_nhds (e.open_source.mem_nhds hx), self_mem_nhdsWithin] with z hz hs hne
      exact hne (e.injOn hs hx hz)
    obtain ⟨z, hz⟩ := hfalse.exists
    exact hz
  have ht : Tendsto e.symm (𝓝[≠] (e x)) (𝓝[≠] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(e.tendsto_symm hx).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source hx))] with y hy hyt
    change e.symm y ≠ x
    intro heq
    apply hy
    rw [← e.right_inv hyt, heq]
    exact Set.mem_singleton _
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
    (e.continuousAt_symm (e.map_source hx))
  have hd := ht.eventually (RiemannRochTop_deriv_punctured_ne_zero e x ha hn)
  have hanalytic := ht.eventually (nhdsWithin_le_nhds ha.eventually_analyticAt)
  filter_upwards [hd, hanalytic,
    nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source hx))] with y hdy hay hyt
  have hcomp : AnalyticAt ℂ (e.symm ∘ e) (e.symm y) := by
    apply analyticAt_id.congr
    filter_upwards [e.open_source.mem_nhds (e.map_target hyt)] with z hz
    exact (e.left_inv hz).symm
  have hinv := (analyticAt_comp_iff_of_deriv_ne_zero hay hdy).mp hcomp
  rw [e.right_inv hyt] at hinv
  exact hinv.differentiableAt

/-- RiemannRochTop: an analytic local homeomorphism has nonzero complex derivative. -/
lemma RiemannRochTop_local_homeomorph_deriv_ne_zero
    (e : OpenPartialHomeomorph ℂ ℂ) (x : ℂ) (hx : x ∈ e.source)
    (ha : AnalyticAt ℂ e x) : deriv e x ≠ 0 := by
  have hi := RiemannRochTop_analytic_local_homeomorph_inverse e x hx ha
  have hd := hi.differentiableAt.hasDerivAt.comp x ha.differentiableAt.hasDerivAt
  have hid : HasDerivAt (e.symm ∘ e) 1 x :=
    (hasDerivAt_id x).congr_of_eventuallyEq (e.eventually_left_inverse hx)
  have hm := hd.unique hid
  intro hzero
  simp only [hzero, mul_zero, zero_ne_one] at hm

/-- RiemannRochTop: an injective analytic germ defines a local homeomorphism. -/
lemma RiemannRochTop_injective_analytic_local_homeomorph
    (f : ℂ → ℂ) (x : ℂ) (ha : AnalyticAt ℂ f x)
    (s : Set ℂ) (hs : s ∈ 𝓝 x) (hi : Set.InjOn f s) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, x ∈ e.source ∧ (e : ℂ → ℂ) = f := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (ha.eventually_analyticAt.and hs)
  have hia : Set.InjOn f (Metric.ball x r) := hi.mono (fun z hz ↦ (hball z hz).2)
  have haa : AnalyticOnNhd ℂ f (Metric.ball x r) := fun z hz ↦ (hball z hz).1
  have hopen : ∀ u ⊆ Metric.ball x r, IsOpen u → IsOpen (f '' u) := by
    rcases haa.is_constant_or_isOpen (convex_ball x r).isPreconnected with hc | ho
    · obtain ⟨c, hc⟩ := hc
      have hfalse : ∀ᶠ z in 𝓝[≠] x, False := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr),
          self_mem_nhdsWithin] with z hz hne
        exact hne (hia hz (Metric.mem_ball_self hr)
          ((hc z hz).trans (hc x (Metric.mem_ball_self hr)).symm))
      obtain ⟨z, hz⟩ := hfalse.exists
      exact hz.elim
    · exact ho
  let p : PartialEquiv ℂ ℂ := hia.toPartialEquiv f (Metric.ball x r)
  have hp : IsOpenMap (p.source.domRestrict p) := by
    change IsOpenMap (fun z : ↥(Metric.ball x r) ↦ f (z : ℂ))
    intro u hu
    change IsOpen ((fun z : ↥(Metric.ball x r) ↦ f (z : ℂ)) '' u)
    rw [← Set.image_image]
    apply hopen _ ?_ (Metric.isOpen_ball.isOpenMap_subtype_val u hu)
    rintro z ⟨w, hw, rfl⟩
    exact w.property
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict p haa.continuousOn hp
    Metric.isOpen_ball, Metric.mem_ball_self hr, rfl⟩


end HodgeLean.Foundations.Program
