module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.FiniteConfigurationAmbient
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingAtlas
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPath

@[expose] public section

noncomputable section
open Set Topology

namespace HodgeLean.Foundations.Program.G34Native

/-- A jointly continuous chart of ordered branch complements, with its fibre maps.
Source: Restriction of ambient motion in G34 v1.5, Lemma 8.2 and Appendix A. -/
structure BranchConfigurationChart {B : Type*} [TopologicalSpace B] {r : ℕ}
    (D : B → Fin r → OnePoint ℂ) (b₀ : B) where
  chart : (B × ↥(Set.range (D b₀))ᶜ) ≃ₜ
    {p : B × OnePoint ℂ // p.2 ∉ Set.range (D p.1)}
  move : ∀ b, ↥(Set.range (D b₀))ᶜ ≃ₜ ↥(Set.range (D b))ᶜ
  chart_fibre : ∀ b y, chart (b, y) = ⟨(b, (move b y).val), (move b y).property⟩
  move_reference : ∀ y, move b₀ y = y

example {B : Type*} [TopologicalSpace B] {r : ℕ}
    {D : B → Fin r → OnePoint ℂ} {b₀ : B}
    (T : BranchConfigurationChart D b₀) (b : B) (y : ↥(Set.range (D b₀))ᶜ) :
    (T.chart (b, y)).val = (b, (T.move b y).val) :=
  congrArg Subtype.val (T.chart_fibre b y)

namespace BranchConfigurationChart

/-- The total complement of the ordered branch graphs.
Source: G34 v1.5, Lemma 8.2, restriction to the moving punctured spheres. -/
abbrev Total {B : Type*} {r : ℕ} (D : B → Fin r → OnePoint ℂ) :=
  {p : B × OnePoint ℂ // p.2 ∉ Set.range (D p.1)}

example {B : Type*} {r : ℕ} (D : B → Fin r → OnePoint ℂ) (b : B)
    (z : ↥(Set.range (D b))ᶜ) : Total D :=
  ⟨(b, z.val), z.property⟩

/-- The sphere homeomorphism on one fibre of a fibre-preserving ambient map.
Source: the sphere map in `BranchConfigurationChart.ofAmbient`. -/
def sphereFibre {B : Type*} [TopologicalSpace B]
    (E : (B × OnePoint ℂ) ≃ₜ (B × OnePoint ℂ))
    (hEf : ∀ b z, (E (b, z)).1 = b) (b : B) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  { toFun := fun z ↦ (E (b, z)).2
    invFun := fun z ↦ (E.symm (b, z)).2
    left_inv := fun z ↦ by
      have h : (b, (E (b, z)).2) = E (b, z) := Prod.ext (hEf b z).symm rfl
      change (E.symm (b, (E (b, z)).2)).2 = z
      rw [h, E.symm_apply_apply]
    right_inv := fun z ↦ by
      have h := hEf (E.symm (b, z)).1 (E.symm (b, z)).2
      change (E (E.symm (b, z))).1 = _ at h
      rw [E.apply_symm_apply] at h
      have hp : (b, (E.symm (b, z)).2) = E.symm (b, z) := Prod.ext h rfl
      change (E (b, (E.symm (b, z)).2)).2 = z
      rw [hp, E.apply_symm_apply]
    continuous_toFun := continuous_snd.comp (E.continuous.comp
      (continuous_const.prodMk continuous_id))
    continuous_invFun := continuous_snd.comp (E.symm.continuous.comp
      (continuous_const.prodMk continuous_id)) }

example :
    sphereFibre (Homeomorph.refl (Unit × OnePoint ℂ)) (fun _ _ ↦ rfl) ()
      ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := rfl

set_option maxHeartbeats 400000 in
/-- Restrict one normalized ambient homeomorphism to the ordered branch complements.
Source: The complement restriction in `marked_plumbing_configuration_trivialization_aux`. -/
def ofAmbient {B : Type*} [TopologicalSpace B] {r : ℕ}
    {D : B → Fin r → OnePoint ℂ} {b₀ : B}
    (E : (B × OnePoint ℂ) ≃ₜ (B × OnePoint ℂ))
    (hEf : ∀ b z, (E (b, z)).1 = b)
    (hEr : ∀ z, E (b₀, z) = (b₀, z))
    (hbranch : ∀ b j, E (b, D b₀ j) = (b, D b j)) :
    BranchConfigurationChart D b₀ := by
  have hpre (b : B) (z : OnePoint ℂ) :
      z ∈ (Set.range (D b₀))ᶜ ↔ (E (b, z)).2 ∈ (Set.range (D b))ᶜ := by
    change z ∉ Set.range (D b₀) ↔ (E (b, z)).2 ∉ Set.range (D b)
    apply not_congr
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j, (congrArg Prod.snd (hbranch b j)).symm⟩
    · rintro ⟨j, hj⟩
      have heq : E (b, D b₀ j) = E (b, z) :=
        (hbranch b j).trans (Prod.ext (hEf b z).symm hj)
      exact ⟨j, congrArg Prod.snd (E.injective heq)⟩
  let chart : (B × ↥(Set.range (D b₀))ᶜ) ≃ₜ Total D :=
    let emb : (B × ↥(Set.range (D b₀))ᶜ) ≃ₜ {p : B × OnePoint ℂ // p.2 ∈ (Set.range (D b₀))ᶜ} :=
      { toFun := fun p ↦ ⟨(p.1, p.2.val), p.2.property⟩
        invFun := fun p ↦ (p.val.1, ⟨p.val.2, p.property⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
        continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
    emb.trans (E.subtype fun p ↦ by
      rcases p with ⟨b, z⟩
      change z ∈ (Set.range (D b₀))ᶜ ↔ (E (b, z)).2 ∈ (Set.range (D (E (b, z)).1))ᶜ
      rw [hEf]
      exact hpre b z)
  exact {
    chart := chart
    move := fun b ↦ (sphereFibre E hEf b).subtype (hpre b)
    chart_fibre := fun b y ↦ by
      apply Subtype.ext
      exact Prod.ext (hEf b y.val) rfl
    move_reference := fun y ↦ Subtype.ext (congrArg Prod.snd (hEr y.val)) }

example {B : Type*} [TopologicalSpace B] {r : ℕ} (D : Fin r → OnePoint ℂ) (b₀ : B) :
    BranchConfigurationChart (fun _ : B ↦ D) b₀ :=
  ofAmbient (Homeomorph.refl _) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

end BranchConfigurationChart

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

/-- The all-ones reference of the powered slit.
Source: `marked_plumbing_basepoint` and the reference membership argument in
`marked_plumbing_slit_indices_aux`. -/
def markedPlumbingBaseReference (e : Fin 17 → ℕ) : ↥(Slit e) :=
  ⟨1, by
    constructor
    · change (fun j ↦ (1 : Fin 17 → ℂ) j ^ e j) ∈ marked_plumbing_neighborhood
      have hpowers : (fun j ↦ (1 : Fin 17 → ℂ) j ^ e j) = (1 : Fin 17 → ℂ) := by
        funext j
        change (1 : ℂ) ^ e j = 1
        exact one_pow (e j)
      rw [hpowers]
      exact marked_plumbing_basepoint.val.property
    · intro j
      change (0 : ℝ) < (1 : ℂ).re
      rw [Complex.one_re]
      exact zero_lt_one⟩

example (e : Fin 17 → ℕ) : (markedPlumbingBaseReference e).val = 1 := rfl

/-- Ordered punctures at the powered slit parameter.
Source: G34 v1.5, Lemma 8.2 and Appendix A, powered affine plumbing positions. -/
def markedPlumbingBaseBranches (e : Fin 17 → ℕ) (t : ↥(Slit e)) : Fin 20 → OnePoint ℂ :=
  marked_plumbing_branches (fun j ↦ t.val j ^ e j)

example (e : Fin 17 → ℕ) (t : ↥(Slit e)) :
    markedPlumbingBaseBranches e t = marked_plumbing_branches (fun j ↦ t.val j ^ e j) :=
  rfl

theorem markedPlumbingBaseBranches_injective (e : Fin 17 → ℕ) (t : ↥(Slit e)) :
    Function.Injective (markedPlumbingBaseBranches e t) :=
  marked_plumbing_distinct ⟨_, t.property.1⟩
    (fun j ↦ pow_ne_zero _ (fun hz ↦
      (lt_irrefl (0 : ℝ)) (by simpa only [hz, Complex.zero_re] using t.property.2 j)))

namespace BranchConfigurationChartDefs

set_option maxHeartbeats 400000 in
-- choice-def: The returned subtype records the ambient motion equations and infinity fixation.
def markedPlumbingBaseAmbientWithInfinity (e : Fin 17 → ℕ) :
    {E : (↥(Slit e) × OnePoint ℂ) ≃ₜ (↥(Slit e) × OnePoint ℂ) //
      (∀ t z, (E (t, z)).1 = t) ∧
      (∀ z, E (markedPlumbingBaseReference e, z) = (markedPlumbingBaseReference e, z)) ∧
      (∀ t, E (t, OnePoint.infty) = (t, OnePoint.infty)) ∧
      ∀ t j, E (t, markedPlumbingBaseBranches e (markedPlumbingBaseReference e) j) =
        (t, markedPlumbingBaseBranches e t j)} := by
  let b₀ := markedPlumbingBaseReference e
  let p (t : ↥(Slit e)) := markedPlumbingSlitPath e b₀.property t
  have hp : Continuous (fun z : ↥(Slit e) × unitInterval ↦ (p z.1 z.2).val) := by
    change Continuous (fun z : ↥(Slit e) × unitInterval ↦
      Path.segment (1 : Fin 17 → ℂ) z.1.val z.2)
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      continuous_const).add ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst))
  let P : C(↥(Slit e) × unitInterval, Fin 20 → ℂ) :=
    ⟨fun z j ↦ MarkedPlumbingAtlasDefs.plumbingPosition
      (fun i ↦ (p z.1 z.2).val i ^ e i) j.val (MarkedPlumbingAtlasDefs.plumbingChain j),
      continuous_pi fun j ↦ (MarkedPlumbingAtlasDefs.plumbingPosition_continuous j.val
        (MarkedPlumbingAtlasDefs.plumbingChain j)).comp
        (continuous_pi fun i ↦ ((continuous_apply i).comp hp).pow (e i))⟩
  have hbranch (t : ↥(Slit e)) (u : unitInterval) (j : Fin 20) :
      (P (t, u) j : OnePoint ℂ) = markedPlumbingBaseBranches e (p t u) j := rfl
  have H := finite_configuration_ambient_of_homotopy_fixing_infty b₀ P
    (fun t j ↦ OnePoint.coe_injective (by rw [hbranch t, hbranch b₀, (p t).source, (p b₀).source]))
    (markedPlumbingSlitPath_reference e b₀.property)
    (fun t u i j hij ↦ markedPlumbingBaseBranches_injective e (p t u)
      ((hbranch t u i).symm.trans ((congrArg (fun w : ℂ ↦ (w : OnePoint ℂ)) hij).trans
        (hbranch t u j))))
  refine ⟨H.choose, H.choose_spec.1, H.choose_spec.2.1, H.choose_spec.2.2.1, fun t j ↦ ?_⟩
  have h := H.choose_spec.2.2.2 t j
  rwa [hbranch b₀, hbranch t, (p b₀).source, (p t).target] at h

end BranchConfigurationChartDefs

set_option maxHeartbeats 400000 in
/-- The ambient map underlying the shared slit chart.
Source: `finite_configuration_ambient_of_homotopy` along `markedPlumbingSlitPath`. -/
-- choice-def: The slit chart and E3 assembly use the subtype's ambient motion equations directly.
def markedPlumbingBaseAmbient (e : Fin 17 → ℕ) :
    {E : (↥(Slit e) × OnePoint ℂ) ≃ₜ (↥(Slit e) × OnePoint ℂ) //
      (∀ t z, (E (t, z)).1 = t) ∧
      (∀ z, E (markedPlumbingBaseReference e, z) = (markedPlumbingBaseReference e, z)) ∧
      ∀ t j, E (t, markedPlumbingBaseBranches e (markedPlumbingBaseReference e) j) =
        (t, markedPlumbingBaseBranches e t j)} :=
  let E := BranchConfigurationChartDefs.markedPlumbingBaseAmbientWithInfinity e
  ⟨E.val, E.property.1, E.property.2.1, E.property.2.2.2⟩

set_option maxHeartbeats 400000 in
example :
    ∃ t : ↥(Slit (fun _ ↦ 1)), (∀ j, t.val j = 1 / 2) ∧
      let E := markedPlumbingBaseAmbient (fun _ ↦ 1)
      let F := BranchConfigurationChart.sphereFibre E.val E.property.1 t
      F ((17 : ℂ) : OnePoint ℂ) = ((93 / 8 : ℂ) : OnePoint ℂ) ∧
        F.symm ((93 / 8 : ℂ) : OnePoint ℂ) = ((17 : ℂ) : OnePoint ℂ) := by
  let e : Fin 17 → ℕ := fun _ ↦ 1
  let t : ↥(Slit e) := ⟨fun _ ↦ 1 / 2, by
    constructor
    · change (fun _ : Fin 17 ↦ (1 / 2 : ℂ) ^ 1) ∈ marked_plumbing_neighborhood
      apply Set.mem_iInter.mpr
      intro j
      change ‖(1 / 2 : ℂ) ^ 1‖ < (1001 / 1000 : ℝ)
      norm_num [norm_div, Complex.norm_ofNat]
    · intro j
      change 0 < (1 / 2 : ℂ).re
      norm_num [Complex.div_re, Complex.normSq]⟩
  refine ⟨t, fun _ ↦ rfl, ?_⟩
  let E := markedPlumbingBaseAmbient e
  let F := BranchConfigurationChart.sphereFibre E.val E.property.1 t
  have h₀ : markedPlumbingBaseBranches e (markedPlumbingBaseReference e) 17 =
      ((17 : ℂ) : OnePoint ℂ) := by
    change ((MarkedPlumbingAtlasDefs.plumbingPosition
      (fun _ ↦ (1 : ℂ) ^ 1) 17 [1, 12] : ℂ) : OnePoint ℂ) = _
    simp only [MarkedPlumbingAtlasDefs.plumbingPosition, pow_one, one_mul]
    congr 1
    ring
  have h₁ : markedPlumbingBaseBranches e t 17 = ((93 / 8 : ℂ) : OnePoint ℂ) := by
    change ((MarkedPlumbingAtlasDefs.plumbingPosition
      (fun _ ↦ (1 / 2 : ℂ) ^ 1) 17 [1, 12] : ℂ) : OnePoint ℂ) = _
    have h1 : MarkedPlumbingAtlasDefs.plumbingCenter 1 = (17 / 2 : ℂ) := by
      norm_num [MarkedPlumbingAtlasDefs.plumbingCenter,
        show MarkedPlumbingAtlasDefs.plumbingLeft 1 = 1 from rfl,
        show MarkedPlumbingAtlasDefs.plumbingRight 1 = 18 from rfl]
    have h12 : MarkedPlumbingAtlasDefs.plumbingCenter 12 = (25 / 2 : ℂ) := by
      norm_num [MarkedPlumbingAtlasDefs.plumbingCenter,
        show MarkedPlumbingAtlasDefs.plumbingLeft 12 = 9 from rfl,
        show MarkedPlumbingAtlasDefs.plumbingRight 12 = 18 from rfl]
    congr 1
    norm_num [MarkedPlumbingAtlasDefs.plumbingPosition, h1, h12]
  have h : F ((17 : ℂ) : OnePoint ℂ) = ((93 / 8 : ℂ) : OnePoint ℂ) := by
    rw [← h₀, ← h₁]
    exact congrArg Prod.snd (E.property.2.2 t 17)
  exact ⟨h, (congrArg F.symm h).symm.trans (F.symm_apply_apply _)⟩

/-- The cover-free slit chart, constructed by one ambient choice over the entire slit.
Source: `finite_configuration_ambient_of_homotopy` along `markedPlumbingSlitPath`. -/
def markedPlumbingBaseChart (e : Fin 17 → ℕ) :
    BranchConfigurationChart (markedPlumbingBaseBranches e) (markedPlumbingBaseReference e) :=
  let E := markedPlumbingBaseAmbient e
  BranchConfigurationChart.ofAmbient E.val E.property.1 E.property.2.1 E.property.2.2

namespace BranchConfigurationChartDefs

set_option maxHeartbeats 400000 in
/-- The cover-free slit chart, constructed by one ambient choice over the entire slit.
Source: `markedPlumbingBaseChart` and the infinity equation of its ambient motion. -/
def markedPlumbingBaseChartWithInfinity (e : Fin 17 → ℕ) :
    { T : BranchConfigurationChart (markedPlumbingBaseBranches e) (markedPlumbingBaseReference e) //
      ∀ t z, z.val = OnePoint.infty → (T.move t z).val = OnePoint.infty } := by
  refine ⟨markedPlumbingBaseChart e, fun t z hz ↦ ?_⟩
  change ((markedPlumbingBaseAmbientWithInfinity e).val (t, z.val)).2 = OnePoint.infty
  rw [hz, (markedPlumbingBaseAmbientWithInfinity e).property.2.2.1 t]

end BranchConfigurationChartDefs

/-- Every fibre map of the shared slit chart fixes infinity.
Source: `BranchConfigurationChartDefs.markedPlumbingBaseChartWithInfinity`. -/
theorem markedPlumbingBaseChart_move_infty (e : Fin 17 → ℕ)
    (t : ↥(Slit e)) (z : ↥(Set.range
      (markedPlumbingBaseBranches e (markedPlumbingBaseReference e)))ᶜ)
    (hz : z.val = OnePoint.infty) :
    ((markedPlumbingBaseChart e).move t z).val = OnePoint.infty :=
  (BranchConfigurationChartDefs.markedPlumbingBaseChartWithInfinity e).property t z hz

example (e : Fin 17 → ℕ)
    (y : ↥(Set.range (markedPlumbingBaseBranches e (markedPlumbingBaseReference e)))ᶜ) :
    (markedPlumbingBaseChart e).move (markedPlumbingBaseReference e) y = y :=
  (markedPlumbingBaseChart e).move_reference y

end HodgeLean.Foundations.Program.G34Native
