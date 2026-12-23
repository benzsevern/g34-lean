module

public import HodgeLean.Foundations.Program.G34Native.Assembly.TwoChartTopIsometry
public import HodgeLean.Foundations.Program.G34Native.Assembly.TwoChartTopTransversalChecks

/-! # Joint-witness test for the paper-chart amendment of the Φ binders

Checks of the chart condition (the paper's chart: planes transversal to `I_ℂ`, G34 v1.5 TeX l.494,
l.501, l.509). Nothing imports this file; `Top`, `TopSplit` and `PeriodMap` are not edited.

Three parts.

* **Where the binders clash** (`phi_frame_model_clash`, at Top's types). The frame binders
  (`hframe_compat_scalarExtension` with the monodromy binders behind it, `hperiod_compat_marking`,
  `hperiod_compat_vhs`), `hpol`, `filtration_eq`, `han`, and full rank of `d period` at one point
  of `SlitPatch ∩ germ` give `False`. No binder of the `ψ` family (`hψ`, `hψ_compat_graph`,
  `hψ_compat_origin`, `columns`, `hcolumns`, `hcolumns_zero`, `e`, `hcolumns_compat_motion`,
  `he_compat_chart`, `hderivative`) is a hypothesis. So no rewording of the `ψ` family alone
  has a joint witness with full rank: `hperiod_compat_vhs` (which reads `period u` as a graph
  over `Block₁`, whose image `L(Block₁) = I` is isotropic) has to change too.
* **The paper's chart at Top's types.** `paperGraph T = {(T y, y)}` (graphs over `Block₂` with
  values in `Block₁ = I`): every such plane is transversal to `Block₁`
  (`paperGraph_disjoint_inl`); every plane of dimension `4` transversal to `Block₁` is one
  (`exists_paperGraph_of_disjoint`), so the amended `hψ_compat_origin` assumes only
  `F₀ ∩ I_ℂ = 0` (TeX l.501); Top's `printedUntwist` acts on them by a translation, at every `u`,
  with no head and no transversality condition (`paperGraph_map_printedUntwist`); where the
  old graph coordinate is invertible, old and new charts agree (`graph_eq_paperGraph_symm`).
* **A joint witness at a model, two-period design** (`paper_chart_joint_witness`, with the
  concrete instance `paper_chart_joint_witness_unit` and the falsifier
  `old_frame_reading_at_unit`). The frame coordinates are those `hframe_compat_scalarExtension`
  imposes (`Block₁ = I`, isotropic; each monodromy logarithm `(a, b) ↦ (Q_j b, 0)`), the model
  coordinates are those of `filtration_eq` (a period matrix `Z` is the plane `{(x, Z x)}` for a
  form `|x|² − |y|²`), and the marking is an isometry between the two forms. A model period and
  a limit-chart period are related by equality of planes, not by a coordinate binder. At every
  point of the nilpotent orbit `limitPeriod = Y₀ + Σ ℓ_j Q_j` with `Im ℓ_j ≥ 0`: the model period
  lies in the period ball, the monodromy is isometric, square-zero and lands in `I`, the marked
  model plane equals the limit-chart plane, the untwisted limit-chart plane is the constant
  `paperGraph Y₀`, and `paperGraph Y₀` is transversal to `I`. -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program.G34Native

open MarkedReferencePrymEndpoint (boundaryAnchor index marked_reference_prym_based_match)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)

namespace G34PlaneAmendmentJointWitness

/-! ### The paper's chart: graphs over the second block -/

section PaperChart

variable {P Q : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]

/-- The paper-chart plane of `T : Q → P`: `{(T y, y)}`, a graph over the second factor with
values in the first. With `P = Block₁` (whose image is `I`) these are the planes transversal to
`I`, the chart of the tangent space `Hom(V/I, I)` (G34 v1.5 TeX l.509). -/
def paperGraph (T : Q →ₗ[ℂ] P) : Submodule ℂ (P × Q) :=
  LinearMap.range (T.prod LinearMap.id)

theorem mem_paperGraph (T : Q →ₗ[ℂ] P) (p : P × Q) : p ∈ paperGraph T ↔ p.1 = T p.2 := by
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro h
    refine ⟨p.2, Prod.ext ?_ rfl⟩
    exact h.symm

/-- Every paper-chart plane is transversal to the first block (`I`).
Source: definition of `paperGraph`; G34 v1.5 TeX l.501 (`F¹₀ ∩ I_ℂ = 0`), checked against
source. -/
theorem paperGraph_disjoint_inl (T : Q →ₗ[ℂ] P) :
    Disjoint (paperGraph T) (LinearMap.range (LinearMap.inl ℂ P Q)) := by
  rw [Submodule.disjoint_def]
  rintro ⟨a, b⟩ h1 ⟨x, hx⟩
  have hb : b = 0 := (congrArg Prod.snd hx).symm
  have ha : a = T b := (mem_paperGraph T (a, b)).1 h1
  rw [ha, hb, map_zero]
  rfl

/-- A shear `(a, b) ↦ (a − K b, b)` acts on paper-chart planes by the translation `T ↦ T − K`.
No invertibility is needed. Source: definition of `paperGraph`. -/
theorem paperGraph_map_shear (T K : Q →ₗ[ℂ] P) (g : P × Q →ₗ[ℂ] P × Q)
    (hg : ∀ a b, g (a, b) = (a - K b, b)) :
    (paperGraph T).map g = paperGraph (T - K) := by
  ext ⟨a, b⟩
  rw [Submodule.mem_map, mem_paperGraph]
  constructor
  · rintro ⟨⟨a', b'⟩, h1, h2⟩
    have h1' : a' = T b' := (mem_paperGraph T (a', b')).1 h1
    rw [hg] at h2
    have hb : b' = b := congrArg Prod.snd h2
    have ha : a' - K b' = a := congrArg Prod.fst h2
    change a = (T - K) b
    rw [← ha, h1', hb, LinearMap.sub_apply]
  · intro h
    change a = (T - K) b at h
    refine ⟨(T b, b), (mem_paperGraph T (T b, b)).2 rfl, ?_⟩
    rw [hg, h, LinearMap.sub_apply]

/-- Where the old graph coordinate is invertible, the old chart (graph over the first block)
and the paper chart agree: `graph T = paperGraph T⁻¹`. So the old binders imply the new ones
exactly where the old coordinate `ψ u` is an invertible matrix, i.e. where the old plane is
also transversal to the first block. Source: `LinearMap.mem_graph_iff`. -/
theorem graph_eq_paperGraph_symm (T : P ≃ₗ[ℂ] Q) :
    (T : P →ₗ[ℂ] Q).graph = paperGraph (T.symm : Q →ₗ[ℂ] P) := by
  ext ⟨a, b⟩
  rw [LinearMap.mem_graph_iff, mem_paperGraph]
  change b = T a ↔ a = T.symm b
  constructor
  · intro h
    rw [h, LinearEquiv.symm_apply_apply]
  · intro h
    rw [h, LinearEquiv.apply_symm_apply]

/-- A plane of the dimension of `Q`, transversal to the first block, is a paper-chart plane.
So the amended `hψ_compat_origin` (`paperGraph (ψ 0)` pulls back to the limit plane) assumes
only `F₀ ∩ I_ℂ = 0`, which is TeX l.501 (`hTate` in `PeriodMap.lean`).
Source: rank–nullity for the projection to `Q` (`LinearMap.injective_iff_surjective_of_finrank_eq_finrank`). -/
theorem exists_paperGraph_of_disjoint [FiniteDimensional ℂ Q] (S : Submodule ℂ (P × Q))
    [FiniteDimensional ℂ S]
    (hS : Disjoint S (LinearMap.range (LinearMap.inl ℂ P Q)))
    (hdim : Module.finrank ℂ S = Module.finrank ℂ Q) :
    ∃ T : Q →ₗ[ℂ] P, S = paperGraph T := by
  let π : S →ₗ[ℂ] Q := (LinearMap.snd ℂ P Q).comp S.subtype
  have hinj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨⟨a, b⟩, hab⟩ hk
    have hb : b = 0 := hk
    have hmem : ((a, b) : P × Q) ∈ LinearMap.range (LinearMap.inl ℂ P Q) :=
      ⟨a, by rw [hb]; rfl⟩
    have h0 := Submodule.disjoint_def.1 hS _ hab hmem
    exact Subtype.ext h0
  have hsurj : Function.Surjective π :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  let e : S ≃ₗ[ℂ] Q := LinearEquiv.ofBijective π ⟨hinj, hsurj⟩
  have he : ∀ y, ((e.symm y : S) : P × Q).2 = y := fun y ↦ e.apply_symm_apply y
  refine ⟨(LinearMap.fst ℂ P Q).comp (S.subtype.comp (e.symm : Q →ₗ[ℂ] S)), ?_⟩
  ext ⟨a, b⟩
  rw [mem_paperGraph]
  constructor
  · intro hab
    have hs : e.symm b = ⟨(a, b), hab⟩ := e.symm_apply_eq.2 rfl
    change a = ((e.symm b : S) : P × Q).1
    rw [hs]
  · intro h
    change a = ((e.symm b : S) : P × Q).1 at h
    have hpair : ((a, b) : P × Q) = ((e.symm b : S) : P × Q) := Prod.ext h (he b).symm
    rw [hpair]
    exact (e.symm b).property

end PaperChart

/-! ### Top's untwist in the paper's chart -/

local notation "Base" => (Fin 17 → ℂ)
local notation "Block" => (Fin 4 → ℂ)

/-- **Top's `printedUntwist` in the paper's chart.** At every `t` (no head condition), the
printed untwist carries `paperGraph T` to `paperGraph (T − K_t)`, `K_t = untwistShear 1 c t`:
the paper's `exp(−Σ z_j M_j)` acts on `Hom(V/I, I)` by a translation (TeX l.494, l.509). Compare
`G34TwoChartTopChecks.hψ_compat_graph_false_of_head_singular`, where the old chart needs the
head `1 − K_t · period u` invertible.
Source: `G34TwoChartTopChecks.printedUntwist_shear`, `paperGraph_map_shear`. -/
theorem paperGraph_map_printedUntwist (ε : ℤ) (c : Fin 17 → ℕ) (t : Base)
    (T : Block →ₗ[ℂ] Block) :
    (paperGraph T).map (MarkedFullSlitMarking.printedUntwist ε c t) =
      paperGraph (T - (G34TwoChartTopChecks.untwistShear ε c t : Block →ₗ[ℂ] Block)) :=
  paperGraph_map_shear T _ _ fun a b ↦ G34TwoChartTopChecks.printedUntwist_shear ε c t a b

/-! ### A joint witness at a model of the paper's objects -/

/-- The frame form in the frame coordinates `Block₁ × Block₂` that `hframe_compat_scalarExtension`
imposes: `Block₁` (the image `I` of the monodromy logarithms) is isotropic and is paired with
`Block₂ ≅ V/I`. -/
def frameForm (v w : Block × Block) : ℂ :=
  (star v.1 ⬝ᵥ w.2 + star v.2 ⬝ᵥ w.1) / 2

/-- The model form of `filtration_eq`'s chart on the `−1` eigenspace (up to the positive factor
`2/√3` of `retained_model_eigen_gram`): `|x|² − |y|²` on `inl × inr`. -/
def modelForm (v w : Block × Block) : ℂ :=
  star v.1 ⬝ᵥ w.1 - star v.2 ⬝ᵥ w.2

/-- The model plane of a period matrix `Z`: `{(x, Z x)}` (the graph over the definite block). -/
def modelGraph (Z : Matrix (Fin 4) (Fin 4) ℂ) : Submodule ℂ (Block × Block) :=
  LinearMap.range ((LinearMap.id : Block →ₗ[ℂ] Block).prod (Matrix.toLin' Z))

/-- The marking from model coordinates to frame coordinates: `(x, y) ↦ (x − y, x + y)`. -/
def cayleyFrame : Block × Block →ₗ[ℂ] Block × Block :=
  (LinearMap.fst ℂ Block Block - LinearMap.snd ℂ Block Block).prod
    (LinearMap.fst ℂ Block Block + LinearMap.snd ℂ Block Block)

/-- A monodromy logarithm in frame coordinates: `(a, b) ↦ (Q b, 0)`. -/
def nilMap (Q : Matrix (Fin 4) (Fin 4) ℂ) : Block × Block →ₗ[ℂ] Block × Block :=
  (LinearMap.inl ℂ Block Block).comp ((Matrix.toLin' Q).comp (LinearMap.snd ℂ Block Block))

/-- The chart change from the model chart to the paper chart, `Z ↦ (1 − Z)(1 + Z)⁻¹`. It is used
only inside the witness to compute the limit-chart point of a model point; no amended binder
mentions it (the binders relate the two periods by equality of planes). -/
def chartChange (Z : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 - Z) * (1 + Z)⁻¹

/-- The model period point of a paper-chart point `Y`: `(1 + Y)⁻¹ (1 − Y)`. -/
def periodPoint (Y : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 + Y)⁻¹ * (1 - Y)

/-- `Re ⟨y, Y y⟩ > 0` for `y ≠ 0`: the paper-chart points whose plane is definite. -/
def Accretive (Y : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ y : Block, y ≠ 0 → 0 < (star y ⬝ᵥ (Y *ᵥ y)).re

theorem re_star_dotProduct_comm (a b : Block) : (star a ⬝ᵥ b).re = (star b ⬝ᵥ a).re := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem re_star_dotProduct_self_nonneg (a : Block) : 0 ≤ (star a ⬝ᵥ a).re := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  nlinarith [sq_nonneg (a i).re, sq_nonneg (a i).im]

theorem im_star_dotProduct_self (a : Block) : (star a ⬝ᵥ a).im = 0 := by
  simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  ring

theorem re_star_dotProduct_self_pos (a : Block) (ha : a ≠ 0) : 0 < (star a ⬝ᵥ a).re := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · nlinarith [sq_nonneg (a k).re, sq_nonneg (a k).im]
  · have h := Complex.normSq_pos.2 hi
    rw [Complex.normSq_apply] at h
    nlinarith [h]

/-- **hpol, at the model.** The marking is an isometry from the model form to the frame form. -/
theorem cayleyFrame_isometry (v w : Block × Block) :
    frameForm (cayleyFrame v) (cayleyFrame w) = modelForm v w := by
  obtain ⟨x, y⟩ := v
  obtain ⟨x', y'⟩ := w
  simp only [frameForm, modelForm, cayleyFrame, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, star_sub, star_add,
    sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add]
  ring

/-- The first block is isotropic for the frame form (TeX l.497, (H2)). -/
theorem frameForm_inl (a a' : Block) : frameForm (a, 0) (a', 0) = 0 := by
  simp [frameForm]

/-- **hframe, at the model.** A monodromy logarithm `(a, b) ↦ (Q b, 0)` with `Q` skew-Hermitian:
the monodromy `1 − N` preserves the frame form (flatness), `N` is square-zero against every
other logarithm (H1) and its range lies in the first block `I` (H2). -/
theorem nilMap_laws (Q Q' : Matrix (Fin 4) (Fin 4) ℂ) (hQ : Qᴴ = -Q) :
    (∀ v w, frameForm ((1 - nilMap Q) v) ((1 - nilMap Q) w) =
      frameForm v w) ∧
    nilMap Q ∘ₗ nilMap Q' = 0 ∧
    LinearMap.range (nilMap Q) ≤ LinearMap.range (LinearMap.inl ℂ Block Block) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩
    have hskew : star (Q *ᵥ b) ⬝ᵥ b' = -(star b ⬝ᵥ (Q *ᵥ b')) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hQ, Matrix.neg_mulVec,
        dotProduct_neg]
    simp only [frameForm, nilMap, LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply,
      LinearMap.snd_apply, LinearMap.inl_apply, Matrix.toLin'_apply, Prod.mk_sub_mk, sub_zero,
      star_sub, sub_dotProduct, dotProduct_sub, hskew]
    ring
  · ext ⟨a, b⟩ <;> simp [nilMap]
  · rintro _ ⟨v, rfl⟩
    exact ⟨Q *ᵥ v.2, by simp [nilMap]⟩

/-- The marked model plane of a period matrix `Z` with `1 + Z` invertible is a paper-chart plane,
the plane of `chartChange Z`. Every model plane in the period ball qualifies, so the limit chart
covers the whole period domain. -/
theorem modelGraph_map_cayleyFrame (Z : Matrix (Fin 4) (Fin 4) ℂ) (hZ : IsUnit (1 + Z).det) :
    (modelGraph Z).map cayleyFrame = paperGraph (Matrix.toLin' (chartChange Z)) := by
  have hc : chartChange Z * (1 + Z) = 1 - Z := Matrix.nonsing_inv_mul_cancel_right _ _ hZ
  ext ⟨a, b⟩
  rw [Submodule.mem_map, mem_paperGraph]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, h⟩
    have hb : (x + Z *ᵥ x) = b := congrArg Prod.snd h
    have ha : (x - Z *ᵥ x) = a := congrArg Prod.fst h
    change a = chartChange Z *ᵥ b
    rw [← ha, ← hb]
    have : (1 + Z) *ᵥ x = x + Z *ᵥ x := by rw [Matrix.add_mulVec, Matrix.one_mulVec]
    rw [← this, Matrix.mulVec_mulVec, hc, Matrix.sub_mulVec, Matrix.one_mulVec]
  · intro h
    change a = chartChange Z *ᵥ b at h
    have hsurj : Function.Surjective (1 + Z).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hZ)
    obtain ⟨x, hx⟩ := hsurj b
    refine ⟨(x, Z *ᵥ x), ⟨x, rfl⟩, ?_⟩
    have hxb : x + Z *ᵥ x = b := by rw [← hx, Matrix.add_mulVec, Matrix.one_mulVec]
    refine Prod.ext ?_ hxb
    change x - Z *ᵥ x = a
    rw [h, ← hx, Matrix.mulVec_mulVec, hc, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- The period point of an accretive paper-chart point: `1 + Y` is invertible, `1 + Z` is
invertible for `Z = periodPoint Y`, and `chartChange Z = Y`. -/
theorem periodPoint_laws (Y : Matrix (Fin 4) (Fin 4) ℂ) (hY : Accretive Y) :
    IsUnit (1 + Y).det ∧ IsUnit (1 + periodPoint Y).det ∧
      chartChange (periodPoint Y) = Y := by
  have h1 : IsUnit (1 + Y).det := by
    refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hYw : Y *ᵥ w = -w := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec] at hw0
      exact eq_neg_of_add_eq_zero_right hw0
    have hpos := hY w hw
    rw [hYw, dotProduct_neg, Complex.neg_re] at hpos
    linarith [re_star_dotProduct_self_nonneg w]
  set Z := periodPoint Y with hZdef
  have hYZ : (1 + Y) * Z = 1 - Y := Matrix.mul_nonsing_inv_cancel_left _ _ h1
  have hprod : (1 + Y) * (1 + Z) = 2 := by
    have e1 : (1 + Y) * (1 + Z) = (1 + Y) + (1 + Y) * Z := by
      rw [Matrix.mul_add, Matrix.mul_one]
    rw [e1, hYZ]
    abel_nf
    norm_num
  have h2 : IsUnit (1 + Z).det := by
    refine Matrix.isUnit_det_of_left_inverse (B := (1 / 2 : ℂ) • (1 + Y)) ?_
    rw [Matrix.smul_mul, hprod,
      show (2 : Matrix (Fin 4) (Fin 4) ℂ) = 1 + 1 from one_add_one_eq_two.symm, smul_add,
      ← add_smul]
    norm_num
  refine ⟨h1, h2, ?_⟩
  have hY1 : Y * (1 + Z) = 1 - Z := by
    have hZY : Z + Y * Z = 1 - Y := by
      rw [← hYZ, Matrix.add_mul, Matrix.one_mul]
    calc Y * (1 + Z) = Y + Y * Z := by rw [Matrix.mul_add, Matrix.mul_one]
      _ = 1 - Z := by rw [eq_sub_of_add_eq' hZY]; abel
  calc chartChange Z = Y * (1 + Z) * (1 + Z)⁻¹ := by rw [chartChange, hY1]
    _ = Y := Matrix.mul_nonsing_inv_cancel_right _ _ h2

/-- The model plane of the period point of an accretive `Y` is definite for the model form:
`Z` lies in the period ball. -/
theorem periodPoint_definite (Y : Matrix (Fin 4) (Fin 4) ℂ) (hY : Accretive Y) (x : Block)
    (hx : x ≠ 0) :
    0 < (modelForm (x, periodPoint Y *ᵥ x) (x, periodPoint Y *ᵥ x)).re := by
  obtain ⟨-, h2, h3⟩ := periodPoint_laws Y hY
  set Z := periodPoint Y
  have hmem : cayleyFrame (x, Z *ᵥ x) ∈ paperGraph (Matrix.toLin' (chartChange Z)) := by
    rw [← modelGraph_map_cayleyFrame Z h2]
    exact Submodule.mem_map_of_mem ⟨x, rfl⟩
  rw [mem_paperGraph, h3] at hmem
  set w := (cayleyFrame (x, Z *ᵥ x)).2 with hwdef
  have hw : w = (1 + Z) *ᵥ x := by
    rw [hwdef, Matrix.add_mulVec, Matrix.one_mulVec]
    rfl
  have hw0 : w ≠ 0 := by
    intro h0
    have hinj : Function.Injective (1 + Z).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h2)
    exact hx (hinj (by rw [← hw, h0, Matrix.mulVec_zero]))
  rw [← cayleyFrame_isometry]
  have hpair : cayleyFrame (x, Z *ᵥ x) = (Y *ᵥ w, w) :=
    Prod.ext (by rw [hmem]; rfl) rfl
  rw [hpair, frameForm, Complex.div_re, Complex.add_re, re_star_dotProduct_comm (Y *ᵥ w) w]
  have hpos := hY w hw0
  norm_num
  positivity

/-- **The joint witness, at a model of the paper's objects, in the two-period design.** Data: a
base point `Y₀` of the paper chart with definite plane, monodromy logarithms `(a, b) ↦ (Q_j b, 0)`
with `Q_j` skew-Hermitian and `−i Q_j` positive semidefinite (H1–H3, TeX l.497), and coordinates
`ℓ_j` with `Im ℓ_j ≥ 0` (the polydisc: `ℓ_j = log u_j / 2πi`, `|u_j| ≤ 1`). Put
`limitPeriod := Y₀ + Σ ℓ_j Q_j` (the nilpotent orbit in the limit chart, TeX l.494),
`period := periodPoint limitPeriod` (the model period) and `ψ := Y₀`. All of the following hold
together:
1. `mapsTo`/`filtration_eq` (model side): the model plane of `period` is definite (period ball);
2. `hpol`: the marking `cayleyFrame` is an isometry from the model form to the frame form;
3. `hframe_compat_scalarExtension` and the monodromy laws: each `1 − N_j` preserves the frame
   form, `N_j N_k = 0`, `range N_j ≤ I`;
4. `I` (the first block) is isotropic;
5. The pthe marked model plane of `period` is the limit-chart plane
   `paperGraph limitPeriod` (the same point of the period domain);
6. amended `hperiod_compat_vhs` (limit side): the untwist `1 − Σ ℓ_j N_j` of the limit-chart plane
   is the untwist of the actual (marked model) plane;
7. amended `hψ_compat_graph`: `paperGraph ψ` is the untwisted limit-chart plane;
8. amended `hψ_compat_origin`: `paperGraph ψ` is transversal to `I` (`F₀ ∩ I_ℂ = 0`).
Source: G34 v1.5 TeX l.494 (nilpotent orbit, `ψ` with values in the compact dual), l.497 (H1–H3),
l.501 (`V_ℂ = I_ℂ ⊕ F¹₀`), l.509 (tangent space `Hom(V/I, I)`), checked against source. -/
theorem paper_chart_joint_witness (Y₀ : Matrix (Fin 4) (Fin 4) ℂ) (hY₀ : Accretive Y₀)
    (Q : Fin 17 → Matrix (Fin 4) (Fin 4) ℂ) (hskew : ∀ j, (Q j)ᴴ = -(Q j))
    (hsemi : ∀ j (y : Block), (star y ⬝ᵥ (Q j *ᵥ y)).re = 0 ∧ (star y ⬝ᵥ (Q j *ᵥ y)).im ≤ 0)
    (ℓ : Fin 17 → ℂ) (hℓ : ∀ j, 0 ≤ (ℓ j).im) :
    let limitPeriod := Y₀ + ∑ j, ℓ j • Q j
    let period := periodPoint limitPeriod
    let untwist : Block × Block →ₗ[ℂ] Block × Block := 1 - ∑ j, ℓ j • nilMap (Q j)
    (∀ x : Block, x ≠ 0 → 0 < (modelForm (x, period *ᵥ x) (x, period *ᵥ x)).re) ∧
      (∀ v w, frameForm (cayleyFrame v) (cayleyFrame w) = modelForm v w) ∧
      (∀ j, (∀ v w, frameForm ((1 - nilMap (Q j)) v)
          ((1 - nilMap (Q j)) w) = frameForm v w) ∧
        (∀ k, nilMap (Q j) ∘ₗ nilMap (Q k) = 0) ∧
        LinearMap.range (nilMap (Q j)) ≤ LinearMap.range (LinearMap.inl ℂ Block Block)) ∧
      (∀ a a' : Block, frameForm (a, 0) (a', 0) = 0) ∧
      (modelGraph period).map cayleyFrame = paperGraph (Matrix.toLin' limitPeriod) ∧
      (paperGraph (Matrix.toLin' limitPeriod)).map untwist =
        ((modelGraph period).map cayleyFrame).map untwist ∧
      paperGraph (Matrix.toLin' Y₀) = (paperGraph (Matrix.toLin' limitPeriod)).map untwist ∧
      Disjoint (paperGraph (Matrix.toLin' Y₀)) (LinearMap.range (LinearMap.inl ℂ Block Block)) := by
  intro Y Z untwist
  have hacc : Accretive Y := by
    intro y hy
    have hsum : (star y ⬝ᵥ (Y *ᵥ y)).re =
        (star y ⬝ᵥ (Y₀ *ᵥ y)).re + ∑ j, (ℓ j * (star y ⬝ᵥ (Q j *ᵥ y))).re := by
      simp only [Y, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_sum, dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.re_sum]
    have hterm : ∀ j, 0 ≤ (ℓ j * (star y ⬝ᵥ (Q j *ᵥ y))).re := by
      intro j
      rw [Complex.mul_re, (hsemi j y).1, mul_zero, zero_sub]
      nlinarith [hℓ j, (hsemi j y).2]
    rw [hsum]
    exact add_pos_of_pos_of_nonneg (hY₀ y hy) (Finset.sum_nonneg fun j _ ↦ hterm j)
  obtain ⟨-, h2, h3⟩ := periodPoint_laws Y hacc
  have hplane : (modelGraph Z).map cayleyFrame = paperGraph (Matrix.toLin' Y) := by
    rw [modelGraph_map_cayleyFrame Z h2]
    exact congrArg (fun A ↦ paperGraph (Matrix.toLin' A)) h3
  have huntwist : (paperGraph (Matrix.toLin' Y)).map untwist = paperGraph (Matrix.toLin' Y₀) := by
    have hK : Matrix.toLin' Y - Matrix.toLin' (∑ j, ℓ j • Q j) = Matrix.toLin' Y₀ := by
      rw [← map_sub]
      simp [Y]
    rw [← hK]
    refine paperGraph_map_shear _ _ _ fun a b ↦ ?_
    simp only [untwist, LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, nilMap, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.inl_apply, map_sum, map_smul, Matrix.toLin'_apply]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, Matrix.sum_mulVec, Matrix.smul_mulVec]
    · simp [Prod.snd_sum]
  refine ⟨periodPoint_definite Y hacc, cayleyFrame_isometry,
    fun j ↦ ⟨(nilMap_laws (Q j) (Q j) (hskew j)).1,
      fun k ↦ (nilMap_laws (Q j) (Q k) (hskew j)).2.1, (nilMap_laws (Q j) (Q j) (hskew j)).2.2⟩,
    frameForm_inl, hplane, by rw [hplane], huntwist.symm, paperGraph_disjoint_inl _⟩

/-- The concrete instance: `Y₀ = 1`, `Q_j = −i · 1` for all `j`, at every `ℓ` with `Im ℓ_j ≥ 0`: the
model period is in the period ball, the plane equality holds, and the untwisted limit-chart plane is
`paperGraph 1`. -/
theorem paper_chart_joint_witness_unit (ℓ : Fin 17 → ℂ) (hℓ : ∀ j, 0 ≤ (ℓ j).im) :
    let limitPeriod := (1 : Matrix (Fin 4) (Fin 4) ℂ) +
      ∑ j, ℓ j • (-Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    (∀ x : Block, x ≠ 0 → 0 < (modelForm (x, periodPoint limitPeriod *ᵥ x)
        (x, periodPoint limitPeriod *ᵥ x)).re) ∧
      (modelGraph (periodPoint limitPeriod)).map cayleyFrame =
        paperGraph (Matrix.toLin' limitPeriod) ∧
      paperGraph (Matrix.toLin' (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
        (paperGraph (Matrix.toLin' limitPeriod)).map
          (1 - ∑ j, ℓ j • nilMap ((-Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) := by
  have hY₀ : Accretive (1 : Matrix (Fin 4) (Fin 4) ℂ) := fun y hy ↦ by
    rw [Matrix.one_mulVec]
    exact re_star_dotProduct_self_pos y hy
  have hskew : ∀ _ : Fin 17, ((-Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ))ᴴ =
      -((-Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := fun _ ↦ by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp [Complex.star_def, Complex.conj_I]
  have hsemi : ∀ (_ : Fin 17) (y : Block),
      (star y ⬝ᵥ (((-Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ y)).re = 0 ∧
      (star y ⬝ᵥ (((-Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ y)).im ≤ 0 := by
    intro _ y
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.mul_im, im_star_dotProduct_self]
    refine ⟨by simp, ?_⟩
    simp only [Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im, mul_zero, zero_mul,
      add_zero, neg_zero]
    linarith [re_star_dotProduct_self_nonneg y]
  intro Y
  obtain ⟨h1, -, -, -, h5, -, h7, -⟩ := paper_chart_joint_witness 1 hY₀
    (fun _ ↦ (-Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) hskew hsemi ℓ hℓ
  exact ⟨h1, h5, h7⟩

/-- **Falsifier: the old frame reading at the model.** At the base point `Y = 1` the period
point is `Z = 0`. The old binder reads `period` as a graph over the first block in the frame
chart; at `Z = 0` that plane is the first block `I` itself, which is isotropic, so it is not the
marked (definite) plane `{(x, x)}` of the period. The old reading takes the wrong value here. -/
theorem old_frame_reading_at_unit :
    periodPoint 1 = 0 ∧
      modelGraph 0 = LinearMap.range (LinearMap.inl ℂ Block Block) ∧
      (modelGraph 0).map cayleyFrame ≠ modelGraph 0 := by
  have hZ : periodPoint (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
    simp [periodPoint]
  have hG : modelGraph 0 = LinearMap.range (LinearMap.inl ℂ Block Block) := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [← hx]
      simp
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [← hx]
      simp
  refine ⟨hZ, hG, fun h ↦ ?_⟩
  let e : Block := Pi.single 0 1
  have hmem : cayleyFrame (e, 0) ∈ (modelGraph 0).map cayleyFrame :=
    Submodule.mem_map_of_mem ⟨e, by simp⟩
  rw [h, hG] at hmem
  obtain ⟨x, hx⟩ := hmem
  have h2 : (0 : Block) = e + 0 := congrArg Prod.snd hx
  have h3 := congrFun h2 0
  simp [e] at h3

/-! ### Where the binders clash, at Top's types -/

local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "W" => retainedSmoothingW
local notation "V" => (marked_smoothing_domain W : Set Base)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
local notation "H" => MarkedFullBasePrymTransport.periods
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
  (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering
set_option hygiene false in
local notation "hr" => slitPin.radius_eq
set_option hygiene false in
local notation "href" => slitPin.anchor_eq
set_option quotPrecheck false in
local notation "loop(" j ")" => Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (D).reference) j)
set_option quotPrecheck false in
local notation "T(" j ")" => (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap
local notation "root" => hp_embed QuadraticAlgebra.omega
set_option quotPrecheck false in
local notation "E" => (marked_diagonal_operator D).eigenspace root
local notation "c" => (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder)
local notation "M(" j ")" => g34b_Mlog hp_embed 1 c j
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "nrm" => weil_period_normalization 3 1

open G34TwoChart G34TwoChartTop

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Where the binders clash.** The frame binders (`hframe_compat_scalarExtension` and the
monodromy binders behind it, `hperiod_compat_marking`, `hperiod_compat_vhs`, text of
`Assembly/Top.lean:351-354,366-391`), `hpol`, `filtration_eq`, `han` and full rank of `d period` at
one point `t₀ ∈ SlitPatch ∩ germ` give `False`. No binder of the `ψ` family is a hypothesis, so no
rewording of `hψ_compat_graph`, `he_compat_chart`, `hψ_compat_origin`, `hderivative`, `columns`,
`hcolumns_zero` or `hcolumns_compat_motion` alone yields binders with a joint witness of full rank.
The full rank is what the amended binders must still deliver to
`boundary_record_on_positive_slit_normal_form` (TeX l.517). The argument takes the rank as a
hypothesis. Source: `top_phi_binders_scalar_isometric`, `top_monodromy_image_isotropic`,
`top_Psi_isometry`, `top_Psi_conj`, `model_inl_hermitian`.
-/
theorem phi_frame_model_clash
    (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)))
    (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark)
    (period : Base → Period) (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base)
    (han : AnalyticOnNhd ℂ period (V ∩ (germ : Set Base)))
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb))
    (hperiod_compat_vhs : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb)) →
      (LinearMap.range (G34RetainedPeriodPin.frame period 1 c u).toLinearMap).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ E)
    (t₀ : Base) (ht₀ : t₀ ∈ V ∩ (germ : Set Base))
    (hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ period t₀ : Base →ₗ[ℂ] Period)) =
      Module.finrank ℂ Period) :
    False := by
  classical
  obtain ⟨ρ, hiso, μ, hμ, hfin⟩ := top_phi_binders_scalar_isometric slitPin curvePin appendixPin
    winding hWinding hdual hperiod hframe_compat_scalarExtension seed mark hpol period
    filtration_eq positiveMark principalPath germ han hscale hperiod_compat_marking
    hperiod_compat_vhs t₀ ht₀ hrank
  let z : Ambient := Sum.elim 0 (Pi.single 0 1)
  let x : Block := fun i ↦ Matrix.toLin' M(0) z (Sum.inl i)
  have hrz : ∀ i, Matrix.toLin' M(0) z (Sum.inr i) = 0 := by
    intro i
    simp [z, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, g34b_Mlog, g34b_N,
      Fintype.sum_sum_type]
  have hx0 : x 0 ≠ 0 := by
    have hX : g34b_X 0 0 0 = 2 := by simp [g34b_X]
    simp [x, z, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, g34b_Mlog, g34b_N,
      Fintype.sum_sum_type, Pi.single_apply, hX, markedRootPlumbingCenterOrder]
  have hchart : (marked_root_limit_chart true).symm (x, 0) = Matrix.toLin' M(0) z := by
    funext k
    cases k with
    | inl i => rfl
    | inr i => exact (hrz i).symm
  let a : ℂ ⊗[ℤ] Λ := ∑ i, x i • weil_period_eigen nrm (-1) (Sum.inl i)
  have hΨ : ((weil_period_homologyEquiv 3 1 (by norm_num) seed).trans
      (LinearEquiv.baseChange ℚ ℂ _ _ ρ)).symm
      (appendixPin.leftEmbed (Matrix.toLin' M(0) z)) = μ • a := by
    have h1 := hfin x 0
    rw [hchart, smul_zero] at h1
    have h2 : eigenCoords (μ • a) = ((μ • x, 0), (0, 0)) := by
      rw [map_smul, eigenCoords_inl]
      simp
    refine sub_eq_zero.1 (eigenCoords_eq_zero ?_)
    rw [map_sub, h1, h2, sub_self]
  let L' : Ambient →ₗ[ℂ] ℂ ⊗[ℚ] (D).variation.L.fiber ref := appendixPin.leftEmbed
  have hLw : L' (Matrix.toLin' M(0) z) =
      ((weil_period_homologyEquiv 3 1 (by norm_num) seed).trans
        (LinearEquiv.baseChange ℚ ℂ _ _ ρ)) (μ • a) :=
    (LinearEquiv.symm_apply_eq _).1 hΨ
  have hRational := g34_phi_reference_rational_return slitPin curvePin appendixPin winding
    hWinding hdual hperiod
  have hL : L' (Matrix.toLin' M(0) z) = (T(0) - 1).baseChange ℂ (-(L' z)) := by
    have h : (T(0)).baseChange ℂ (L' z) = L' (z - Matrix.toLin' M(0) z) :=
      LinearMap.congr_fun (hframe_compat_scalarExtension 0 (hRational 0)) z
    have hsub : (T(0) - 1).baseChange ℂ (-(L' z)) = (T(0)).baseChange ℂ (-(L' z)) - -(L' z) := by
      rw [LinearMap.baseChange_sub, LinearMap.baseChange_one]
      rfl
    rw [hsub, map_neg, h, map_sub]
    abel
  have hconj : HodgeBlocks.sigmaQ ((D).variation.L.fiber ref) (L' (Matrix.toLin' M(0) z)) =
      (T(0) - 1).baseChange ℂ (HodgeBlocks.sigmaQ ((D).variation.L.fiber ref) (-(L' z))) := by
    rw [hL]
    exact sigmaQ_baseChange _ _
  have hiso0 : ((D).variation.Q ref).baseChange ℂ (L' (Matrix.toLin' M(0) z))
      (HodgeBlocks.sigmaQ ((D).variation.L.fiber ref) (L' (Matrix.toLin' M(0) z))) = 0 := by
    rw [hconj, hL]
    exact top_monodromy_image_isotropic slitPin curvePin appendixPin winding hWinding hdual
      hperiod hframe_compat_scalarExtension 0 _ _
  rw [hLw, top_Psi_conj, top_Psi_isometry slitPin seed ρ hiso, b2_conj_smul] at hiso0
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hiso0
  have hherm := model_inl_hermitian x
  have hS : (∑ i, x i * (starRingEnd ℂ) (x i)) ≠ 0 := by
    simp only [Complex.mul_conj]
    rw [← Complex.ofReal_sum]
    refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
    exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _)
      ⟨0, Finset.mem_univ _, Complex.normSq_pos.2 hx0⟩
  have hg := retained_model_eigen_gram_inl.2
  have hμ' : (starRingEnd ℂ) μ ≠ 0 := by simpa using hμ
  have key : μ * (starRingEnd ℂ) μ * ((2 / (Real.sqrt 3 : ℂ)) *
      ∑ i, x i * (starRingEnd ℂ) (x i)) = 0 := by
    rw [← hherm]
    linear_combination Complex.I * hiso0
  exact mul_ne_zero (mul_ne_zero hμ hμ') (mul_ne_zero hg hS) key

#print axioms paperGraph_disjoint_inl
#print axioms paperGraph_map_shear
#print axioms graph_eq_paperGraph_symm
#print axioms exists_paperGraph_of_disjoint
#print axioms paperGraph_map_printedUntwist
#print axioms cayleyFrame_isometry
#print axioms nilMap_laws
#print axioms modelGraph_map_cayleyFrame
#print axioms periodPoint_laws
#print axioms periodPoint_definite
#print axioms paper_chart_joint_witness
#print axioms paper_chart_joint_witness_unit
#print axioms old_frame_reading_at_unit
#print axioms phi_frame_model_clash

end G34PlaneAmendmentJointWitness

end HodgeLean.Foundations.Program.G34Native
