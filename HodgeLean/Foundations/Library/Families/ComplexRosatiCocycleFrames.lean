module

public import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleUnit
public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneAtlas
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyFrames
public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalFrameStalk
public import HodgeLean.Foundations.AnalyticDivisorAlgebraic2
public import HodgeLean.Foundations.Program.TorusAlgebraizationB52Hermitian

/-! # Local frames of an analytified invertible module in cocycle coordinates

Tools for the step R4(a):
* `exists_frame`: an analytified invertible module has a frame near every point (main's
  `AnalyticPullback.analytifiedLine`), with frame sections `frameSection` and the coordinate formula
  `sections_eq_mul_frame` (the coordinates of a section are its frame coefficient times the
  coordinates of the frame);
* `factor_cocycle`: a holomorphic factor for which an invertible module has cocycle coordinates
  satisfies the cocycle identity (identity theorem on the cover);
* `exists_local_section_ne_zero`: a holomorphic nowhere-zero cocycle factor has, near every point
  of the cover, a cocycle section that does not vanish there (one lattice translate of a small ball);
* `frame_coordinate_ne_zero`: hence the coordinates of a frame vanish nowhere;
* `exists_ratio_of_hasCocycleCoordinates`: two coordinate systems of one invertible module differ by
  an entire nowhere-zero function, the frame ratio glued over the frames.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Filter Topology
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The algebraic line of an invertible module: the module with the local trivializations of
`Scheme.Modules.IsInvertible`, read through `Scheme.Modules.restrictFunctorIsoPullback`. Source:
Stacks Project, Tag 01CR (invertible modules are locally free of rank one), citation not checked
against the text. -/
def lineOfInvertible {M : X.left.Modules} (hM : Scheme.Modules.IsInvertible M) :
    HodgeLean.Foundations.Curves.Picard.LineBundles.Line X.left :=
  ⟨M, fun x ↦ by
    obtain ⟨U, hx, ⟨i⟩⟩ := hM.exists_trivialization x
    exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app M ≪≫ i⟩⟩⟩

/-- An analytified invertible module has a frame near every point. Source: Serre, *Géométrie
algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956), §2 (the analytification of a
locally free sheaf is locally free), citation not checked against the text; main's
`AnalyticPullback.analytifiedLine`. -/
theorem exists_frame {M : X.left.Modules} (hM : Scheme.Modules.IsInvertible M)
    (x : ComplexPoint X) :
    ∃ U : Opens (ComplexPoint X), x ∈ U ∧
      Nonempty (((analytifyModules X).obj M).over U ≅
        SheafOfModules.unit ((analyticRing X).over U)) :=
  (StageTwo.AnalyticPullback.analytifiedLine X (lineOfInvertible hM)).trivial x

variable {M : X.left.Modules} {U : Opens (ComplexPoint X)}

/-- The frame coefficient of a section on `V ≤ U`, as a holomorphic function on `V`.
Source: definition of `localSheafFrameCoordinate`. -/
def frameCoeff
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (V : Opens (ComplexPoint X)) (hV : V ≤ U) (s : ((analytifyModules X).obj M).val.obj (op V)) :
    (analyticRing X).obj.obj (op V) :=
  localSheafFrameCoordinate fr V hV s

/-- The frame coefficient is injective.
Source: `localSheafFrameCoordinate` is a linear equivalence. -/
theorem frameCoeff_injective
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (V : Opens (ComplexPoint X)) (hV : V ≤ U) : Function.Injective (frameCoeff fr V hV) :=
  (localSheafFrameCoordinate fr V hV).injective

/-- The frame coefficient is linear over the holomorphic functions.
Source: `LinearEquiv.map_smul`. -/
theorem frameCoeff_smul
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (V : Opens (ComplexPoint X)) (hV : V ≤ U) (g : (analyticRing X).obj.obj (op V))
    (s : ((analytifyModules X).obj M).val.obj (op V)) :
    frameCoeff fr V hV (g • s) = g * frameCoeff fr V hV s :=
  (localSheafFrameCoordinate fr V hV).map_smul g s

/-- The frame coefficient of zero is zero.
Source: `LinearEquiv.map_zero`. -/
theorem frameCoeff_zero
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (V : Opens (ComplexPoint X)) (hV : V ≤ U) : frameCoeff fr V hV 0 = 0 :=
  (localSheafFrameCoordinate fr V hV).map_zero

/-- The frame coefficient commutes with restriction.
Source: `localSheafFrameCoordinate_restrict`. -/
theorem frameCoeff_restrict
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    {V W : Opens (ComplexPoint X)} (hV : V ≤ U) (hWV : W ≤ V)
    (s : ((analytifyModules X).obj M).val.obj (op V)) :
    frameCoeff fr W (hWV.trans hV) (((analytifyModules X).obj M).val.map (homOfLE hWV).op s) =
      ((analyticRing X).obj.map (homOfLE hWV).op).hom (frameCoeff fr V hV s) :=
  localSheafFrameCoordinate_restrict fr V W hV (hWV.trans hV) hWV s

/-- The section of a frame on an open `V ≤ U`: the preimage of `1` under the frame coordinate.
Source: definition of `localSheafFrameCoordinate`. -/
def frameSection
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (V : Opens (ComplexPoint X)) (hV : V ≤ U) : ((analytifyModules X).obj M).val.obj (op V) :=
  (localSheafFrameCoordinate fr V hV).symm (1 : (analyticRing X).obj.obj (op V))

/-- The frame coefficient of the frame section is one.
Source: `LinearEquiv.apply_symm_apply`. -/
theorem frameCoeff_frameSection
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (V : Opens (ComplexPoint X)) (hV : V ≤ U) : frameCoeff fr V hV (frameSection fr V hV) = 1 :=
  (localSheafFrameCoordinate fr V hV).apply_symm_apply _

/-- Every section on `V ≤ U` is its frame coefficient times the frame section.
Source: `frameCoeff_smul`, `frameCoeff_frameSection`. -/
theorem eq_smul_frameSection
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (V : Opens (ComplexPoint X)) (hV : V ≤ U) (s : ((analytifyModules X).obj M).val.obj (op V)) :
    s = frameCoeff fr V hV s • frameSection fr V hV := by
  apply frameCoeff_injective fr V hV
  rw [frameCoeff_smul, frameCoeff_frameSection, mul_one]

/-- The frame section restricts to the frame section.
Source: `frameCoeff_restrict`. -/
theorem frameSection_restrict
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    {V W : Opens (ComplexPoint X)} (hV : V ≤ U) (hWV : W ≤ V) :
    ((analytifyModules X).obj M).val.map (homOfLE hWV).op (frameSection fr V hV) =
      frameSection fr W (hWV.trans hV) := by
  apply frameCoeff_injective fr W (hWV.trans hV)
  rw [frameCoeff_restrict fr hV hWV, frameCoeff_frameSection fr V hV,
    frameCoeff_frameSection fr W (hWV.trans hV), map_one]

/-- **Coordinate formula.** The coordinates of a section on `V ≤ U` are its frame coefficient,
read through the cover, times the coordinates of the frame section on `U`.
Source: fields `smul` and `restrict` of `HasCocycleCoordinates`; `eq_smul_frameSection`. -/
theorem sections_eq_mul_frame {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (c : HasCocycleCoordinates X M u e)
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    {V : Opens (ComplexPoint X)} (hV : V ≤ U) (s : ((analytifyModules X).obj M).val.obj (op V))
    (z : u.domain 0 V) :
    (c.sections V s).val z =
      ComplexRosatiCocycleUnit.unitValue u (frameCoeff fr V hV s) z *
        (c.sections U (frameSection fr U le_rfl)).val ⟨z.val, hV z.2⟩ := by
  have h1 : (c.sections V s).val z =
      (c.sections V (frameCoeff fr V hV s • frameSection fr V hV)).val z :=
    congrArg (fun t ↦ (c.sections V t).val z) (eq_smul_frameSection fr V hV s)
  rw [h1, c.smul V _ _ z]
  congr 1
  rw [← frameSection_restrict fr (le_refl U) hV]
  exact c.restrict hV _ z

/-- The coordinates of a frame section on a non-empty open are not zero.
Source: `frameSection` (its frame coefficient is `1`); injectivity of `HasCocycleCoordinates.sections`. -/
theorem sections_frameSection_ne_zero {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (c : HasCocycleCoordinates X M u e)
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (z : u.domain 0 U) : c.sections U (frameSection fr U le_rfl) ≠ 0 := by
  intro h
  have hτ : frameSection fr U le_rfl = 0 := (c.sections U).injective (h.trans (map_zero _).symm)
  have h1 := congrArg (frameCoeff fr U le_rfl) hτ
  rw [frameCoeff_frameSection, frameCoeff_zero] at h1
  have h2 := congrArg (fun g : (analyticRing X).obj.obj (op U) ↦
    ComplexRosatiCocycleUnit.unitValue u g z) h1
  exact one_ne_zero h2

/-- **The cocycle identity.** If an invertible module has cocycle coordinates for a factor that is
holomorphic in `z`, the factor satisfies `e (l + m) z = e l (z + λ_m) · e m z`: the defect kills a
non-zero section (the coordinates of a frame), so it vanishes on an open set, hence everywhere.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1 (factors of automorphy
satisfy the cocycle relation), citation not checked against the text;
`spec_analyticOnNhd_of_differentiableOn`, Mathlib
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`. -/
theorem factor_cocycle (hM : Scheme.Modules.IsInvertible M) {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (c : HasCocycleCoordinates X M u e)
    (l m : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
    e (l + m) z = e l (z + b5_lattice (Fin u.rank → ℤ) u.filtration m) * e m z := by
  obtain ⟨U, hU, ⟨fr⟩⟩ := exists_frame hM (u.cover 0)
  have h0 : (0 : b5_V (Fin u.rank → ℤ) u.filtration) ∈ u.domain 0 U :=
    ComplexRosatiCocycleUnit.domain_mem_of_cover u hU
  have hne : c.sections U (frameSection fr U le_rfl) ≠ 0 :=
    sections_frameSection_ne_zero c fr ⟨0, h0⟩
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : u.domain 0 U, (c.sections U (frameSection fr U le_rfl)).val z₁ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hne (Subtype.ext (funext hcon))
  obtain ⟨G, hG, hGval⟩ := (c.sections U (frameSection fr U le_rfl)).2.1
  let D : b5_V (Fin u.rank → ℤ) u.filtration → ℂ := fun w ↦
    e (l + m) w - e l (w + b5_lattice (Fin u.rank → ℤ) u.filtration m) * e m w
  have hDdiff : Differentiable ℂ D :=
    (he _).sub (((he l).comp (differentiable_id.add_const _)).mul (he m))
  have hDφ : ∀ w : u.domain 0 U,
      D w.val * (c.sections U (frameSection fr U le_rfl)).val w = 0 := by
    intro w
    have h1 := (c.sections U (frameSection fr U le_rfl)).2.2 (l + m) w
    have h2 := (c.sections U (frameSection fr U le_rfl)).2.2 l (u.shift m w)
    have h3 := (c.sections U (frameSection fr U le_rfl)).2.2 m w
    have hsh : u.shift (l + m) w = u.shift l (u.shift m w) := Subtype.ext (by
      change w.val + b5_lattice (Fin u.rank → ℤ) u.filtration (l + m) =
        w.val + b5_lattice (Fin u.rank → ℤ) u.filtration m +
          b5_lattice (Fin u.rank → ℤ) u.filtration l
      rw [map_add, add_assoc, add_comm (b5_lattice (Fin u.rank → ℤ) u.filtration l)])
    have hv : (u.shift m w).val = w.val + b5_lattice (Fin u.rank → ℤ) u.filtration m := rfl
    rw [hsh, h2, h3, hv] at h1
    change (e (l + m) w.val - e l (w.val + b5_lattice (Fin u.rank → ℤ) u.filtration m) *
      e m w.val) * (c.sections U (frameSection fr U le_rfl)).val w = 0
    linear_combination -h1
  have hUo : IsOpen (u.domain 0 U) :=
    U.isOpen.preimage (u.continuous_cover.comp (continuous_id.add continuous_const))
  have hGcont : ContinuousAt G z₁.val :=
    (hG.differentiableAt (hUo.mem_nhds z₁.2)).continuousAt
  have hGz₁ : G z₁.val ≠ 0 := by
    rw [← hGval z₁]
    exact hz₁
  have hev : D =ᶠ[𝓝 z₁.val] 0 := by
    filter_upwards [hUo.mem_nhds z₁.2, hGcont.eventually_ne hGz₁] with w hw hGw
    have h := hDφ ⟨w, hw⟩
    rw [hGval ⟨w, hw⟩] at h
    exact (mul_eq_zero.mp h).resolve_right hGw
  have hA : AnalyticOnNhd ℂ D Set.univ :=
    AnalyticDivisorAlgebraic2.spec_analyticOnNhd_of_differentiableOn isOpen_univ
      hDdiff.differentiableOn
  have hz := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z₁.val) hev (Set.mem_univ z)
  have hz' : D z = 0 := hz
  exact sub_eq_zero.mp hz'

/-- The period lattice has no non-zero vector of norm below some `ε > 0`.
Source: `MarkedUniformization.instDiscreteTopologyLattice`; Mathlib `Metric.isOpen_iff`. -/
theorem exists_pos_lattice_eq_zero (u : MarkedUniformization X) :
    ∃ ε > 0, ∀ l, ‖b5_lattice (Fin u.rank → ℤ) u.filtration l‖ < ε →
      b5_lattice (Fin u.rank → ℤ) u.filtration l = 0 := by
  have h : IsOpen ({0} : Set u.lattice) := isOpen_discrete _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h 0 (Set.mem_singleton 0)
  refine ⟨ε, hε, fun l hl ↦ ?_⟩
  have hmem : u.latticePoint l ∈ Metric.ball (0 : u.lattice) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq]
    change dist (b5_lattice (Fin u.rank → ℤ) u.filtration l) 0 < ε
    rwa [dist_zero_right]
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp (hball hmem))

/-- **A local section that does not vanish.** For a factor that is holomorphic, nowhere zero and a
cocycle, every point `z₀` of the cover over an open `U` has a smaller open `W ∋ u.cover z₀` with a
cocycle section on the cover of `W` that does not vanish at `z₀`: on a ball `B ∋ z₀` meeting none of
its lattice translates, put `s (z + λ_m) = e m z`. Source: Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §2.1 (a factor of automorphy defines a line bundle, locally trivial over
the image of a small ball), citation not checked against the text;
`MarkedUniformization.isOpenMap_cover`, `b52_lattice_injective`. -/
theorem exists_local_section_ne_zero (u : MarkedUniformization X)
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (he0 : ∀ l z, e l z ≠ 0)
    (hco : ∀ l m z, e (l + m) z = e l (z + b5_lattice (Fin u.rank → ℤ) u.filtration m) * e m z)
    {U : Opens (ComplexPoint X)} (z₀ : b5_V (Fin u.rank → ℤ) u.filtration)
    (hz₀ : z₀ ∈ u.domain 0 U) :
    ∃ (W : Opens (ComplexPoint X)) (_ : W ≤ U) (hz : z₀ ∈ u.domain 0 W)
      (s : u.cocycleSectionsOn e W), s.val ⟨z₀, hz⟩ ≠ 0 := by
  classical
  obtain ⟨ε, hε, hlat⟩ := exists_pos_lattice_eq_zero u
  have hUo : IsOpen (u.domain 0 U) :=
    U.isOpen.preimage (u.continuous_cover.comp (continuous_id.add continuous_const))
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  obtain ⟨ρ, hρ, hρε, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε / 2 ∧ ρ ≤ r :=
    ⟨min (ε / 2) r, lt_min (half_pos hε) hr, min_le_left _ _, min_le_right _ _⟩
  let B : Set (b5_V (Fin u.rank → ℤ) u.filtration) := Metric.ball z₀ ρ
  have hBU : B ⊆ u.domain 0 U := (Metric.ball_subset_ball hρr).trans hrU
  let W : Opens (ComplexPoint X) := ⟨u.cover '' B, u.isOpenMap_cover B Metric.isOpen_ball⟩
  have hWU : W ≤ U := by
    rintro x ⟨z, hz, rfl⟩
    have h := hBU hz
    change u.cover (z + 0) ∈ U at h
    rwa [add_zero] at h
  have huniq : ∀ {z z' : b5_V (Fin u.rank → ℤ) u.filtration} {m m' : Fin u.rank → ℤ},
      z ∈ B → z' ∈ B → z + b5_lattice (Fin u.rank → ℤ) u.filtration m =
        z' + b5_lattice (Fin u.rank → ℤ) u.filtration m' → z = z' ∧ m = m' := by
    intro z z' m m' hz hz' h
    have hd : b5_lattice (Fin u.rank → ℤ) u.filtration (m' - m) = z - z' := by
      rw [map_sub, sub_eq_sub_iff_add_eq_add,
        add_comm (b5_lattice (Fin u.rank → ℤ) u.filtration m') z', ← h]
    have hn : ‖b5_lattice (Fin u.rank → ℤ) u.filtration (m' - m)‖ < ε := by
      rw [hd, ← dist_eq_norm]
      have hz1 : dist z z₀ < ρ := hz
      have hz2 : dist z' z₀ < ρ := hz'
      calc dist z z' ≤ dist z z₀ + dist z' z₀ := dist_triangle_right _ _ _
        _ < ρ + ρ := add_lt_add hz1 hz2
        _ ≤ ε := by linarith
    have h0 := hlat _ hn
    have hzz : z = z' := sub_eq_zero.mp (hd.symm.trans h0)
    refine ⟨hzz, ?_⟩
    have hm := b52_lattice_injective (Fin u.rank → ℤ) u.filtration u.weightOne
      (h0.trans (map_zero _).symm)
    exact (sub_eq_zero.mp hm).symm
  have hrep : ∀ w ∈ u.domain 0 W, ∃ z ∈ B, ∃ m : Fin u.rank → ℤ,
      w = z + b5_lattice (Fin u.rank → ℤ) u.filtration m := by
    intro w hw
    change u.cover (w + 0) ∈ u.cover '' B at hw
    obtain ⟨z, hz, hzw⟩ := hw
    obtain ⟨m, hm⟩ := (u.fibres z (w + 0)).mp hzw
    exact ⟨z, hz, m, by rw [← hm, add_zero]⟩
  have hmemW : ∀ z ∈ B, ∀ m : Fin u.rank → ℤ,
      z + b5_lattice (Fin u.rank → ℤ) u.filtration m ∈ u.domain 0 W := by
    intro z hz m
    change u.cover (z + b5_lattice (Fin u.rank → ℤ) u.filtration m + 0) ∈ u.cover '' B
    exact ⟨z, hz, (u.fibres z _).mpr ⟨m, add_zero _⟩⟩
  let rz : u.domain 0 W → b5_V (Fin u.rank → ℤ) u.filtration := fun w ↦
    (hrep w.val w.2).choose
  have hrz : ∀ w, rz w ∈ B := fun w ↦ (hrep w.val w.2).choose_spec.1
  let rm : u.domain 0 W → (Fin u.rank → ℤ) := fun w ↦ (hrep w.val w.2).choose_spec.2.choose
  have hrw : ∀ w, w.val = rz w + b5_lattice (Fin u.rank → ℤ) u.filtration (rm w) :=
    fun w ↦ (hrep w.val w.2).choose_spec.2.choose_spec
  let s : u.domain 0 W → ℂ := fun w ↦ e (rm w) (rz w)
  have hs_eq : ∀ (w : u.domain 0 W) (z : b5_V (Fin u.rank → ℤ) u.filtration)
      (m : Fin u.rank → ℤ), z ∈ B → w.val = z + b5_lattice (Fin u.rank → ℤ) u.filtration m →
        s w = e m z := by
    intro w z m hz hw
    obtain ⟨h1, h2⟩ := huniq (hrz w) hz ((hrw w).symm.trans hw)
    show e (rm w) (rz w) = e m z
    rw [h1, h2]
  have hhol : s ∈ holomorphicOn (u.domain 0 W) := by
    let G : b5_V (Fin u.rank → ℤ) u.filtration → ℂ := fun w ↦
      if h : w ∈ u.domain 0 W then s ⟨w, h⟩ else 0
    refine ⟨G, fun w hw ↦ ?_, fun w ↦ (dif_pos w.2 : G w.val = s w).symm⟩
    obtain ⟨z, hz, m, rfl⟩ := hrep w hw
    have hopen : IsOpen ((fun w' ↦ w' - b5_lattice (Fin u.rank → ℤ) u.filtration m) ⁻¹' B) :=
      Metric.isOpen_ball.preimage (continuous_id.sub continuous_const)
    have hmem : z + b5_lattice (Fin u.rank → ℤ) u.filtration m ∈
        (fun w' ↦ w' - b5_lattice (Fin u.rank → ℤ) u.filtration m) ⁻¹' B := by
      change z + b5_lattice (Fin u.rank → ℤ) u.filtration m -
        b5_lattice (Fin u.rank → ℤ) u.filtration m ∈ B
      rwa [add_sub_cancel_right]
    have hev : G =ᶠ[𝓝 (z + b5_lattice (Fin u.rank → ℤ) u.filtration m)]
        fun w' ↦ e m (w' - b5_lattice (Fin u.rank → ℤ) u.filtration m) := by
      filter_upwards [hopen.mem_nhds hmem] with w' hw'
      have hw'B : w' - b5_lattice (Fin u.rank → ℤ) u.filtration m ∈ B := hw'
      have hw'W : w' ∈ u.domain 0 W := by
        have h := hmemW _ hw'B m
        rwa [sub_add_cancel] at h
      have hG : G w' = s ⟨w', hw'W⟩ := dif_pos hw'W
      rw [hG]
      exact hs_eq ⟨w', hw'W⟩ _ m hw'B (sub_add_cancel _ _).symm
    have hd : DifferentiableAt ℂ
        (fun w' ↦ e m (w' - b5_lattice (Fin u.rank → ℤ) u.filtration m))
        (z + b5_lattice (Fin u.rank → ℤ) u.filtration m) :=
      ((he m).comp (differentiable_id.sub_const _)).differentiableAt
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hfac : ∀ (l : Fin u.rank → ℤ) (w : u.domain 0 W), s (u.shift l w) = e l w.val * s w := by
    intro l w
    obtain ⟨z, hz, m, hw⟩ := hrep w.val w.2
    have hsh : (u.shift l w).val = z + b5_lattice (Fin u.rank → ℤ) u.filtration (m + l) := by
      change w.val + b5_lattice (Fin u.rank → ℤ) u.filtration l = _
      rw [hw, map_add, add_assoc]
    rw [hs_eq (u.shift l w) z (m + l) hz hsh, hs_eq w z m hz hw, hw, add_comm m l, hco l m z]
  have hz₀B : z₀ ∈ B := Metric.mem_ball_self hρ
  have hz₀W : z₀ ∈ u.domain 0 W := by
    have h := hmemW z₀ hz₀B 0
    rwa [map_zero, add_zero] at h
  refine ⟨W, hWU, hz₀W, ⟨s, hhol, hfac⟩, ?_⟩
  change s ⟨z₀, hz₀W⟩ ≠ 0
  rw [hs_eq ⟨z₀, hz₀W⟩ z₀ 0 hz₀B (by rw [map_zero, add_zero])]
  exact he0 0 z₀

/-- **Frame coordinates vanish nowhere.** For an invertible module with cocycle coordinates for a
factor that is holomorphic and nowhere zero, the coordinates of a frame section vanish at no point
of the cover: otherwise every section near that point would vanish there (`sections_eq_mul_frame`),
against `exists_local_section_ne_zero`. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd
ed. (2004), §2.1, citation not checked against the text; `factor_cocycle`,
`exists_local_section_ne_zero`. -/
theorem frame_coordinate_ne_zero (hM : Scheme.Modules.IsInvertible M)
    {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (he0 : ∀ l z, e l z ≠ 0)
    (c : HasCocycleCoordinates X M u e)
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (z : u.domain 0 U) : (c.sections U (frameSection fr U le_rfl)).val z ≠ 0 := by
  intro h0
  obtain ⟨W, hWU, hzW, s, hs⟩ :=
    exists_local_section_ne_zero u he he0 (factor_cocycle hM he c) z.val z.2
  apply hs
  have h1 : s = c.sections W ((c.sections W).symm s) := ((c.sections W).apply_symm_apply s).symm
  rw [h1, sections_eq_mul_frame c fr hWU _ ⟨z.val, hzW⟩]
  have h0' : (c.sections U (frameSection fr U le_rfl)).val ⟨z.val, hWU hzW⟩ = 0 := h0
  rw [h0', mul_zero]

/-- The ratio of two coordinate systems on a frame.
Source: definition of `frameSection`. -/
abbrev frameRatio {u : MarkedUniformization X}
    {e₁ e₂ : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (c₁ : HasCocycleCoordinates X M u e₁) (c₂ : HasCocycleCoordinates X M u e₂)
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (z : u.domain 0 U) : ℂ :=
  (c₂.sections U (frameSection fr U le_rfl)).val z / (c₁.sections U (frameSection fr U le_rfl)).val z

/-- Two frames give the same ratio at a common point.
Source: `sections_eq_mul_frame` (both coordinates of the second frame are the same multiple of
those of the first). -/
theorem frameRatio_eq {u : MarkedUniformization X}
    {e₁ e₂ : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (c₁ : HasCocycleCoordinates X M u e₁) (c₂ : HasCocycleCoordinates X M u e₂)
    {U' : Opens (ComplexPoint X)}
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (fr' : ((analytifyModules X).obj M).over U' ≅ SheafOfModules.unit ((analyticRing X).over U'))
    (z : b5_V (Fin u.rank → ℤ) u.filtration) (hz : z ∈ u.domain 0 U) (hz' : z ∈ u.domain 0 U')
    (hne : (c₁.sections U' (frameSection fr' U' le_rfl)).val ⟨z, hz'⟩ ≠ 0) :
    frameRatio c₁ c₂ fr ⟨z, hz⟩ = frameRatio c₁ c₂ fr' ⟨z, hz'⟩ := by
  have hW : U ⊓ U' ≤ U := inf_le_left
  have hW' : U ⊓ U' ≤ U' := inf_le_right
  have hzW : z ∈ u.domain 0 (U ⊓ U') :=
    show u.cover (z + 0) ∈ U ⊓ U' from Opens.mem_inf.mpr ⟨hz, hz'⟩
  let σ := ((analytifyModules X).obj M).val.map (homOfLE hW').op (frameSection fr' U' le_rfl)
  have key : ∀ {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
      (c : HasCocycleCoordinates X M u e),
      (c.sections U' (frameSection fr' U' le_rfl)).val ⟨z, hz'⟩ =
        ComplexRosatiCocycleUnit.unitValue u
          (frameCoeff fr (U ⊓ U') hW σ) ⟨z, hzW⟩ *
          (c.sections U (frameSection fr U le_rfl)).val ⟨z, hz⟩ := by
    intro e c
    rw [← c.restrict hW' (frameSection fr' U' le_rfl) ⟨z, hzW⟩]
    exact sections_eq_mul_frame c fr hW σ ⟨z, hzW⟩
  have k1 := key c₁
  have k2 := key c₂
  have hg : ComplexRosatiCocycleUnit.unitValue u
      (frameCoeff fr (U ⊓ U') hW σ) ⟨z, hzW⟩ ≠ 0 := by
    intro hg0
    rw [hg0, zero_mul] at k1
    exact hne k1
  change _ / _ = _ / _
  rw [k1, k2, mul_div_mul_left _ _ hg]

/-- **R4(a), filled.** Two cocycle coordinate systems of one invertible module, for factors
holomorphic and nowhere zero in `z`, differ by an entire nowhere-zero function `f` with
`f (z + λ_l) · e₁ l z = e₂ l z · f z`: `f` is the ratio of the coordinates of a frame, the same for
every frame (`frameRatio_eq`) and nowhere zero (`frame_coordinate_ne_zero`). Source:
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1 (factors of automorphy of
isomorphic bundles differ by a coboundary `f (z + λ) / f z`), citation not checked against the text.
-/
theorem exists_ratio_of_hasCocycleCoordinates (u : MarkedUniformization X)
    (hM : Scheme.Modules.IsInvertible M)
    {e₁ e₂ : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he₁ : ∀ l, Differentiable ℂ (e₁ l)) (he₁0 : ∀ l z, e₁ l z ≠ 0)
    (he₂ : ∀ l, Differentiable ℂ (e₂ l)) (he₂0 : ∀ l z, e₂ l z ≠ 0)
    (c₁ : HasCocycleCoordinates X M u e₁) (c₂ : HasCocycleCoordinates X M u e₂) :
    ∃ f : b5_V (Fin u.rank → ℤ) u.filtration → ℂ, Differentiable ℂ f ∧ (∀ z, f z ≠ 0) ∧
      ∀ l z, f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) * e₁ l z = e₂ l z * f z := by
  classical
  choose Ux hUx frx using exists_frame hM
  have hmem : ∀ z : b5_V (Fin u.rank → ℤ) u.filtration, z ∈ u.domain 0 (Ux (u.cover z)) :=
    fun z ↦ ComplexRosatiCocycleUnit.domain_mem_of_cover u (hUx (u.cover z))
  let f : b5_V (Fin u.rank → ℤ) u.filtration → ℂ := fun z ↦
    frameRatio c₁ c₂ (frx (u.cover z)).some ⟨z, hmem z⟩
  have f_eq : ∀ {U : Opens (ComplexPoint X)}
      (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
      (z : b5_V (Fin u.rank → ℤ) u.filtration) (hz : z ∈ u.domain 0 U),
      f z = frameRatio c₁ c₂ fr ⟨z, hz⟩ := by
    intro U fr z hz
    exact frameRatio_eq c₁ c₂ _ fr z (hmem z) hz
      (frame_coordinate_ne_zero hM he₁ he₁0 c₁ fr ⟨z, hz⟩)
  have hUo : ∀ U : Opens (ComplexPoint X), IsOpen (u.domain 0 U) := fun U ↦
    U.isOpen.preimage (u.continuous_cover.comp (continuous_id.add continuous_const))
  refine ⟨f, fun z ↦ ?_, fun z ↦ ?_, fun l z ↦ ?_⟩
  · let fr := (frx (u.cover z)).some
    obtain ⟨G₁, hG₁, hv₁⟩ := (c₁.sections _ (frameSection fr _ le_rfl)).2.1
    obtain ⟨G₂, hG₂, hv₂⟩ := (c₂.sections _ (frameSection fr _ le_rfl)).2.1
    have hnhds := (hUo (Ux (u.cover z))).mem_nhds (hmem z)
    have hG₁ne : G₁ z ≠ 0 := by
      rw [← hv₁ ⟨z, hmem z⟩]
      exact frame_coordinate_ne_zero hM he₁ he₁0 c₁ fr ⟨z, hmem z⟩
    have hd : DifferentiableAt ℂ (fun w ↦ G₂ w * (G₁ w)⁻¹) z :=
      (hG₂.differentiableAt hnhds).mul ((hG₁.differentiableAt hnhds).inv hG₁ne)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with w hw
    rw [f_eq fr w hw]
    change (c₂.sections _ (frameSection fr _ le_rfl)).val ⟨w, hw⟩ /
      (c₁.sections _ (frameSection fr _ le_rfl)).val ⟨w, hw⟩ = G₂ w * (G₁ w)⁻¹
    rw [hv₁ ⟨w, hw⟩, hv₂ ⟨w, hw⟩, div_eq_mul_inv]
  · exact div_ne_zero (frame_coordinate_ne_zero hM he₂ he₂0 c₂ _ _)
      (frame_coordinate_ne_zero hM he₁ he₁0 c₁ _ _)
  · let fr := (frx (u.cover z)).some
    have hz : z ∈ u.domain 0 (Ux (u.cover z)) := hmem z
    have hzl : z + b5_lattice (Fin u.rank → ℤ) u.filtration l ∈ u.domain 0 (Ux (u.cover z)) :=
      (u.shift l ⟨z, hz⟩).2
    have hfl : f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) =
        frameRatio c₁ c₂ fr (u.shift l ⟨z, hz⟩) := f_eq fr _ hzl
    have hf : f z = frameRatio c₁ c₂ fr ⟨z, hz⟩ := f_eq fr z hz
    have h1 := (c₁.sections _ (frameSection fr _ le_rfl)).2.2 l ⟨z, hz⟩
    have h2 := (c₂.sections _ (frameSection fr _ le_rfl)).2.2 l ⟨z, hz⟩
    rw [hfl, hf]
    change (c₂.sections _ (frameSection fr _ le_rfl)).val (u.shift l ⟨z, hz⟩) /
        (c₁.sections _ (frameSection fr _ le_rfl)).val (u.shift l ⟨z, hz⟩) * e₁ l z =
      e₂ l z * ((c₂.sections _ (frameSection fr _ le_rfl)).val ⟨z, hz⟩ /
        (c₁.sections _ (frameSection fr _ le_rfl)).val ⟨z, hz⟩)
    rw [h1, h2, mul_div_mul_comm, mul_right_comm, div_mul_cancel₀ _ (he₁0 l z)]

end HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames

end

#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames.factor_cocycle
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames.exists_local_section_ne_zero
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames.frame_coordinate_ne_zero
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames.exists_ratio_of_hasCocycleCoordinates
