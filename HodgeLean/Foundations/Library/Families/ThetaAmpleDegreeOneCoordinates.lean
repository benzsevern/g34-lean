module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneDefs
public import HodgeLean.Foundations.Library.Families.ThetaAmpleSections
import HodgeLean.Foundations.Library.Families.ThetaReferencePresentationFrames
import HodgeLean.Foundations.Library.Families.RelativeAmpleCocycleTools
import HodgeLean.Foundations.Library.Families.PointDerivationLift
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Cover
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Cocycle coordinates from a homogeneous lift of a projective presentation (unit C3b)

For a projective presentation `𝔓` of `M` with sections `σ`, an entire map `T` from the cover to
`ℂ^{N+1}` that is a homogeneous lift of the presentation (on the chart `D₊(xᵢ)` its entry `i` does
not vanish and its entries are proportional to the coordinate ratios `σ j / σ i`) and transforms
by a factor `e` under the lattice gives cocycle coordinates of the analytic line of `M` for `e`:
a section `τ` over `U` goes to `z ↦ (τ / σ i) (u.cover z) · T z i` on the chart `i`, which does not
depend on the chart. This is the gluing of `ThetaReferencePresentationGluing` with the theta basis
replaced by an arbitrary homogeneous lift. Also: the chart lifts of a presentation differ by a
coordinate ratio on overlaps.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Opposite TopologicalSpace
open scoped Topology
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.PointDerivationLift

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace MarkedUniformization

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The `i`-th entry of the `i`-th chart lift is `1`. Source: Hartshorne, *Algebraic Geometry*
(1977), II.7.1 (the ratio `xᵢ / xᵢ`; citation not checked against the text). -/
theorem chartLift_apply_self (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) (i : Fin (N + 1)) {z : b5_V (Fin u.rank → ℤ) u.filtration}
    (hz : z ∈ u.chartDomain 𝔓 i) : u.chartLift 𝔓 i z i = 1 := by
  simp only [chartLift, chartRatio, ProjSpace.ratio_self, map_one]
  exact evaluate_one hz

/-- On the overlap of two chart domains the chart lifts differ by a coordinate ratio.
Source: Hartshorne, *Algebraic Geometry* (1977), II.7.1 (`xₖ / x_b = (x_a / x_b)(xₖ / x_a)`;
citation not checked against the text). -/
theorem chartLift_overlap (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) (a b : Fin (N + 1)) {w : b5_V (Fin u.rank → ℤ) u.filtration}
    (ha : w ∈ u.chartDomain 𝔓 a) (hb : w ∈ u.chartDomain 𝔓 b) :
    u.chartLift 𝔓 b w = u.chartLift 𝔓 b w a • u.chartLift 𝔓 a w := by
  obtain ⟨-, hco⟩ := RelativeAmpleCocycle.affineCover_cocycle_of_isFrameOn (q := N + 1) (E := M)
    (fun i ↦ chartOpen 𝔓 i) 𝔓.σ (fun i j ↦ chartRatio 𝔓 i j)
    (fun i ↦ fun ⦃W⦄ _ hWV ↦ 𝔓.frame i W hWV) (fun i j ↦ (𝔓.app_ratio_smul i j).symm)
  funext k
  have hx : u.cover w ∈ Point.overOpen (chartOpen 𝔓 b ⊓ chartOpen 𝔓 a) := ⟨hb, ha⟩
  change Point.evaluate (chartOpen 𝔓 b) (chartRatio 𝔓 b k) (u.cover w) =
    Point.evaluate (chartOpen 𝔓 b) (chartRatio 𝔓 b a) (u.cover w) *
      Point.evaluate (chartOpen 𝔓 a) (chartRatio 𝔓 a k) (u.cover w)
  rw [Point.evaluate_res (inf_le_left : chartOpen 𝔓 b ⊓ chartOpen 𝔓 a ≤ chartOpen 𝔓 b)
      (chartRatio 𝔓 b k) _ hx,
    Point.evaluate_res (inf_le_left : chartOpen 𝔓 b ⊓ chartOpen 𝔓 a ≤ chartOpen 𝔓 b)
      (chartRatio 𝔓 b a) _ hx,
    Point.evaluate_res (inf_le_right : chartOpen 𝔓 b ⊓ chartOpen 𝔓 a ≤ chartOpen 𝔓 a)
      (chartRatio 𝔓 a k) _ hx, ← evaluate_mul hx]
  exact congrArg (fun t ↦ Point.evaluate _ t (u.cover w)) (hco b a k)

/-- Every point of the cover lies in some chart domain. Source: Hartshorne, *Algebraic Geometry*
(1977), II.7.1 (the `D₊(xᵢ)` cover `ℙᴺ`; citation not checked against the text). -/
theorem exists_chart_mem_chartDomain (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) (p : b5_V (Fin u.rank → ℤ) u.filtration) :
    ∃ i, p ∈ u.chartDomain 𝔓 i := by
  have h : 𝔓.toProj (u.cover p).underlying ∈
      (⊤ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).Opens) := trivial
  rw [← (ProjSpace.stdCover ℂ N).iSup_eq_top] at h
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact ⟨j.down, hj⟩

end MarkedUniformization

namespace ThetaAmpleDegreeOneCoordinates

open MarkedUniformization

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  {u : MarkedUniformization X} {M : X.left.Modules} {N : ℕ} (𝔓 : M.ProjPresentation X.hom N)
  {T : b5_V (Fin u.rank → ℤ) u.filtration → Fin (N + 1) → ℂ}
  {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}

local notation "Λ" => (Fin u.rank → ℤ)
local notation "V" => (b5_V Λ u.filtration)
local notation "O" => (ObjectProperty.FullSubcategory.obj (analyticRing X))
local notation "A" => (SheafOfModules.val (Functor.obj (analytifyModules X) M))

/-- The analytic open of the chart `D₊(xᵢ)` of a presentation.
Source: definition of `complexPointOpen`. -/
abbrev chart (i : Fin (N + 1)) : Opens (ComplexPoint X) :=
  complexPointOpen X (chartOpen 𝔓 i)

/-- The analytified coordinate section `σ i` restricted to an analytic open.
Source: definition of `analytifyGlobalSection`. -/
abbrev generator (i : Fin (N + 1)) (U : Opens (ComplexPoint X)) : (A).obj (op U) :=
  (A).map (homOfLE (le_top : U ≤ ⊤)).op (analytifyGlobalSection X M (𝔓.σ i))

/-- Evaluation of a holomorphic scalar as a function on its analytic open.
Source: definition of `holSubring`. -/
abbrev scalarValue {U : Opens (ComplexPoint X)} (g : (O).obj (op U)) (x : U) : ℂ :=
  (show (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) from g).val x

private theorem cover_mem {U : Opens (ComplexPoint X)} {z : V} (h : z ∈ u.domain 0 U) :
    u.cover z ∈ U := by
  have h' : u.cover (z + 0) ∈ U := h
  rwa [add_zero] at h'

private theorem domain_mem {U : Opens (ComplexPoint X)} {z : V} (h : u.cover z ∈ U) :
    z ∈ u.domain 0 U := by
  change u.cover (z + 0) ∈ U
  rwa [add_zero]

private theorem holomorphic_iff_domain (U : Opens (ComplexPoint X)) (s : U → ℂ) :
    (f4_analytification X).IsHolFun s ↔
      (fun z : u.domain 0 U ↦ s ⟨u.cover (z.val + 0), z.2⟩) ∈ holomorphicOn (u.domain 0 U) := by
  rw [u.holomorphic_iff]
  constructor
  · rintro ⟨g, hg, hval⟩
    exact ⟨fun z ↦ g (z + 0), hg.comp (differentiable_id.add_const 0).differentiableOn
      (fun _ hz ↦ hz), fun z ↦ hval ⟨z.val + 0, z.2⟩⟩
  · rintro ⟨g, hg, hval⟩
    have hmaps (z : u.cover ⁻¹' (U : Set (ComplexPoint X))) : z.val ∈ u.domain 0 U :=
      domain_mem z.2
    refine ⟨g, hg.mono (fun z hz ↦ hmaps ⟨z, hz⟩), fun z ↦ ?_⟩
    exact (congrArg s (Subtype.ext (congrArg u.cover (add_zero z.val).symm))).trans
      (hval ⟨z.val, hmaps z⟩)

private abbrev restrictSection {U W : Opens (ComplexPoint X)} (h : W ≤ U)
    (s : (A).obj (op U)) : (A).obj (op W) := (A).map (homOfLE h).op s

private abbrev restrictScalar {U W : Opens (ComplexPoint X)} (h : W ≤ U)
    (g : (O).obj (op U)) : (O).obj (op W) := (O).map (homOfLE h).op g

private theorem restrictSection_comp {U W T' : Opens (ComplexPoint X)}
    (h : W ≤ U) (k : T' ≤ W) (s : (A).obj (op U)) :
    restrictSection k (restrictSection h s) = restrictSection (k.trans h) s :=
  ((A).map_comp_apply (homOfLE h).op (homOfLE k).op s).symm

private theorem restrictSection_smul {U W : Opens (ComplexPoint X)} (h : W ≤ U)
    (g : (O).obj (op U)) (s : (A).obj (op U)) :
    restrictSection h (g • s) = restrictScalar h g • restrictSection h s :=
  (A).map_smul (homOfLE h).op g s

private theorem restrictSection_add {U W : Opens (ComplexPoint X)} (h : W ≤ U)
    (s t : (A).obj (op U)) :
    restrictSection h (s + t) = restrictSection h s + restrictSection h t :=
  ((A).map (homOfLE h).op).hom.map_add s t

private theorem restrict_generator (i : Fin (N + 1)) {U W : Opens (ComplexPoint X)}
    (h : W ≤ U) : restrictSection h (generator 𝔓 i U) = generator 𝔓 i W :=
  restrictSection_comp (le_top : U ≤ ⊤) h _

private def frameEquiv (i : Fin (N + 1)) {U : Opens (ComplexPoint X)} (hi : U ≤ chart 𝔓 i) :
    (O).obj (op U) ≃+ (A).obj (op U) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun g : (O).obj (op U) ↦ g • generator 𝔓 i U)
      (fun g k ↦ add_smul g k _))
    (ThetaReferencePresentationFrames.analytifyGlobalSection_chart_smul_bijective X 𝔓 i U hi)

private abbrev coefficient (i : Fin (N + 1)) {U : Opens (ComplexPoint X)}
    (hi : U ≤ chart 𝔓 i) (s : (A).obj (op U)) : (O).obj (op U) :=
  (frameEquiv 𝔓 i hi).symm s

private theorem coefficient_spec (i : Fin (N + 1)) {U : Opens (ComplexPoint X)}
    (hi : U ≤ chart 𝔓 i) (s : (A).obj (op U)) : coefficient 𝔓 i hi s • generator 𝔓 i U = s :=
  (frameEquiv 𝔓 i hi).apply_symm_apply s

private theorem coefficient_eq (i : Fin (N + 1)) {U : Opens (ComplexPoint X)}
    (hi : U ≤ chart 𝔓 i) (s : (A).obj (op U)) (g : (O).obj (op U))
    (hg : g • generator 𝔓 i U = s) : coefficient 𝔓 i hi s = g :=
  (Equiv.symm_apply_eq (frameEquiv 𝔓 i hi).toEquiv).mpr hg.symm

private theorem coefficient_restrict (i : Fin (N + 1)) {U W : Opens (ComplexPoint X)}
    (h : W ≤ U) (hi : U ≤ chart 𝔓 i) (s : (A).obj (op U)) :
    coefficient 𝔓 i (h.trans hi) (restrictSection h s) =
      restrictScalar h (coefficient 𝔓 i hi s) := by
  apply coefficient_eq
  rw [← restrict_generator 𝔓 i h, ← restrictSection_smul, coefficient_spec]

private theorem coefficient_add (i : Fin (N + 1)) {U : Opens (ComplexPoint X)}
    (hi : U ≤ chart 𝔓 i) (s t : (A).obj (op U)) :
    coefficient 𝔓 i hi (s + t) = coefficient 𝔓 i hi s + coefficient 𝔓 i hi t :=
  (frameEquiv 𝔓 i hi).symm.map_add s t

private theorem coefficient_smul (i : Fin (N + 1)) {U : Opens (ComplexPoint X)}
    (hi : U ≤ chart 𝔓 i) (g : (O).obj (op U)) (s : (A).obj (op U)) :
    coefficient 𝔓 i hi (g • s) = g * coefficient 𝔓 i hi s := by
  apply coefficient_eq
  rw [mul_smul, coefficient_spec]

/-- The analytified coordinate section `σ j` is the coordinate ratio `σ j / σ i` times `σ i` on
the chart `i`, with the ratio evaluated at each point. -/
private theorem exists_chart_ratio (i j : Fin (N + 1)) :
    ∃ g : (O).obj (op (chart 𝔓 i)),
      g • generator 𝔓 i (chart 𝔓 i) = generator 𝔓 j (chart 𝔓 i) ∧
      ∀ x : chart 𝔓 i,
        scalarValue g x = Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i j) x.val := by
  obtain ⟨g, hg, hm⟩ := analytifyGlobalSection_restrict_smul X M (chartOpen 𝔓 i)
    (chartRatio 𝔓 i j) (𝔓.σ i) (𝔓.σ j) (𝔓.app_ratio_smul i j)
  exact ⟨g, hm, hg⟩

private def localValue (T : V → Fin (N + 1) → ℂ) (i : Fin (N + 1))
    {U : Opens (ComplexPoint X)} (hi : U ≤ chart 𝔓 i) (s : (A).obj (op U))
    (z : u.domain 0 U) : ℂ :=
  scalarValue (coefficient 𝔓 i hi s) ⟨u.cover (z.val + 0), z.2⟩ * T z.val i

private theorem localValue_restrict (i : Fin (N + 1)) {U W : Opens (ComplexPoint X)}
    (h : W ≤ U) (hi : U ≤ chart 𝔓 i) (s : (A).obj (op U)) (z : u.domain 0 W) :
    localValue 𝔓 T i (h.trans hi) (restrictSection h s) z =
      localValue 𝔓 T i hi s ⟨z.val, h z.2⟩ := by
  have hval :
      scalarValue (restrictScalar h (coefficient 𝔓 i hi s)) ⟨u.cover (z.val + 0), z.2⟩ =
        scalarValue (coefficient 𝔓 i hi s) ⟨u.cover (z.val + 0), h z.2⟩ := rfl
  unfold localValue
  rw [coefficient_restrict 𝔓 i h hi s]
  exact congrArg (· * T z.val i) hval

private theorem localValue_overlap
    (hratio : ∀ i j z, z ∈ u.chartDomain 𝔓 i →
      Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i j) (u.cover z) * T z i = T z j)
    {U : Opens (ComplexPoint X)} (i j : Fin (N + 1))
    (hi : U ≤ chart 𝔓 i) (hj : U ≤ chart 𝔓 j) (s : (A).obj (op U)) (z : u.domain 0 U) :
    localValue 𝔓 T i hi s z = localValue 𝔓 T j hj s z := by
  obtain ⟨g, hg, hval⟩ := exists_chart_ratio 𝔓 i j
  have hr : restrictScalar hi g • generator 𝔓 i U = generator 𝔓 j U := by
    rw [← restrict_generator 𝔓 i hi, ← restrictSection_smul, hg, restrict_generator]
  have hc : coefficient 𝔓 i hi s = coefficient 𝔓 j hj s * restrictScalar hi g := by
    apply coefficient_eq
    rw [mul_smul, hr, coefficient_spec]
  have hz : z.val ∈ u.chartDomain 𝔓 i := cover_mem (U := chart 𝔓 i) (hi z.2)
  unfold localValue
  rw [hc]
  change (scalarValue (coefficient 𝔓 j hj s) ⟨u.cover (z.val + 0), z.2⟩ *
    scalarValue g ⟨u.cover (z.val + 0), hi z.2⟩) * T z.val i = _
  rw [hval ⟨u.cover (z.val + 0), hi z.2⟩, mul_assoc]
  congr 1
  simp only [add_zero]
  exact hratio i j z.val hz

private theorem localValue_injective
    (hne : ∀ i z, z ∈ u.chartDomain 𝔓 i → T z i ≠ 0)
    {U : Opens (ComplexPoint X)} (i : Fin (N + 1))
    (hi : U ≤ chart 𝔓 i) : Function.Injective (localValue 𝔓 T i hi) := by
  intro s t h
  have hc : coefficient 𝔓 i hi s = coefficient 𝔓 i hi t := by
    apply Subtype.ext
    funext x
    obtain ⟨z, hz⟩ := u.surjective_cover x.val
    have hzU : z ∈ u.domain 0 U := domain_mem (hz ▸ x.2)
    let w : u.domain 0 U := ⟨z, hzU⟩
    have hx : (⟨u.cover (w.val + 0), w.2⟩ : U) = x := Subtype.ext ((congrArg u.cover (add_zero z)).trans hz)
    have hn := hne i w.val (cover_mem (U := chart 𝔓 i) (hi w.2))
    have hv := congrFun h w
    unfold localValue at hv
    rw [hx] at hv
    exact mul_right_cancel₀ hn hv
  exact ((frameEquiv 𝔓 i hi).symm).injective hc

private theorem exists_chart_at (z : V) : ∃ i, u.cover (z + 0) ∈ chart 𝔓 i := by
  obtain ⟨i, hi⟩ := u.exists_chart_mem_chartDomain 𝔓 z
  exact ⟨i, domain_mem (U := chart 𝔓 i) hi⟩

private def normalizedValue (T : V → Fin (N + 1) → ℂ) (U : Opens (ComplexPoint X))
    (s : (A).obj (op U)) (z : u.domain 0 U) : ℂ :=
  let i := (exists_chart_at 𝔓 z.val).choose
  let W := U ⊓ chart 𝔓 i
  localValue 𝔓 T i (inf_le_right : W ≤ chart 𝔓 i) (restrictSection (inf_le_left : W ≤ U) s)
    ⟨z.val, ⟨z.2, (exists_chart_at 𝔓 z.val).choose_spec⟩⟩

private theorem normalizedValue_local
    (hratio : ∀ i j z, z ∈ u.chartDomain 𝔓 i →
      Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i j) (u.cover z) * T z i = T z j)
    {U W : Opens (ComplexPoint X)} (hW : W ≤ U)
    (i : Fin (N + 1)) (hi : W ≤ chart 𝔓 i) (s : (A).obj (op U)) (z : u.domain 0 W) :
    normalizedValue 𝔓 T U s ⟨z.val, hW z.2⟩ =
      localValue 𝔓 T i hi (restrictSection hW s) z := by
  let j := (exists_chart_at 𝔓 (u := u) z.val).choose
  let T' := W ⊓ chart 𝔓 j
  let hT : T' ≤ W := inf_le_left
  let hTj : T' ≤ chart 𝔓 j := inf_le_right
  let hUj : U ⊓ chart 𝔓 j ≤ U := inf_le_left
  let hJ : T' ≤ U ⊓ chart 𝔓 j := le_inf (hT.trans hW) hTj
  let zT : u.domain 0 T' := ⟨z.val, ⟨z.2, (exists_chart_at 𝔓 z.val).choose_spec⟩⟩
  have hj := localValue_restrict 𝔓 (T := T) j hJ inf_le_right (restrictSection hUj s) zT
  have hi' := localValue_restrict 𝔓 (T := T) i hT hi (restrictSection hW s) zT
  rw [restrictSection_comp] at hj hi'
  exact hj.symm.trans
    ((localValue_overlap 𝔓 hratio j i hTj (hT.trans hi) _ zT).trans hi')

private theorem cover_by_charts (u : MarkedUniformization X) (U : Opens (ComplexPoint X)) :
    U ≤ ⨆ i, U ⊓ chart 𝔓 i := by
  intro x hx
  obtain ⟨z, rfl⟩ := u.surjective_cover x
  obtain ⟨i, hi⟩ := u.exists_chart_mem_chartDomain 𝔓 z
  exact Opens.mem_iSup.mpr ⟨i, ⟨hx, hi⟩⟩

private theorem normalizedValue_holomorphic
    (hT : ∀ j, Differentiable ℂ (fun z ↦ T z j))
    (hratio : ∀ i j z, z ∈ u.chartDomain 𝔓 i →
      Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i j) (u.cover z) * T z i = T z j)
    (U : Opens (ComplexPoint X)) (s : (A).obj (op U)) :
    normalizedValue 𝔓 T U s ∈ holomorphicOn (u.domain 0 U) := by
  classical
  let G (z : V) : ℂ := if hz : z ∈ u.domain 0 U then normalizedValue 𝔓 T U s ⟨z, hz⟩ else 0
  refine ⟨G, ?_, ?_⟩
  swap
  · intro z
    change normalizedValue 𝔓 T U s z =
      (if hz : z.val ∈ u.domain 0 U then normalizedValue 𝔓 T U s ⟨z.val, hz⟩ else 0)
    rw [dite_eq_left z.2]
  intro z hz
  obtain ⟨i, hi⟩ := exists_chart_at 𝔓 (u := u) z
  let W := U ⊓ chart 𝔓 i
  let g := coefficient 𝔓 i (inf_le_right : W ≤ chart 𝔓 i)
    (restrictSection (inf_le_left : W ≤ U) s)
  have hg : (f4_analytification X).IsHolFun (scalarValue g) := g.prop
  obtain ⟨F, hF, hval⟩ := (holomorphic_iff_domain (u := u) W (scalarValue g)).mp hg
  have hW : IsOpen (u.domain 0 W) :=
    W.isOpen.preimage (u.continuous_cover.comp (continuous_id.add continuous_const))
  have hzW : z ∈ u.domain 0 W := ⟨hz, hi⟩
  have hlocal := (hF z hzW).differentiableAt (hW.mem_nhds hzW)
  have heq : G =ᶠ[𝓝 z] fun w ↦ F w * T w i := by
    filter_upwards [hW.mem_nhds hzW] with w hw
    have hU : w ∈ u.domain 0 U := hw.1
    change (if h : w ∈ u.domain 0 U then normalizedValue 𝔓 T U s ⟨w, h⟩ else 0) = _
    rw [dite_eq_left hU,
      normalizedValue_local 𝔓 hratio (inf_le_left : W ≤ U) i inf_le_right s ⟨w, hw⟩]
    exact congrArg (· * T w i) (hval ⟨w, hw⟩)
  exact ((hlocal.mul (hT i z)).congr_of_eventuallyEq heq).differentiableWithinAt

private theorem normalizedValue_shift
    (hshift : ∀ l z, T (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) = e l z • T z)
    (hratio : ∀ i j z, z ∈ u.chartDomain 𝔓 i →
      Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i j) (u.cover z) * T z i = T z j)
    (U : Opens (ComplexPoint X)) (s : (A).obj (op U)) (l : Λ) (z : u.domain 0 U) :
    normalizedValue 𝔓 T U s (u.shift l z) = e l z.val * normalizedValue 𝔓 T U s z := by
  obtain ⟨i, hi⟩ := exists_chart_at 𝔓 (u := u) z.val
  let W := U ⊓ chart 𝔓 i
  let w : u.domain 0 W := ⟨z.val, ⟨z.2, hi⟩⟩
  have hq : u.cover ((u.shift l w).val + 0) = u.cover (w.val + 0) :=
    ((u.fibres (w.val + 0) ((u.shift l w).val + 0)).mpr
      ⟨l, add_right_comm w.val (b5_lattice Λ u.filtration l) 0⟩).symm
  have hx : (⟨u.cover ((u.shift l w).val + 0), (u.shift l w).2⟩ : W) =
      ⟨u.cover (w.val + 0), w.2⟩ := Subtype.ext hq
  have hsh := normalizedValue_local 𝔓 hratio (inf_le_left : W ≤ U) i inf_le_right s
    (u.shift l w)
  have hbase := normalizedValue_local 𝔓 hratio (inf_le_left : W ≤ U) i inf_le_right s w
  change normalizedValue 𝔓 T U s (u.shift l z) = _ at hsh
  change normalizedValue 𝔓 T U s z = _ at hbase
  rw [hsh, hbase]
  unfold localValue
  rw [hx]
  change _ * T (w.val + b5_lattice Λ u.filtration l) i = _
  rw [hshift l w.val, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private theorem exists_descended_quotient
    (hshift : ∀ l z, T (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) = e l z • T z)
    (hT : ∀ j, Differentiable ℂ (fun z ↦ T z j))
    (U : Opens (ComplexPoint X)) (s : u.cocycleSectionsOn e U) (i : Fin (N + 1))
    (ht : ∀ z : u.domain 0 U, T z.val i ≠ 0) :
    ∃ g : (O).obj (op U),
      ∀ z : u.domain 0 U, scalarValue g ⟨u.cover (z.val + 0), z.2⟩ = s.val z / T z.val i := by
  classical
  let q : u.domain 0 U → U := fun z ↦ ⟨u.cover (z.val + 0), z.2⟩
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨z, hz⟩ := u.surjective_cover x.val
    have hzU : z ∈ u.domain 0 U := domain_mem (hz ▸ x.2)
    exact ⟨⟨z, hzU⟩, Subtype.ext ((congrArg u.cover (add_zero z)).trans hz)⟩
  let f : u.domain 0 U → ℂ := fun z ↦ s.val z / T z.val i
  have hsh (l : Λ) (z : u.domain 0 U) : f (u.shift l z) = f z := by
    have hs := s.prop.2 l z
    have ht' : T (z.val + b5_lattice Λ u.filtration l) i = e l z.val * T z.val i := by
      rw [hshift l z.val, Pi.smul_apply, smul_eq_mul]
    have he0 : e l z.val ≠ 0 := by
      have h0 := ht (u.shift l z)
      change T (z.val + b5_lattice Λ u.filtration l) i ≠ 0 at h0
      rw [ht'] at h0
      exact left_ne_zero_of_mul h0
    change s.val (u.shift l z) / T (z.val + b5_lattice Λ u.filtration l) i = _
    rw [hs, ht']
    exact mul_div_mul_left _ _ he0
  let g : U → ℂ := fun x ↦ f (hq x).choose
  have hg (z : u.domain 0 U) : g (q z) = f z := by
    let w := (hq (q z)).choose
    have h : q w = q z := (hq (q z)).choose_spec
    obtain ⟨l, hl⟩ := (u.fibres (z.val + 0) (w.val + 0)).mp (congrArg Subtype.val h.symm)
    have hw : w = u.shift l z := Subtype.ext (add_right_cancel
      (hl.trans (add_right_comm z.val 0 _)))
    change f w = f z
    rw [hw, hsh]
  obtain ⟨S, hS, hval⟩ := s.prop.1
  have hinv : DifferentiableOn ℂ (fun z ↦ T z i)⁻¹ (u.domain 0 U) :=
    (hT i).differentiableOn.inv (fun z hz ↦ ht ⟨z, hz⟩)
  have hdiff : DifferentiableOn ℂ (fun z ↦ S z / T z i) (u.domain 0 U) := by
    simp only [div_eq_mul_inv]
    exact hS.mul hinv
  have hhol := (holomorphic_iff_domain (u := u) U g).mpr
    ⟨_, hdiff, fun z ↦ (hg z).trans (congrArg (· / T z.val i) (hval z))⟩
  exact ⟨(⟨g, hhol⟩ : (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X))), hg⟩

private def normalizedSection
    (hT : ∀ j, Differentiable ℂ (fun z ↦ T z j))
    (hshift : ∀ l z, T (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) = e l z • T z)
    (hratio : ∀ i j z, z ∈ u.chartDomain 𝔓 i →
      Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i j) (u.cover z) * T z i = T z j)
    (U : Opens (ComplexPoint X)) (s : (A).obj (op U)) : u.cocycleSectionsOn e U :=
  ⟨normalizedValue 𝔓 T U s, normalizedValue_holomorphic 𝔓 hT hratio U s,
    normalizedValue_shift 𝔓 hshift hratio U s⟩

private def restrictCocycle {U W : Opens (ComplexPoint X)} (h : W ≤ U)
    (s : u.cocycleSectionsOn e U) : u.cocycleSectionsOn e W := by
  refine ⟨fun z ↦ s.val ⟨z.val, h z.2⟩, ?_, ?_⟩
  · obtain ⟨F, hF, hval⟩ := s.prop.1
    exact ⟨F, hF.mono (fun _ hz ↦ h hz), fun z ↦ hval ⟨z.val, h z.2⟩⟩
  · intro l z
    exact s.prop.2 l ⟨z.val, h z.2⟩

private theorem normalizedSection_injective
    (hT : ∀ j, Differentiable ℂ (fun z ↦ T z j))
    (hshift : ∀ l z, T (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) = e l z • T z)
    (hne : ∀ i z, z ∈ u.chartDomain 𝔓 i → T z i ≠ 0)
    (hratio : ∀ i j z, z ∈ u.chartDomain 𝔓 i →
      Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i j) (u.cover z) * T z i = T z j)
    (U : Opens (ComplexPoint X)) :
    Function.Injective (normalizedSection 𝔓 hT hshift hratio U) := by
  intro s t h
  let W (i : Fin (N + 1)) := U ⊓ chart 𝔓 i
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) :=
    (SheafOfModules.toSheaf (analyticRing X)).obj ((analytifyModules X).obj M)
  refine TopCat.Sheaf.eq_of_locally_eq' F W U (fun _ ↦ homOfLE inf_le_left)
    (cover_by_charts 𝔓 (u := u) U) s t (fun i ↦ ?_)
  apply localValue_injective 𝔓 hne i inf_le_right
  funext z
  have hv := congrArg (fun r : u.cocycleSectionsOn e U ↦ r.val ⟨z.val, z.2.1⟩) h
  exact (normalizedValue_local 𝔓 hratio (inf_le_left : W i ≤ U) i inf_le_right s z).symm.trans
    (hv.trans (normalizedValue_local 𝔓 hratio (inf_le_left : W i ≤ U) i inf_le_right t z))

private theorem normalizedSection_surjective
    (hT : ∀ j, Differentiable ℂ (fun z ↦ T z j))
    (hshift : ∀ l z, T (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) = e l z • T z)
    (hne : ∀ i z, z ∈ u.chartDomain 𝔓 i → T z i ≠ 0)
    (hratio : ∀ i j z, z ∈ u.chartDomain 𝔓 i →
      Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i j) (u.cover z) * T z i = T z j)
    (U : Opens (ComplexPoint X)) :
    Function.Surjective (normalizedSection 𝔓 hT hshift hratio U) := by
  intro f
  let W (i : Fin (N + 1)) := U ⊓ chart 𝔓 i
  let hW (i : Fin (N + 1)) : W i ≤ U := inf_le_left
  let hi (i : Fin (N + 1)) : W i ≤ chart 𝔓 i := inf_le_right
  have hn (i : Fin (N + 1)) (z : u.domain 0 (W i)) : T z.val i ≠ 0 :=
    hne i z.val (cover_mem (U := chart 𝔓 i) (hi i z.2))
  have hd (i : Fin (N + 1)) := exists_descended_quotient hshift hT
    (W i) (restrictCocycle (hW i) f) i (hn i)
  let t (i : Fin (N + 1)) : (A).obj (op (W i)) := (hd i).choose • generator 𝔓 i (W i)
  have ht (i : Fin (N + 1)) (z : u.domain 0 (W i)) :
      localValue 𝔓 T i (hi i) (t i) z = f.val ⟨z.val, hW i z.2⟩ := by
    unfold localValue
    rw [coefficient_eq 𝔓 i (hi i) (t i) (hd i).choose rfl, (hd i).choose_spec z]
    exact div_mul_cancel₀ _ (hn i z)
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) :=
    (SheafOfModules.toSheaf (analyticRing X)).obj ((analytifyModules X).obj M)
  have hc : TopCat.Presheaf.IsCompatible F.1 W t := by
    intro i j
    let T' := W i ⊓ W j
    let ki : T' ≤ W i := inf_le_left
    let kj : T' ≤ W j := inf_le_right
    change restrictSection ki (t i) = restrictSection kj (t j)
    apply localValue_injective 𝔓 hne i (ki.trans (hi i))
    funext z
    calc
      _ = f.val ⟨z.val, hW i (ki z.2)⟩ :=
        (localValue_restrict 𝔓 i ki (hi i) (t i) z).trans (ht i _)
      _ = localValue 𝔓 T j (kj.trans (hi j)) (restrictSection kj (t j)) z :=
        ((localValue_restrict 𝔓 j kj (hi j) (t j) z).trans (ht j _)).symm
      _ = _ := localValue_overlap 𝔓 hratio j i (kj.trans (hi j)) (ki.trans (hi i)) _ z
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' F W U (fun i ↦ homOfLE (hW i))
    (cover_by_charts 𝔓 (u := u) U) t hc
  refine ⟨s, Subtype.ext (funext fun z ↦ ?_)⟩
  obtain ⟨i, hz⟩ := exists_chart_at 𝔓 (u := u) z.val
  let w : u.domain 0 (W i) := ⟨z.val, ⟨z.2, hz⟩⟩
  have hh : restrictSection (hW i) s = t i := hs i
  change normalizedValue 𝔓 T U s z = _
  rw [normalizedValue_local 𝔓 hratio (hW i) i (hi i) s w, hh]
  exact ht i w

private theorem normalizedSection_add
    (hT : ∀ j, Differentiable ℂ (fun z ↦ T z j))
    (hshift : ∀ l z, T (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) = e l z • T z)
    (hratio : ∀ i j z, z ∈ u.chartDomain 𝔓 i →
      Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i j) (u.cover z) * T z i = T z j)
    (U : Opens (ComplexPoint X)) (s t : (A).obj (op U)) :
    normalizedSection 𝔓 hT hshift hratio U (s + t) =
      normalizedSection 𝔓 hT hshift hratio U s + normalizedSection 𝔓 hT hshift hratio U t := by
  apply Subtype.ext
  funext z
  obtain ⟨i, hi⟩ := exists_chart_at 𝔓 (u := u) z.val
  let W := U ⊓ chart 𝔓 i
  let w : u.domain 0 W := ⟨z.val, ⟨z.2, hi⟩⟩
  change normalizedValue 𝔓 T U (s + t) z =
    normalizedValue 𝔓 T U s z + normalizedValue 𝔓 T U t z
  rw [normalizedValue_local 𝔓 hratio (inf_le_left : W ≤ U) i inf_le_right (s + t) w,
    normalizedValue_local 𝔓 hratio (inf_le_left : W ≤ U) i inf_le_right s w,
    normalizedValue_local 𝔓 hratio (inf_le_left : W ≤ U) i inf_le_right t w]
  unfold localValue
  rw [restrictSection_add, coefficient_add 𝔓 i (inf_le_right : W ≤ chart 𝔓 i)]
  exact add_mul _ _ _

private theorem normalizedSection_restrict
    (hT : ∀ j, Differentiable ℂ (fun z ↦ T z j))
    (hshift : ∀ l z, T (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) = e l z • T z)
    (hratio : ∀ i j z, z ∈ u.chartDomain 𝔓 i →
      Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i j) (u.cover z) * T z i = T z j)
    {U W : Opens (ComplexPoint X)} (h : W ≤ U)
    (s : (A).obj (op U)) (z : u.domain 0 W) :
    (normalizedSection 𝔓 hT hshift hratio W (restrictSection h s)).val z =
      (normalizedSection 𝔓 hT hshift hratio U s).val ⟨z.val, h z.2⟩ := by
  obtain ⟨i, hi⟩ := exists_chart_at 𝔓 (u := u) z.val
  let T' := W ⊓ chart 𝔓 i
  let w : u.domain 0 T' := ⟨z.val, ⟨z.2, hi⟩⟩
  let k : T' ≤ W := inf_le_left
  change normalizedValue 𝔓 T W (restrictSection h s) z =
    normalizedValue 𝔓 T U s ⟨z.val, h z.2⟩
  rw [normalizedValue_local 𝔓 hratio k i inf_le_right (restrictSection h s) w,
    normalizedValue_local 𝔓 hratio (k.trans h) i inf_le_right s w, restrictSection_comp]

private theorem normalizedSection_smul
    (hT : ∀ j, Differentiable ℂ (fun z ↦ T z j))
    (hshift : ∀ l z, T (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) = e l z • T z)
    (hratio : ∀ i j z, z ∈ u.chartDomain 𝔓 i →
      Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i j) (u.cover z) * T z i = T z j)
    (U : Opens (ComplexPoint X)) (g : (O).obj (op U))
    (s : (A).obj (op U)) (z : u.domain 0 U) :
    (normalizedSection 𝔓 hT hshift hratio U (g • s)).val z =
      scalarValue g ⟨u.cover (z.val + 0), z.2⟩ *
        (normalizedSection 𝔓 hT hshift hratio U s).val z := by
  obtain ⟨i, hi⟩ := exists_chart_at 𝔓 (u := u) z.val
  let W := U ⊓ chart 𝔓 i
  let w : u.domain 0 W := ⟨z.val, ⟨z.2, hi⟩⟩
  let k : W ≤ U := inf_le_left
  change normalizedValue 𝔓 T U (g • s) z =
    scalarValue g ⟨u.cover (z.val + 0), z.2⟩ * normalizedValue 𝔓 T U s z
  rw [normalizedValue_local 𝔓 hratio k i inf_le_right (g • s) w,
    normalizedValue_local 𝔓 hratio k i inf_le_right s w]
  unfold localValue
  rw [restrictSection_smul, coefficient_smul]
  exact mul_assoc _ _ _

end ThetaAmpleDegreeOneCoordinates

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

open ThetaAmpleDegreeOneCoordinates in
/-- **Cocycle coordinates from a homogeneous lift.** Let `𝔓` present `M` by sections `σ`, and let
`T` be an entire map from the cover to `ℂ^{N+1}` with `T (z + λ) = e λ z • T z`, whose entry `i`
does not vanish on the chart domain of `D₊(xᵢ)` and whose entries there are the coordinate ratios
`σ j / σ i` times entry `i`. Then the analytic line of `M` has cocycle coordinates for `e`: on the
chart `i` a section `τ` goes to `z ↦ (τ / σ i) (u.cover z) · T z i`. Source: Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), §§2.1 and 4.5 (factor of automorphy of a line bundle
from a lift of its projective embedding; citation not checked against the text); the gluing of
`ThetaReferencePresentationGluing.exists_factorCoordinates`. -/
theorem MarkedUniformization.nonempty_hasCocycleCoordinates_of_lift
    (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ} (𝔓 : M.ProjPresentation X.hom N)
    (T : b5_V (Fin u.rank → ℤ) u.filtration → Fin (N + 1) → ℂ)
    (e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (hT : ∀ j, Differentiable ℂ (fun z ↦ T z j))
    (hshift : ∀ l z, T (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) = e l z • T z)
    (hne : ∀ i z, z ∈ u.chartDomain 𝔓 i → T z i ≠ 0)
    (hratio : ∀ i j z, z ∈ u.chartDomain 𝔓 i →
      Point.evaluate (MarkedUniformization.chartOpen 𝔓 i) (MarkedUniformization.chartRatio 𝔓 i j) (u.cover z) * T z i = T z j) :
    Nonempty (HasCocycleCoordinates X M u e) :=
  ⟨{ sections := fun U ↦ AddEquiv.ofBijective
        (AddMonoidHom.mk' (normalizedSection 𝔓 hT hshift hratio U)
          (normalizedSection_add 𝔓 hT hshift hratio U))
        ⟨normalizedSection_injective 𝔓 hT hshift hne hratio U,
          normalizedSection_surjective 𝔓 hT hshift hne hratio U⟩
     restrict := fun h ↦ normalizedSection_restrict 𝔓 hT hshift hratio h
     smul := normalizedSection_smul 𝔓 hT hshift hratio }⟩

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.MarkedUniformization.chartLift_apply_self
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.MarkedUniformization.chartLift_overlap
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.MarkedUniformization.exists_chart_mem_chartDomain
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.MarkedUniformization.nonempty_hasCocycleCoordinates_of_lift
