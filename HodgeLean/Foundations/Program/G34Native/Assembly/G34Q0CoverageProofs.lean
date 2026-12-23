module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperLocalMarkedPeriodDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperInverseChartsDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperFamilyInversion
import HodgeLean.Foundations.Program.G34Native.Assembly.G34Q0CoverageSteps
import HodgeLean.Foundations.Library.Families.ComplexRosatiSlice
import HodgeLean.Foundations.Library.Families.SmoothPullbackAnalyticMaps
import HodgeLean.Foundations.Port.AlgebraicGeometry.ComplexPoint.SmoothConnected
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isIntegral_of_smooth_of_preconnectedSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Proofs for the marked G34 origin component
-/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Families
open Filter Set TopologicalSpace
open scoped CategoryTheory.MonObj ContDiff Manifold Topology

namespace HodgeLean.Foundations.Program.G34Native.G34Q0Coverage

open G34PaperHmwc G34PaperModuli G34PaperLocalMarkedPeriod G34PaperInverseCharts

local notation "B" => wtr_Domain 4
local notation "V" => (Fin (4 ^ 2) → ℂ)

/-- Connectedness on the complex points of the smooth origin component.
Source: G34 v1.5, §2.1 and proof of `thm:transfer`, TeX 149–150 and 371
(checked against source), and `AlgebraicGeometry.ComplexPoint.connectedSpace`. -/
theorem paperComponent_connectedSpace_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [Smooth (K.paper D).hom] [IsSeparated (K.paper D).hom] :
    ConnectedSpace (ComplexPoint (K.paper D)) := by
  let X := K.paper D
  let x₀ : K.K := (weilClassifyingMap K.ptK D.obj D.thetaType D.w
    ⟨0, wtr_zero_mem 4⟩).left (IsLocalRing.closedPoint ℂ)
  letI : ConnectedSpace X.left :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := x₀))
  letI : IsIntegral X.left := isIntegral_of_smooth_of_preconnectedSpace X.hom
  letI : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  exact ComplexPoint.connectedSpace X

/-- Symmetry of the retained line after transport to the actual paper fibre.
Source: G34 v1.5, §2.1, TeX 149–150 (checked against source), with
`WeilStructure.symmetric`, `PaperFibrePresentation.fibreIso` and the inversion transport
from `gluedFamily_fibreIso_spec`. -/
theorem paperFibrePresentation_isSymmetric_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (x : ComplexPoint (K.paper D)) (P : PaperFibrePresentation K D x) : P.IsSymmetric hn := by
  let f := (P.fibreIso hn).hom.left
  let ν := ι[paperFibre K D hn x].left
  let ν' := Polarisation.negMor P.pair.1.val.f P.pair.1.val.L
  let L := P.pair.1.val.pol
  have h : ν ≫ f = f ≫ ν' :=
    G34PaperFamilyFibreComparison.paperFibrePresentation_gluedFamily_inversion K D hn x P
  obtain ⟨s⟩ := ComplexRosatiUnits.nonempty_iso_of_locIsoOnBase_field
    P.pair.1.val.f P.pair.2.symmetric
  let hL := congrArg (fun g ↦ (Scheme.Modules.pullback g).obj L) h
  exact ⟨(Scheme.Modules.pullbackComp ν f).app L ≪≫ eqToIso hL ≪≫
    ((Scheme.Modules.pullbackComp f ν').app L).symm ≪≫ (Scheme.Modules.pullback f).mapIso s⟩

/-- The target manifold atlas and its two holomorphic identity maps.
Source: G34 v1.5, §2.1, TeX 149–150 (checked against source), and
`f4_isHolFun_iff_contMDiffOn`. -/
theorem paperComponent_targetAtlas_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] [SmoothOfRelativeDimension (4 ^ 2) (K.paper D).hom] :
    ∃ A : PaperInverseManifoldAtlas (ComplexPoint (K.paper D)),
      an_IsHom (f4_analytification (K.paper D)) A.analyticSpace id ∧
        an_IsHom A.analyticSpace (f4_analytification (K.paper D)) id := by
  let X := K.paper D
  let A : PaperInverseManifoldAtlas (ComplexPoint X) :=
    ⟨inferInstance, inferInstance, f4_t2Space X, f4_secondCountable X⟩
  have hAtlas := f4_atlas_isAnalytic X (f4_covers X)
  exact ⟨A,
    AnalytificationAn3.f4ToManifold_isHom X (4 ^ 2) (f4_covers X)
      (f4_t2Space X) (f4_secondCountable X) hAtlas,
    AnalytificationAn3.manifoldToF4_isHom X (4 ^ 2) (f4_covers X)
      (f4_t2Space X) (f4_secondCountable X) hAtlas⟩

private theorem paperLocalChart_classifies {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] {U : Opens (ComplexPoint (K.paper D))}
    {y : U} {seed : PaperFibreMarking K D hn y.val}
    (C : PaperLocalMarkedPeriodChart K D hn U y seed) (b : U) :
    K.paperPoint D hc (C.period b) = b.val := by
  let i := (paperModuliOpens K.ptK D.obj D.thetaType D.w).ι
  have h := K.fine.pt_iso ℂ (𝟙 _) (objPair D.obj D.thetaType D.w (C.period b))
    (C.fibre b).presentation.pair (localMarkedPeriodChart_weilIso K D hn C b)
  apply Over.OverMorphism.ext
  apply (cancel_mono i).mp
  calc
    (K.paperPoint D hc (C.period b)).left ≫ i =
        (K.ptK ℂ (𝟙 _) (objPair D.obj D.thetaType D.w (C.period b))).1 := by
      simp only [WeilModel.paperPoint, paperModuliClassifyingMap, Over.homMk_left, i,
        IsOpenImmersion.lift_fac, weilClassifyingMap]
    _ = (K.ptK ℂ (𝟙 _) (C.fibre b).presentation.pair).1 := congrArg Subtype.val h
    _ = b.val.left ≫ i := (C.fibre b).presentation.classifies

private theorem normalizedMarking_everywhere {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom]
    (hconn : ConnectedSpace (ComplexPoint (K.paper D)))
    (hchart : ∀ x, paperFamily_hasLocalMarkedPeriodChart_target K D hn x)
    (x₀ : ComplexPoint (K.paper D)) (seed₀ : PaperFibreMarking K D hn x₀) :
    ∀ x, Nonempty (PaperFibreMarking K D hn x) := by
  letI := hconn
  let A : Set (ComplexPoint (K.paper D)) := {x | Nonempty (PaperFibreMarking K D hn x)}
  have hlocal (x : ComplexPoint (K.paper D)) :
      ∃ U : Opens (ComplexPoint (K.paper D)), x ∈ U ∧ ∀ y ∈ U, (y ∈ A ↔ x ∈ A) := by
    obtain ⟨U, hx, _, charts⟩ := hchart x
    refine ⟨U, hx, fun y hy ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨seed⟩
      obtain ⟨C⟩ := charts ⟨y, hy⟩ seed
      exact ⟨C.fibre ⟨x, hx⟩⟩
    · rintro ⟨seed⟩
      obtain ⟨C⟩ := charts ⟨x, hx⟩ seed
      exact ⟨C.fibre ⟨y, hy⟩⟩
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hm, heq⟩ := hlocal x
    exact mem_of_superset (U.isOpen.mem_nhds hm) (fun y hy ↦ (heq y hy).mpr hx)
  have hclosed : IsClosed A := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hm, heq⟩ := hlocal x
    exact mem_of_superset (U.isOpen.mem_nhds hm)
      (fun y hy hyA ↦ hx ((heq y hy).mp hyA))
  have hA := (show IsClopen A from ⟨hclosed, hopen⟩).eq_univ ⟨x₀, ⟨seed₀⟩⟩
  intro x
  show x ∈ A
  rw [hA]
  exact Set.mem_univ x

/-- Continue the normalized marked lattice type across the whole origin component.
Source: G34 v1.5, §2.1, `lem:constancy` and proof of `thm:transfer`,
TeX 149–150, 209–214 and 369–371 (checked against source). -/
theorem paperPoint_surjective_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom]
    (hconn : ConnectedSpace (ComplexPoint (K.paper D)))
    (hchart : ∀ x, paperFamily_hasLocalMarkedPeriodChart_target K D hn x) :
    Function.Surjective (K.paperPoint D hc) := by
  let m₀ : B := ⟨0, wtr_zero_mem 4⟩
  obtain ⟨seed₀, _⟩ := paperPoint_exists_normalizedMarking K D hn hc m₀
  have hmarks := normalizedMarking_everywhere K D hn hconn hchart (K.paperPoint D hc m₀) seed₀
  intro x
  obtain ⟨seed⟩ := hmarks x
  obtain ⟨U, hx, _, charts⟩ := hchart x
  obtain ⟨C⟩ := charts ⟨x, hx⟩ seed
  exact ⟨C.period ⟨x, hx⟩, paperLocalChart_classifies K D hn hc C ⟨x, hx⟩⟩

private theorem contDiffAt_chartExpression {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V X] [ChartedSpace V Y] {p : X → Y} {x : X}
    (hp : ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, V) ω p x) :
    ContDiffAt ℂ ω (chartAt V (p x) ∘ p ∘ (chartAt V x).symm) (chartAt V x x) := by
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, Set.range_id,
    contDiffWithinAt_univ] using (contMDiffAt_iff.mp hp).2

private theorem analyticSection_openPartialHomeomorph {Y : Type} [TopologicalSpace Y]
    [ChartedSpace V Y] (p : Y → B) (q : B → Y) {U : Set Y} (hU : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℂ, V) 𝓘(ℂ, V) ω p U)
    (hq : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω q) (hr : EqOn (q ∘ p) id U)
    {x : Y} (hx : x ∈ U) :
    ∃ e : OpenPartialHomeomorph Y B, x ∈ e.source ∧ e.source ⊆ U ∧ EqOn p e e.source := by
  let a := chartAt V x
  let b := chartAt V (p x)
  let F := b ∘ p ∘ a.symm
  let G := a ∘ q ∘ b.symm
  have ha : x ∈ a.source := mem_chart_source V x
  have hb : p x ∈ b.source := mem_chart_source V (p x)
  have hpa := hp.contMDiffAt (hU.mem_nhds hx)
  have hF : ContDiffAt ℂ ω F (a x) := contDiffAt_chartExpression hpa
  have hFa : F (a x) = b (p x) := congrArg (b ∘ p) (a.left_inv ha)
  have hqp : q (p x) = x := hr hx
  have hG : ContDiffAt ℂ ω G (F (a x)) := by
    rw [hFa]
    have h := contDiffAt_chartExpression (hq.contMDiffAt (x := p x))
    rw [hqp] at h
    exact h
  have haSymm : ContinuousAt a.symm (a x) :=
    a.continuousOn_symm.continuousAt (a.open_target.mem_nhds (a.map_source ha))
  have haU : ∀ᶠ v in 𝓝 (a x), a.symm v ∈ U := haSymm.preimage_mem_nhds (by
    rw [a.left_inv ha]
    exact hU.mem_nhds hx)
  have hpAt : ContinuousAt p (a.symm (a x)) := by
    rw [a.left_inv ha]
    exact hpa.continuousAt
  have hab : ∀ᶠ v in 𝓝 (a x), p (a.symm v) ∈ b.source :=
    (hpAt.comp haSymm).preimage_mem_nhds (by
      change b.source ∈ 𝓝 (p (a.symm (a x)))
      rw [a.left_inv ha]
      exact b.open_source.mem_nhds hb)
  have hleft : G ∘ F =ᶠ[𝓝 (a x)] id := by
    filter_upwards [a.open_target.mem_nhds (a.map_source ha), haU, hab] with v hv hvU hvb
    change a (q (b.symm (b (p (a.symm v))))) = v
    rw [b.left_inv hvb]
    change a ((q ∘ p) (a.symm v)) = v
    rw [hr hvU]
    exact a.right_inv hv
  let dF := fderiv ℂ F (a x)
  let dG := fderiv ℂ G (F (a x))
  have hcomp : dG.comp dF = ContinuousLinearMap.id ℂ V := by
    have hF' : HasFDerivAt F dF (a x) := (hF.differentiableAt (by simp)).hasFDerivAt
    have hG' : HasFDerivAt G dG (F (a x)) := (hG.differentiableAt (by simp)).hasFDerivAt
    exact ((hG'.comp (a x) hF').congr_of_eventuallyEq hleft.symm).unique (hasFDerivAt_id _)
  have hinj : Function.Injective dF :=
    (show Function.LeftInverse dG dF from fun v ↦ DFunLike.congr_fun hcomp v).injective
  have hbij : Function.Bijective dF.toLinearMap :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := dF.toLinearMap)).mp hinj⟩
  let dE : V ≃L[ℂ] V := (LinearEquiv.ofBijective dF.toLinearMap hbij).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt F (dE : V →L[ℂ] V) (a x) := by
    have heq : (dE : V →L[ℂ] V) = dF := by
      ext v
      rfl
    rw [heq]
    exact hF.analyticAt.hasStrictFDerivAt
  let E := hstrict.toOpenPartialHomeomorph
  have hE : (E : V → V) = F := hstrict.toOpenPartialHomeomorph_coe
  have hW : IsOpen (U ∩ p ⁻¹' b.source) :=
    hp.continuousOn.isOpen_inter_preimage hU b.open_source
  let e := ((a.trans E).trans b.symm).restrOpen _ hW
  refine ⟨e, ⟨⟨⟨ha, hstrict.mem_toOpenPartialHomeomorph_source⟩, ?_⟩, hx, hb⟩,
    fun _ hy ↦ hy.2.1, ?_⟩
  · change E (a x) ∈ b.target
    rw [hE, hFa]
    exact b.map_source hb
  · intro y hy
    change p y = b.symm (E (a y))
    rw [hE]
    change p y = b.symm (b (p (a.symm (a y))))
    rw [a.left_inv hy.1.1.1, b.left_inv hy.2.2]

/-- The analytic local inverse contract for the exact classifying map.
Source: G34 v1.5, §2.1 and proof of `thm:transfer`, TeX 149–150 and 369–371
(checked against source). -/
theorem paperPoint_hasAnalyticLocalInverses_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom]
    (htarget : ∃ A : PaperInverseManifoldAtlas (ComplexPoint (K.paper D)),
      an_IsHom (f4_analytification (K.paper D)) A.analyticSpace id ∧
        an_IsHom A.analyticSpace (f4_analytification (K.paper D)) id)
    (hchart : ∀ x, paperFamily_hasLocalMarkedPeriodChart_target K D hn x) :
    HolomorphicPullback.HasAnalyticLocalInverses
      (an_manifoldSpace V B) (f4_analytification (K.paper D)) (K.paperPoint D hc) := by
  classical
  let Y := ComplexPoint (K.paper D)
  let T := f4_analytification (K.paper D)
  let S := an_manifoldSpace V B
  let q := K.paperPoint D hc
  have hq : an_IsHom S T q := paperPoint_analytification_isHom K D hn hc
  refine ⟨hq, ?_⟩
  obtain ⟨A, hTM, hMT⟩ := htarget
  letI : ChartedSpace V Y := A.charted
  letI : IsManifold 𝓘(ℂ, V) ω Y := A.manifold
  letI : T2Space Y := A.hausdorff
  letI : SecondCountableTopology Y := A.secondCountable
  let N := an_manifoldSpace V Y
  have hTM' : an_IsHom T N id := hTM
  have hMT' : an_IsHom N T id := hMT
  have hqM : an_IsHom S N q := anrem_isHom_comp S T N hq hTM'
  have hqDiff : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω q :=
    (an_manifold_isHom_iff q).mp hqM
  intro m
  obtain ⟨seed, hseed⟩ := paperPoint_exists_normalizedMarking K D hn hc m
  obtain ⟨U, hm, _, charts⟩ := hchart (q m)
  obtain ⟨C⟩ := charts ⟨q m, hm⟩ seed
  let p (x : Y) := if hx : x ∈ U then C.period ⟨x, hx⟩ else m
  have hpC (x : U) : p x.val = C.period x := dif_pos x.2
  have hpm : p (q m) = m := (hpC ⟨q m, hm⟩).trans (hseed U hm C)
  have hr : EqOn (q ∘ p) id U := by
    intro x hx
    change q (p x) = x
    exact (congrArg q (hpC ⟨x, hx⟩)).trans
      (paperLocalChart_classifies K D hn hc C ⟨x, hx⟩)
  have hUMT : an_IsHom (anrem_openSpace N U.isOpen) (anrem_openSpace T U.isOpen)
      (id : U → U) :=
    anrem_isHom_openSpace N T hMT' U.isOpen U.isOpen (fun _ hx ↦ hx)
  have hpHom : an_IsHom (anrem_openSpace N U.isOpen) S (fun x : U ↦ p x.val) := by
    rw [show (fun x : U ↦ p x.val) = C.period from funext hpC]
    exact anrem_isHom_comp (anrem_openSpace N U.isOpen) (anrem_openSpace T U.isOpen)
      S hUMT C.holomorphic
  have hpDiff : ContMDiffOn 𝓘(ℂ, V) 𝓘(ℂ, V) ω p U :=
    SmoothPullbackAtlas.contMDiffOn_of_open_isHom U.isOpen p hpHom
  obtain ⟨e, hmem, hsub, heq⟩ :=
    analyticSection_openPartialHomeomorph p q U.isOpen hpDiff hqDiff hr hm
  have he0 : e (q m) = m := (heq hmem).symm.trans hpm
  refine ⟨e.symm, he0 ▸ e.map_source hmem, ?_, ?_⟩
  · intro t ht
    have hsrc := e.map_target ht
    have hpr : p (e.symm t) = t := (heq hsrc).trans (e.right_inv ht)
    calc
      q t = q (p (e.symm t)) := congrArg q hpr.symm
      _ = e.symm t := hr (hsub hsrc)
  · change an_IsHom (anrem_openSpace T e.open_source) S (fun y : e.source ↦ e y)
    have hId : an_IsHom (anrem_openSpace T e.open_source) (anrem_openSpace N e.open_source)
        (id : e.source → e.source) :=
      anrem_isHom_openSpace T N hTM' e.open_source e.open_source (fun _ hy ↦ hy)
    have hp' := SmoothPullbackAtlas.open_isHom_of_contMDiffOn e.open_source p (hpDiff.mono hsub)
    rw [show (fun y : e.source ↦ e y) = (fun y : e.source ↦ p y) from
      funext fun y ↦ (heq y.2).symm]
    exact anrem_isHom_comp (anrem_openSpace T e.open_source) (anrem_openSpace N e.open_source)
      S hId hp'

#print axioms paperComponent_connectedSpace_aux
#print axioms paperFibrePresentation_isSymmetric_aux
#print axioms paperComponent_targetAtlas_aux
#print axioms paperPoint_surjective_aux
#print axioms paperPoint_hasAnalyticLocalInverses_aux

end HodgeLean.Foundations.Program.G34Native.G34Q0Coverage
