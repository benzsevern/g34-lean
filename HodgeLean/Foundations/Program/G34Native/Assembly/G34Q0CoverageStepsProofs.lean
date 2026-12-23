module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperLocalMarkedPeriodDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperInverseChartsDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34Q0CoverageInputs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperLocalMarkedPeriodFiltration
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliWire1
import HodgeLean.Foundations.Library.QuotientDuality.LocalImmersionEvaluation
import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodImage
import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodNormalization
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4aReductionSteps

/-! # Proofs for the three G34 Q0 unit 8 steps
-/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Families
open Filter Set TopologicalSpace

namespace HodgeLean.Foundations.Program.G34Native.G34Q0Coverage

open G34PaperHmwc G34PaperModuli G34PaperLocalMarkedPeriod G34PaperInverseCharts

/-- The cover coordinates of a marking, followed by its cycle identification, give the
complexified cycle identification of the fixed lattice.
Source: Mathlib, `LinearMap.baseChange_comp`. -/
private theorem coordinates_then_lattice_baseChange {n : ℕ} {M : OrdinaryModel n}
    {K : WeilModel M} {D : MarkedFibres n} {hn : 3 ≤ n} {x : ComplexPoint (K.paper D)}
    (mark : PaperFibreMarking K D hn x) :
    b2_cplxMap (mark.coordinates.symm.trans mark.lattice).toAddMonoidHom ∘ₗ
        mark.coordinates.toIntLinearEquiv.toLinearMap.baseChange ℂ =
      mark.lattice.toIntLinearEquiv.toLinearMap.baseChange ℂ := by
  rw [b2_cplxMap, ← LinearMap.baseChange_comp]
  congr 1
  refine LinearMap.ext fun l ↦ ?_
  show mark.lattice (mark.coordinates.symm (mark.coordinates l)) = mark.lattice l
  rw [AddEquiv.symm_apply_apply]

/-- The complexification of a lattice identification is injective.
Source: Mathlib, `LinearMap.baseChange_comp` and `LinearMap.baseChange_id`. -/
private theorem baseChange_injective_of_addEquiv {L L' : Type} [AddCommGroup L]
    [AddCommGroup L'] (e : L ≃+ L') :
    Function.Injective (e.toIntLinearEquiv.toLinearMap.baseChange ℂ) := by
  let E : L ≃ₗ[ℤ] L' := e.toIntLinearEquiv
  have hcomp : E.symm.toLinearMap.baseChange ℂ ∘ₗ E.toLinearMap.baseChange ℂ = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    have hid : E.symm.toLinearMap ∘ₗ E.toLinearMap = LinearMap.id :=
      LinearMap.ext fun l ↦ E.symm_apply_apply l
    rw [hid, LinearMap.baseChange_id]
  refine Function.LeftInverse.injective (g := E.symm.toLinearMap.baseChange ℂ) fun z ↦ ?_
  rw [← LinearMap.comp_apply, hcomp, LinearMap.id_apply]

/-- Holomorphy into the analytification of a scheme follows from holomorphy of the composite
with an open immersion into the analytification of the target, for a continuous map.
Source: Serre, GAGA (1956), §2 (the analytification of an open subscheme is the open
subspace); `evaluate_openImmersion` and `f4_isHolFun_evaluate`. -/
private theorem isHom_of_comp_openImmersion {Z : Type} [TopologicalSpace Z]
    (S : an_ReducedSpace Z) {X Y : Over (Spec (CommRingCat.of ℂ))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (j : X ⟶ Y) [IsOpenImmersion j.left] (f : Z → ComplexPoint X) (hf : Continuous f)
    (hjf : an_IsHom S (f4_analytification Y) (Point.map j ∘ f)) :
    an_IsHom S (f4_analytification X) f := by
  refine G34PaperModuliA2W.isHom_of_affineEvaluations S X f hf fun U _ a ↦ ?_
  let V := j.left ''ᵁ U
  let s := (j.left.appIso U).inv a
  have h := hjf.2 _ (Point.isOpen_overOpen V) _ (f4_isHolFun_evaluate Y V s)
  have hsub : f ⁻¹' Point.overOpen U ⊆ (Point.map j ∘ f) ⁻¹' Point.overOpen V := by
    intro z hz
    show j.left (f z).underlying ∈ j.left ''ᵁ U
    exact Set.mem_image_of_mem _ hz
  have h' := anb_isHolFun_restrict S.atlas hsub h
  have heq : (fun z : f ⁻¹' Point.overOpen U ↦ Point.evaluate U a (f z)) =
      fun z : f ⁻¹' Point.overOpen U ↦ Point.evaluate V s (Point.map j (f z)) :=
    funext fun z ↦ (HodgeLean.Foundations.QuotientDuality.evaluate_openImmersion j U a (f z)).symm
  rw [heq]
  exact h'

/-- Proofs for a normalized marking at the classifying point of a period, read back by
every chart through that marking.
Source: G34 v1.5, §2.1 `subsec:moduli` and Lemma `lem:constancy`, TeX 149–150 and 209–214
(checked against source). -/
theorem paperPoint_exists_normalizedMarking_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] (m : wtr_Domain 4) :
    ∃ seed : PaperFibreMarking K D hn (K.paperPoint D hc m),
      ∀ (U : Opens (ComplexPoint (K.paper D))) (hm : K.paperPoint D hc m ∈ U)
        (C : PaperLocalMarkedPeriodChart K D hn U ⟨K.paperPoint D hc m, hm⟩ seed),
        C.period ⟨K.paperPoint D hc m, hm⟩ = m := by
  obtain ⟨seed, hseed⟩ := paperPoint_exists_periodMarking K D hn hc m
  refine ⟨seed, fun U hm C ↦ ?_⟩
  have hlat : (C.fibre ⟨K.paperPoint D hc m, hm⟩).lattice = seed.lattice := by
    refine AddEquiv.ext fun l ↦ ?_
    exact (C.continued ⟨K.paperPoint D hc m, hm⟩ l).trans (AddEquiv.apply_symm_apply _ _)
  have hF := (C.fibre ⟨K.paperPoint D hc m, hm⟩).filtration_map_eq_abelianF
  have hS := seed.filtration_map_eq_abelianF
  dsimp only at hF hS
  rw [C.graph ⟨K.paperPoint D hc m, hm⟩, ← Submodule.map_comp,
    coordinates_then_lattice_baseChange, hlat] at hF
  rw [hseed, ← Submodule.map_comp, coordinates_then_lattice_baseChange] at hS
  have hfilt : BoundaryPeriodTorus.filtration (C.period ⟨K.paperPoint D hc m, hm⟩) =
      BoundaryPeriodTorus.filtration m :=
    Submodule.map_injective_of_injective (baseChange_injective_of_addEquiv seed.lattice)
      (hF.trans hS.symm)
  exact weil_period_coordinate_unique (weil_period_normalization 3 1)
    (weil_period_normalization_ne 3 1 (by norm_num)) hfilt

/-- Proofs for the Weil-pair isomorphism between the period pair of a chart value and
the presenting pair of the continued marking.
Source: G34 v1.5, Definition `def:weiltype` and §2.1 `subsec:moduli`, TeX 139–141 and
149–151 (checked against source). -/
theorem localMarkedPeriodChart_weilIso_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] {U : Opens (ComplexPoint (K.paper D))}
    {y : U} {seed : PaperFibreMarking K D hn y.val}
    (C : PaperLocalMarkedPeriodChart K D hn U y seed) (b : U) :
    WeilModuli.WeilStructure.Iso (objPair D.obj D.thetaType D.w (C.period b)).2
      (C.fibre b).presentation.pair.2 :=
  objPair_weilIso_of_periodMarking K D hn (C.fibre b) (C.period b) (C.graph b)

/-- Proofs for holomorphy of the exact classifying map into the analytification.
Source: G34 v1.5, §2.1 `subsec:moduli` and proof of Theorem `thm:transfer`, TeX 149–151 and
369–370 (checked against source). -/
theorem paperPoint_analytification_isHom_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] :
    an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) (wtr_Domain 4))
      (f4_analytification (K.paper D)) (K.paperPoint D hc) := by
  haveI : IsFinite K.forget := K.finite
  haveI : IsSeparated M.πM := M.separated
  haveI : QuasiCompact M.πM := M.quasiCompact
  haveI : LocallyOfFinitePresentation M.πM := M.finitePresentation
  haveI : LocallyOfFiniteType (Over.mk K.πK).hom := by
    change LocallyOfFiniteType K.πK
    rw [← K.forget_over]
    infer_instance
  haveI : QuasiCompact (Over.mk K.πK).hom := by
    change QuasiCompact K.πK
    rw [← K.forget_over]
    infer_instance
  haveI : IsSeparated (Over.mk K.πK).hom := by
    change IsSeparated K.πK
    rw [← K.forget_over]
    infer_instance
  let ι := (paperModuliOpens K.ptK D.obj D.thetaType D.w).ι
  let j : K.paper D ⟶ Over.mk K.πK := Over.homMk ι rfl
  haveI : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion ι)
  have hfac : Point.map j ∘ K.paperPoint D hc = weilClassifyingMap K.ptK D.obj D.thetaType D.w := by
    funext m
    apply Over.OverMorphism.ext
    change (K.paperPoint D hc m).left ≫ ι = (weilClassifyingMap K.ptK D.obj D.thetaType D.w m).left
    simp only [WeilModel.paperPoint, paperModuliClassifyingMap, Over.homMk_left, ι,
      IsOpenImmersion.lift_fac]
  have hcont : Continuous (K.paperPoint D hc) :=
    continuous_paperModuliClassifyingMap_of_continuous K.ptK D.obj D.thetaType D.w _ hc
  refine isHom_of_comp_openImmersion _ j (K.paperPoint D hc) hcont ?_
  rw [hfac]
  exact weilClassifyingMap_analytification_isHom K D hn hc

end HodgeLean.Foundations.Program.G34Native.G34Q0Coverage
