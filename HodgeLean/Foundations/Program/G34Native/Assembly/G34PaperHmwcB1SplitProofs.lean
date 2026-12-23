module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB1B4Defs
import HodgeLean.Adapters.DegreeOneLatticeLoops
import HodgeLean.Foundations.Library.Hilbert.ComplexPointsPullback
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cPointed
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PresentationChernIsomorphism
import HodgeLean.Foundations.Library.BaseChange.ProjectivePresentationBaseChange
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceBaseChange
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceComparison
import HodgeLean.Foundations.Library.ChernWhitney.LineChernAnalytificationSteps
import HodgeLean.Foundations.Library.Families.FramedIsPullbackTransport
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts

/-! # Proof of the three B1 chart steps -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular CategoryTheory
open CategoryTheory.Limits GoodReductionJacobian Topology TopologicalSpace
open HodgeLean.Adapters HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.B1SplitProofs

open BoundaryPeriodTorus B1B4

local notation "F" => boundary_g34_universalFamily
local notation "B" => wtr_Domain 4
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "CSpec" => Spec (CommRingCat.of ℂ)

theorem exists_chartChernClass_aux {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B}
    (D : AffineFamily C U) :
    ∃ c : Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (D.X.f ≫ D.s)))) 2,
      ∀ w : U, cohomologyMap ℚ 2 (TopCat.ofHom
        ⟨Point.map (chartGraphFibre D w), Point.continuous_map (chartGraphFibre D w)⟩) c =
          transportedFibreChernClass C w.val := by
  -- The coefficient algebra of the chart and the base change of projective space.
  let : Algebra ℂ D.S := (Spec.preimage D.s).hom.toAlgebra
  have hs : Spec.map (CommRingCat.ofHom (algebraMap ℂ D.S)) = D.s := Spec.map_preimage D.s
  have sq := ProjSpace.coefficientExtension_isPullback ℂ D.S G34PaperModuliA2W.g34N
  -- The frame line is the twisting sheaf pulled back along the frame map and base change.
  obtain ⟨P', -, hP'map, -⟩ :=
    (ProjSpace.twistingSheafPresentation ℂ G34PaperModuliA2W.g34N).exists_baseChange_of_isPullback sq
  have hP' : P'.toProj = 𝟙 _ :=
    sq.hom_ext (hP'map.trans ((Category.comp_id _).trans (Category.id_comp _).symm))
      (P'.toProj_π.trans (Category.id_comp _).symm)
  obtain ⟨Q, -, hQ⟩ := P'.exists_projPresentation_pullback_sigma_eq_toProj_eq D.X.frame.toProj
  obtain ⟨eP⟩ := Library.Families.FramedIsPullbackTransport.nonempty_iso_of_toProj_eq_of_eq
    D.X.frame.toProj_π.symm D.X.frame Q (by rw [hQ, hP', Category.comp_id])
  -- The frame map to the compact projective space over ℂ.
  have he : (ProjSpace.projectiveSpaceIso ℂ G34PaperModuliA2W.g34N).inv ≫
      ProjectiveSpace.toBase (Fin (G34PaperModuliA2W.g34N + 1)) CSpec = ProjSpace.π ℂ G34PaperModuliA2W.g34N := by
    rw [Iso.inv_comp_eq, ProjSpace.projectiveSpaceIso_hom_π]
  generalize ProjSpace.projectiveSpaceIso ℂ G34PaperModuliA2W.g34N = e at he
  have hg : (D.X.frame.toProj ≫ ProjSpace.map ℂ D.S G34PaperModuliA2W.g34N ≫ e.inv) ≫
      ProjectiveSpace.toBase (Fin (G34PaperModuliA2W.g34N + 1)) CSpec = D.X.f ≫ D.s := by
    rw [Category.assoc, Category.assoc, he, sq.w, ← Category.assoc, D.X.frame.toProj_π, hs]
  obtain ⟨g, hgl⟩ : ∃ g : Over.mk (D.X.f ≫ D.s) ⟶
      Over.mk (ProjectiveSpace.toBase (Fin (G34PaperModuliA2W.g34N + 1)) CSpec),
      g.left = D.X.frame.toProj ≫ ProjSpace.map ℂ D.S G34PaperModuliA2W.g34N ≫ e.inv :=
    ⟨Over.homMk _ hg, rfl⟩
  -- One class on projective space, through the supplier.
  obtain ⟨c, hc⟩ := Library.ChernWhitney.exists_rationalChernClass_on_compact_pullback
    (Z := Over.mk (ProjectiveSpace.toBase (Fin (G34PaperModuliA2W.g34N + 1)) CSpec))
    ((Library.Families.ThetaAmpleComparison.lineOfInvertible
      (ProjSpace.isInvertible_twistingSheaf ℂ G34PaperModuliA2W.g34N)).pullback e.hom)
    (ContinuousMap.id (ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (G34PaperModuliA2W.g34N + 1)) CSpec))))
  refine ⟨cohomologyMap ℚ 2 (TopCat.ofHom ⟨Point.map g, Point.continuous_map g⟩) c, fun w => ?_⟩
  obtain ⟨eL⟩ := D.line w
  have hw := hc ((F).univ w.val).X (chartGraphFibre D w ≫ g)
    ((⟨Point.map g, Point.continuous_map g⟩ :
        C(ComplexPoint (Over.mk (D.X.f ≫ D.s)),
          ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (G34PaperModuliA2W.g34N + 1)) CSpec)))).comp
      ⟨Point.map (chartGraphFibre D w), Point.continuous_map (chartGraphFibre D w)⟩)
    (fun _ => rfl)
  refine (LinearMap.congr_fun (cohomologyMap_comp ℚ 2
    (TopCat.ofHom ⟨Point.map (chartGraphFibre D w), Point.continuous_map (chartGraphFibre D w)⟩)
    (TopCat.ofHom ⟨Point.map g, Point.continuous_map g⟩)) c).symm.trans (hw.trans ?_)
  -- The pulled back twisting sheaf is the transported line on the fibre.
  have hcg : (chartGraphFibre D w).left = (C.objIso w.val).inv.left ≫ D.fibre w := rfl
  have hcomp : (chartGraphFibre D w ≫ g).left ≫ e.hom =
      (C.objIso w.val).inv.left ≫ D.fibre w ≫ D.X.frame.toProj ≫ ProjSpace.map ℂ D.S G34PaperModuliA2W.g34N := by
    rw [Over.comp_left, hgl, hcg]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let O1 := ProjSpace.twistingSheaf ℂ G34PaperModuliA2W.g34N
  let eM : (Scheme.Modules.pullback (chartGraphFibre D w ≫ g).left).obj
        ((Scheme.Modules.pullback e.hom).obj O1) ≅
      (Scheme.Modules.pullback (C.objIso w.val).inv.left).obj (C.obj w.val).pol :=
    (Scheme.Modules.pullbackComp (chartGraphFibre D w ≫ g).left e.hom).app O1 ≪≫
      eqToIso (congrArg (fun h => (Scheme.Modules.pullback h).obj O1) hcomp) ≪≫
      ((Scheme.Modules.pullbackComp (C.objIso w.val).inv.left
        (D.fibre w ≫ D.X.frame.toProj ≫ ProjSpace.map ℂ D.S G34PaperModuliA2W.g34N)).app O1).symm ≪≫
      (Scheme.Modules.pullback (C.objIso w.val).inv.left).mapIso
        (((Scheme.Modules.pullbackComp (D.fibre w)
          (D.X.frame.toProj ≫ ProjSpace.map ℂ D.S G34PaperModuliA2W.g34N)).app O1).symm ≪≫
        (Scheme.Modules.pullback (D.fibre w)).mapIso
          (eP ≪≫ (Scheme.Modules.pullbackComp D.X.frame.toProj
            (ProjSpace.map ℂ D.S G34PaperModuliA2W.g34N)).app O1).symm ≪≫ eL)
  exact congrArg (cupComparison _ 2) (rationalChernClass_analyticLine_iso _
    (AnalyticPullback.analytifiedLine _ ((Library.Families.ThetaAmpleComparison.lineOfInvertible
      (ProjSpace.isInvertible_twistingSheaf ℂ G34PaperModuliA2W.g34N)).pullback e.hom |>.pullback
        (chartGraphFibre D w ≫ g).left))
    (AnalyticPullback.analytifiedLine _ (C.transportedLine w.val))
    ((analytifyModules _).mapIso eM))

theorem fibreIso_markedPeriodTorus_aux {n : ℕ} {hn : 3 ≤ n} {C : Cover hn}
    (P : MarkedProduct C) (hT : GraphTransport C P) (m : B) (l v : Λ)
    (t : UnitAddTorus (Fin 2)) :
    let X₀ := ((F).univ origin).X
    let marking₀ := weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ
      boundary_g34_universalFamily_fibres origin
    let X := ((F).univ m).X
    let marking := weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ
      boundary_g34_universalFamily_fibres m
    Point.map (C.fibreIso m).hom
        (P.mark.fibre m (bh8_periodTorus X₀ (marking₀ l) (marking₀ v) 0 t)) =
      bh8_periodTorus X (marking l) (marking v) 0 t := by
  intro X₀ marking₀ X marking
  let e := C.fibreIso m
  have hφ1 : P.mark.fibre m 1 = 1 := by
    let p := P.mark.fibre m 1
    have hid : p * p = p := (P.mul m 1 1).symm.trans (congrArg (P.mark.fibre m) (one_mul 1))
    exact mul_left_cancel (a := p) (hid.trans (mul_one p).symm)
  have hg0 (m' : B) (l' : Λ) : graphPeriodPoint m' 0 l' = 1 := by
    let V := (F).univ m'
    rw [graphPeriodPoint_eq_abelianLatticeLoop]
    change Additive.toMul (oneParameterSubgroup V.X (dim V.X.left) _ 0) = Additive.toMul 0
    exact congrArg Additive.toMul (map_zero _)
  have hψ1 : Point.map e.hom 1 = 1 := by
    have h := hT m 0 0
    rw [hg0, hg0, hφ1] at h
    exact h
  -- Rigidity: the pointed fibre comparison is a homomorphism.
  have hmon : IsMonHom e.hom := by
    let e' := (Over.forget CSpec).mapIso e
    have : IsIso e.hom.left := e'.isIso_hom
    have : IsIso e.inv.left := e'.isIso_inv
    have : IsIntegral (b1_complexFiber C.family (C.lift m)).total.left :=
      IsIntegral.of_isIso e.inv.left
    have : Smooth (b1_complexFiber C.family (C.lift m)).total.hom := by
      rw [← Over.w e.hom]
      infer_instance
    have : IsProjective (b1_complexFiber C.family (C.lift m)).total.hom := P.projective m
    exact G34PaperModuliU4cPointed.isMonHom_of_pointed e.hom hψ1
  have hmul (x y : ComplexPoint (b1_complexFiber C.family (C.lift m)).total) :
      Point.map e.hom (x * y) = Point.map e.hom x * Point.map e.hom y := by
    change (x * y) ≫ e.hom = (x ≫ e.hom) * (y ≫ e.hom)
    rw [MonObj.mul_comp]
  let g : ComplexPoint X₀ →* ComplexPoint X :=
    (MonoidHom.mk' (Point.map e.hom) hmul).comp (MonoidHom.mk' (P.mark.fibre m) (P.mul m))
  have hL (l' : Λ) (q : UnitAddCircle) :
      g (abelianLatticeLoop X₀ (marking₀ l') q) = abelianLatticeLoop X (marking l') q := by
    refine Quotient.inductionOn q ?_
    intro r
    exact (congrArg (fun z ↦ Point.map e.hom (P.mark.fibre m z))
      (graphPeriodPoint_eq_abelianLatticeLoop origin r l').symm).trans
        ((hT m r l').trans (graphPeriodPoint_eq_abelianLatticeLoop m r l'))
  have hexp₀ : abelianExp X₀ 0 = 1 := by
    change (complexExponential X₀ (dim X₀.left) 0).toMul = 1
    rw [complexExponential_zero]
    rfl
  have hexp : abelianExp X 0 = 1 := by
    change (complexExponential X (dim X.left) 0).toMul = 1
    rw [complexExponential_zero]
    rfl
  change g (abelianExp X₀ 0 * abelianLatticeLoop X₀ (marking₀ l) (t 0) *
      abelianLatticeLoop X₀ (marking₀ v) (t 1)) =
    abelianExp X 0 * abelianLatticeLoop X (marking l) (t 0) * abelianLatticeLoop X (marking v) (t 1)
  rw [map_mul, map_mul, hL, hL, hexp₀, hexp, map_one]

theorem continuous_chartMarkedProduct_aux {n : ℕ} {hn : 3 ≤ n} {C : Cover hn}
    (P : MarkedProduct C) {U : Opens B} (D : AffineFamily C U) :
    Continuous (fun p : U × ComplexPoint ((F).univ origin).X ↦
      Point.map (chartGraphFibre D p.1)
        (Point.map (C.fibreIso p.1.val).hom (P.mark.fibre p.1.val p.2))) := by
  let x (p : U × ComplexPoint ((F).univ origin).X) : ComplexPoint (Over.mk (D.X.f ≫ D.s)) :=
    Point.map (chartGraphFibre D p.1)
      (Point.map (C.fibreIso p.1.val).hom (P.mark.fibre p.1.val p.2))
  have hs : D.chart.left ≫ C.base.hom = D.s := D.chart.w
  let x' (p : U × ComplexPoint ((F).univ origin).X) :
      ComplexPoint (Over.mk (D.X.f ≫ D.chart.left ≫ C.base.hom)) :=
    Over.homMk (x p).left (by rw [hs]; exact (x p).w)
  -- The composite followed by the cover total map is the marked product's total point.
  have h1 (p : U × ComplexPoint ((F).univ origin).X) :
      (x' p).left ≫ D.total =
        (P.mark.fibre p.1.val p.2).left ≫ pullback.fst C.family.total.hom (C.lift p.1.val).left := by
    let y := P.mark.fibre p.1.val p.2
    have he : (C.toFramed p.1.val).hom.left ≫ (C.toFramed p.1.val).inv.left = 𝟙 _ :=
      congrArg (fun k ↦ k.left) (C.toFramed p.1.val).hom_inv_id
    have he' : (C.fibreIso p.1.val).hom.left ≫ (C.objIso p.1.val).inv.left ≫
        (C.toFramed p.1.val).inv.left = 𝟙 _ := by
      rw [← Category.assoc]
      exact he
    change ((y.left ≫ (C.fibreIso p.1.val).hom.left) ≫
      ((C.objIso p.1.val).inv.left ≫ D.fibre p.1)) ≫ D.total = _
    simp only [Category.assoc]
    rw [D.comparison p.1]
    exact congrArg (y.left ≫ ·)
      ((reassoc_of% he') (pullback.fst C.family.total.hom (C.lift p.1.val).left))
  -- The composite followed by the chart structure map is the chart point.
  have h2 (p : U × ComplexPoint ((F).univ origin).X) : (x' p).left ≫ D.X.f = (D.q p.1).left := by
    let y := P.mark.fibre p.1.val p.2
    have hpt : (y.left ≫ ((C.fibreIso p.1.val).hom.left ≫ (C.objIso p.1.val).inv.left)) ≫
        (C.obj p.1.val).f = 𝟙 _ := Over.w (Point.map (C.toFramed p.1.val).hom y)
    simp only [Category.assoc] at hpt
    change ((y.left ≫ (C.fibreIso p.1.val).hom.left) ≫
      ((C.objIso p.1.val).inv.left ≫ D.fibre p.1)) ≫ D.X.f = _
    simp only [Category.assoc]
    rw [(D.fibre_pullback p.1).w]
    exact (reassoc_of% hpt) (D.q p.1).left
  -- Complex points of the chart total space embed into the topological fibre product.
  have h := D.total_pullback
  obtain ⟨Ψ, hΨ⟩ :=
    Library.Hilbert.complexPointsPullbackHomeomorph C.family.total.hom D.chart.left C.base.hom
  let i : Over.mk (D.X.f ≫ D.chart.left ≫ C.base.hom) ⟶
      Over.mk (pullback.snd C.family.total.hom D.chart.left ≫ D.chart.left ≫ C.base.hom) :=
    Over.homMk h.isoPullback.hom ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ D.chart.left ≫ C.base.hom) h.isoPullback_hom_snd))
  let k : Over.mk (pullback.snd C.family.total.hom D.chart.left ≫ D.chart.left ≫ C.base.hom) ⟶
      Over.mk (D.X.f ≫ D.chart.left ≫ C.base.hom) :=
    Over.homMk h.isoPullback.inv ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ D.chart.left ≫ C.base.hom) h.isoPullback_inv_snd))
  have hik : i ≫ k = 𝟙 _ := Over.OverMorphism.ext h.isoPullback.hom_inv_id
  have hi : IsEmbedding (Point.map i) :=
    IsEmbedding.of_leftInverse (f := Point.map k)
      (fun z ↦ show (z ≫ i) ≫ k = z by rw [Category.assoc, hik, Category.comp_id])
      (Point.continuous_map k) (Point.continuous_map i)
  let j' : Over.mk D.s ⟶ Over.mk (D.chart.left ≫ C.base.hom) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans hs)
  have ha : Continuous (fun p : U × ComplexPoint ((F).univ origin).X ↦
      (P.mark.product (p.1.val, p.2)).val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp (P.mark.product.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  have hb : Continuous (fun p : U × ComplexPoint ((F).univ origin).X ↦ Point.map j' (D.q p.1)) :=
    (Point.continuous_map j').comp (D.q.continuous.comp continuous_fst)
  have hc : Continuous x' := by
    apply ((IsEmbedding.subtypeVal.comp Ψ.isEmbedding).comp hi).continuous_iff.mpr
    convert ha.prodMk hb using 1
    funext p
    change (Ψ (Point.map i (x' p))).val =
      ((P.mark.product (p.1.val, p.2)).val.2, Point.map j' (D.q p.1))
    rw [hΨ, P.mark.on_fibre]
    apply Prod.ext <;> apply Over.OverMorphism.ext
    · change (x' p).left ≫ i.left ≫ pullback.fst C.family.total.hom D.chart.left =
        (P.mark.fibre p.1.val p.2).left ≫ pullback.fst C.family.total.hom (C.lift p.1.val).left
      rw [show i.left ≫ pullback.fst C.family.total.hom D.chart.left = D.total from
        h.isoPullback_hom_fst]
      exact h1 p
    · change (x' p).left ≫ i.left ≫ pullback.snd C.family.total.hom D.chart.left =
        (D.q p.1).left ≫ 𝟙 _
      rw [show i.left ≫ pullback.snd C.family.total.hom D.chart.left = D.X.f from
        h.isoPullback_hom_snd, Category.comp_id]
      exact h2 p
  let j : Over.mk (D.X.f ≫ D.chart.left ≫ C.base.hom) ⟶ Over.mk (D.X.f ≫ D.s) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (congrArg (D.X.f ≫ ·) hs.symm))
  convert (Point.continuous_map j).comp hc using 1
  funext p
  exact Over.OverMorphism.ext (Category.comp_id _).symm

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.B1SplitProofs
