module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliHContEvaluation
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliHContGraph
import HodgeLean.Foundations.Program.G34Native.Assembly.TopBettiProofs
import HodgeLean.Foundations.Library.Analytic.Analytification
import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonFunctorial
import HodgeLean.Foundations.Program.SchoenSelectedGeometryProjectiveSubscheme

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian Topology
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.WeilModuli
open HodgeLean.Foundations.Analytic (f4_isProperMap_of_isProper f4_t2Space)
open HodgeLean.Topology.RationalSheafComparison (constants sheafPullback sheafPullback_comp sheafPullback_id)

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcHCont

open G34PaperHmwc G34PaperModuli G34PaperModuliHCont

local notation "B" => wtr_Domain 4
local notation "T" => G34PDBridge.G34Torus
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "j" => (⟨0, 1⟩ : QuadraticAlgebra ℤ (-3) 0)
local notation "Periods" => b2_constLocalSystem B (weil_period_Lattice (Fin 4 ⊕ Fin 4))
local notation "Dual" => b2b_dualLocalSystem Periods

private def conjugate {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f : C(Y, Y)) : C(X, X) :=
  (ContinuousMap.ofClass e.symm).comp (f.comp (ContinuousMap.ofClass e))

private theorem pullback_conjugate {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f : C(Y, Y)) (v : (constants (TopCat.of Y)).H 1) :
    sheafPullback (TopCat.ofHom (conjugate e f)) 1 (sheafPullback (TopCat.ofHom (ContinuousMap.ofClass e)) 1 v) =
      sheafPullback (TopCat.ofHom (ContinuousMap.ofClass e)) 1 (sheafPullback (TopCat.ofHom f) 1 v) := by
  have h : TopCat.ofHom (conjugate e f) ≫ TopCat.ofHom (ContinuousMap.ofClass e) =
      TopCat.ofHom (ContinuousMap.ofClass e) ≫ TopCat.ofHom f := by
    apply TopCat.ext
    intro x
    exact e.apply_symm_apply (f (e x))
  rw [← sheafPullback_comp, ← sheafPullback_comp, h]

private theorem pullback_homeomorph_bijective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : Function.Bijective (sheafPullback (TopCat.ofHom (ContinuousMap.ofClass e)) 1) := by
  have hleft : (TopCat.ofHom (ContinuousMap.ofClass e.symm)) ≫ (TopCat.ofHom (ContinuousMap.ofClass e)) =
      𝟙 (TopCat.of Y) := TopCat.ext (fun y ↦ e.apply_symm_apply y)
  have hright : (TopCat.ofHom (ContinuousMap.ofClass e)) ≫ (TopCat.ofHom (ContinuousMap.ofClass e.symm)) =
      𝟙 (TopCat.of X) := TopCat.ext (fun x ↦ e.symm_apply_apply x)
  let f := sheafPullback (TopCat.ofHom (ContinuousMap.ofClass e)) 1
  let g := sheafPullback (TopCat.ofHom (ContinuousMap.ofClass e.symm)) 1
  have hl : Function.LeftInverse g f := fun v ↦ by
    change sheafPullback (TopCat.ofHom (ContinuousMap.ofClass e.symm)) 1
      (sheafPullback (TopCat.ofHom (ContinuousMap.ofClass e)) 1 v) = v
    rw [← sheafPullback_comp, hleft, sheafPullback_id]
  have hr : Function.RightInverse g f := fun v ↦ by
    change sheafPullback (TopCat.ofHom (ContinuousMap.ofClass e)) 1
      (sheafPullback (TopCat.ofHom (ContinuousMap.ofClass e.symm)) 1 v) = v
    rw [← sheafPullback_comp, hright, sheafPullback_id]
  exact ⟨hl.injective, hr.surjective⟩

private abbrev homeomorphHom {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : TopCat.of X ⟶ TopCat.of Y :=
  TopCat.ofHom (ContinuousMap.ofClass e)

private theorem conjugate_pullbacks_eq {S X Y : Type}
    [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    (a : S ≃ₜ X) (b : S ≃ₜ Y) (f : C(X, X)) (g : C(Y, Y))
    (h : ∀ v : (constants (TopCat.of X)).H 1,
      sheafPullback (homeomorphHom (b.symm.trans a)) 1 (sheafPullback (TopCat.ofHom f) 1 v) =
        sheafPullback (TopCat.ofHom g) 1 (sheafPullback (homeomorphHom (b.symm.trans a)) 1 v)) :
    sheafPullback (TopCat.ofHom (conjugate a f)) 1 =
      sheafPullback (TopCat.ofHom (conjugate b g)) 1 := by
  let e := homeomorphHom (b.symm.trans a)
  have hcomp : homeomorphHom b ≫ e = homeomorphHom a := by
    apply TopCat.ext
    intro t
    exact congrArg a (b.symm_apply_apply t)
  have hc (v : (constants (TopCat.of X)).H 1) :
      sheafPullback (homeomorphHom b) 1 (sheafPullback e 1 v) =
        sheafPullback (homeomorphHom a) 1 v :=
    (sheafPullback_comp (homeomorphHom b) e 1 v).symm.trans
      (congrArg (fun k : TopCat.of S ⟶ TopCat.of X ↦ sheafPullback k 1 v) hcomp)
  apply AddMonoidHom.ext
  intro w
  obtain ⟨v, rfl⟩ := (pullback_homeomorph_bijective a).2 w
  calc
    sheafPullback (TopCat.ofHom (conjugate a f)) 1 (sheafPullback (homeomorphHom a) 1 v) =
        sheafPullback (homeomorphHom a) 1 (sheafPullback (TopCat.ofHom f) 1 v) :=
      pullback_conjugate a f v
    _ = sheafPullback (homeomorphHom b) 1
        (sheafPullback (TopCat.ofHom g) 1 (sheafPullback e 1 v)) :=
      (hc _).symm.trans (congrArg (sheafPullback (homeomorphHom b) 1) (h v))
    _ = sheafPullback (TopCat.ofHom (conjugate b g)) 1 (sheafPullback (homeomorphHom a) 1 v) :=
      (pullback_conjugate b g (sheafPullback e 1 v)).symm.trans
        (congrArg (sheafPullback (TopCat.ofHom (conjugate b g)) 1) (hc v))

private theorem commute_via_markings {U V L L' : Type}
    (a : L ≃ U) (b : L' ≃ V) (d : U → V) (t : L → L') (f : U → U) (g : V → V)
    (hm : ∀ v, b.symm (d v) = t (a.symm v))
    (hJ : ∀ x, t (a.symm (f (a x))) = b.symm (g (b (t x)))) (v : U) :
    d (f v) = g (d v) := by
  apply b.symm.injective
  have ha := congrArg (fun w ↦ t (a.symm (f w))) (a.apply_symm_apply v)
  have hb := (congrArg b (hm v).symm).trans (b.apply_symm_apply (d v))
  exact (hm (f v)).trans (ha.symm.trans ((hJ (a.symm v)).trans (congrArg (b.symm ∘ g) hb)))

section Marked

variable {n : ℕ} (D : MarkedFibres n)

private abbrev pairAt (m : B) := objPair D.obj D.thetaType D.w m

private abbrev actionAt (m : B) : Over.mk (D.obj m).f ⟶ Over.mk (D.obj m).f :=
  Over.homMk ((D.w m).act j) ((D.w m).act_over j)

private def nativeAction (m : B) : C(ComplexPoint ((F).univ m).X, ComplexPoint ((F).univ m).X) :=
  Point.continuousMap ((D.objIso m).inv ≫ actionAt D m ≫ (D.objIso m).hom)

private abbrev ordinaryTorusMark (θ : ∀ m : B, T ≃ₜ ComplexPoint ((F).univ m).X) (m : B) :
    T ≃ₜ ComplexPoint (Over.mk (D.obj m).f) :=
  (θ m).trans (Point.isoMapHomeomorph (D.objIso m).symm)

private theorem markedAction_eq_native
    (θ : ∀ m : B, T ≃ₜ ComplexPoint ((F).univ m).X) (m : B) :
    conjugate (ordinaryTorusMark D θ m) (Point.continuousMap (actionAt D m)) =
      conjugate (θ m) (nativeAction D m) := by
  apply ContinuousMap.ext
  intro t
  change (θ m).symm (Point.map (D.objIso m).hom
    (Point.map (actionAt D m) (Point.map (D.objIso m).inv (θ m t)))) =
      (θ m).symm (Point.map ((D.objIso m).inv ≫ actionAt D m ≫ (D.objIso m).hom) (θ m t))
  rw [Point.map_comp_apply, Point.map_comp_apply]

private theorem nativeAction_pullback (m : B) (v : HQ ((F).univ m).X 1) :
    sheafPullback (TopCat.ofHom (nativeAction D m)) 1 v = ((F).univ m).W.J v :=
  DFunLike.congr_fun (D.generator m) v

private theorem nativeAction_commutes_with_markedTransport
    (θ : ∀ m : B, T ≃ₜ ComplexPoint ((F).univ m).X)
    (hθ : ∀ {m m' : B} (γ : Path.Homotopic.Quotient m m') (v : HQ ((F).univ m).X 1),
      topBettiDegreeOneMark m' (sheafPullback (homeomorphHom ((θ m').symm.trans (θ m))) 1 v) =
        (Dual).transport γ (topBettiDegreeOneMark m v))
    {m m' : B} (γ : Path.Homotopic.Quotient m m') (v : HQ ((F).univ m).X 1) :
    sheafPullback (homeomorphHom ((θ m').symm.trans (θ m))) 1
        (((F).univ m).W.J v) =
      ((F).univ m').W.J (sheafPullback (homeomorphHom ((θ m').symm.trans (θ m))) 1 v) :=
  commute_via_markings (TopBetti.ingredients.compare m).toEquiv (TopBetti.ingredients.compare m').toEquiv
    (sheafPullback (homeomorphHom ((θ m').symm.trans (θ m))) 1) ((Dual).transport γ)
    ((F).univ m).W.J ((F).univ m').W.J (hθ γ)
    (TopBetti.compare_J_transport TopBetti.ingredients.compare TopBetti.ingredients_periods γ) v

set_option maxHeartbeats 400000 in
private theorem markedAction_pullback_eq
    (θ : ∀ m : B, T ≃ₜ ComplexPoint ((F).univ m).X)
    (hθ : ∀ {m m' : B} (γ : Path.Homotopic.Quotient m m') (v : HQ ((F).univ m).X 1),
      topBettiDegreeOneMark m' (sheafPullback (homeomorphHom ((θ m').symm.trans (θ m))) 1 v) =
        (Dual).transport γ (topBettiDegreeOneMark m v))
    (m m' : B) :
    sheafPullback (TopCat.ofHom
      (conjugate (ordinaryTorusMark D θ m) (Point.continuousMap (actionAt D m)))) 1 =
    sheafPullback (TopCat.ofHom
      (conjugate (ordinaryTorusMark D θ m') (Point.continuousMap (actionAt D m')))) 1 := by
  letI := wtr_domain_simplyConnectedSpace 4
  let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath m m')
  let e := homeomorphHom ((θ m').symm.trans (θ m))
  have h (v : HQ ((F).univ m).X 1) :
      sheafPullback e 1 (sheafPullback (TopCat.ofHom (nativeAction D m)) 1 v) =
        sheafPullback (TopCat.ofHom (nativeAction D m')) 1 (sheafPullback e 1 v) :=
    (congrArg (sheafPullback e 1) (nativeAction_pullback D m v)).trans
      ((nativeAction_commutes_with_markedTransport θ hθ γ v).trans
        (nativeAction_pullback D m' (sheafPullback e 1 v)).symm)
  let pull := fun f : C(T, T) ↦ sheafPullback (TopCat.ofHom f) 1
  exact (congrArg pull (markedAction_eq_native D θ m)).trans
    ((conjugate_pullbacks_eq (θ m) (θ m') (nativeAction D m) (nativeAction D m') h).trans
      (congrArg pull (markedAction_eq_native D θ m')).symm)

end Marked

private abbrev FibreProduct {X Y Z : Type} (p : Y → Z) (q : X → Z) :=
  {z : X × Y // p z.2 = q z.1}

private structure FibreEvaluation {Base Cover Moduli Total : Type}
    [TopologicalSpace Base] [TopologicalSpace Cover] [TopologicalSpace Total]
    (Torus : Type) [TopologicalSpace Torus] (p : Cover → Moduli) (q : Base → Moduli) (pr : Total → Moduli) where
  trivialization : (Base × Torus) ≃ₜ FibreProduct pr q
  first : ∀ (b : Base) (t : Torus), (trivialization (b, t)).1.1 = b
  evaluate : C(FibreProduct pr p, Total)
  overBase : ∀ z : FibreProduct pr p, pr (evaluate z) = pr z.1.2

namespace FibreEvaluation

variable {Base Cover Moduli Total Torus : Type}
variable [TopologicalSpace Base] [TopologicalSpace Cover] [TopologicalSpace Total] [TopologicalSpace Torus]
variable {p : Cover → Moduli} {q : Base → Moduli} {pr : Total → Moduli}

local notation "Fits" => FibreProduct p q
local notation "Pulled" => FibreProduct pr q

private def input (E : FibreEvaluation Torus p q pr) : C(Fits × Torus, FibreProduct pr p) := by
  let points : C(Fits, Base × Cover) := ⟨Subtype.val, continuous_subtype_val⟩
  let proj := points.comp (ContinuousMap.fst : C(Fits × Torus, Fits))
  let base : C(Fits × Torus, Base) := ContinuousMap.fst.comp proj
  let cover : C(Fits × Torus, Cover) := ContinuousMap.snd.comp proj
  let param := base.prodMk (ContinuousMap.snd : C(Fits × Torus, Torus))
  let trivialization : C(Base × Torus, Pulled) :=
    ⟨E.trivialization, E.trivialization.continuous⟩
  let value : C(Pulled, Base × Total) := ⟨Subtype.val, continuous_subtype_val⟩
  let total : C(Pulled, Total) := ContinuousMap.snd.comp value
  let map := cover.prodMk (total.comp (trivialization.comp param))
  have hmap (w : Fits × Torus) : pr (map w).2 = p (map w).1 :=
    ((E.trivialization (w.1.1.1, w.2)).2.trans (congrArg q (E.first w.1.1.1 w.2))).trans w.1.2.symm
  exact ⟨fun w ↦ ⟨map w, hmap w⟩, map.continuous.subtype_mk hmap⟩

private def output (E : FibreEvaluation Torus p q pr) : C(Fits × Torus, Pulled) := by
  let points : C(Fits, Base × Cover) := ⟨Subtype.val, continuous_subtype_val⟩
  let proj := points.comp (ContinuousMap.fst : C(Fits × Torus, Fits))
  let base : C(Fits × Torus, Base) := ContinuousMap.fst.comp proj
  let map := base.prodMk (E.evaluate.comp (input E))
  have hmap (w : Fits × Torus) : pr (map w).2 = q (map w).1 :=
    (E.overBase (input E w)).trans ((input E w).2.trans w.1.2)
  exact ⟨fun w ↦ ⟨map w, hmap w⟩, map.continuous.subtype_mk hmap⟩

private def family (E : FibreEvaluation Torus p q pr) : C(Fits × Torus, Torus) :=
  let inverse : C(Pulled, Base × Torus) := ⟨E.trivialization.symm, E.trivialization.symm.continuous⟩
  (ContinuousMap.snd : C(Base × Torus, Torus)).comp (inverse.comp (output E))

private def slice {S U : Type} [TopologicalSpace S] [TopologicalSpace U] (f : C(S × U, U)) (z : S) : C(U, U) :=
  f.comp ((ContinuousMap.const U z).prodMk (ContinuousMap.id U))

private theorem eq_on_slice (E : FibreEvaluation Torus p q pr) (ι : Base → Torus → Total)
    (hmark : ∀ (b : Base) (t : Torus), (E.trivialization (b, t)).1 = (b, ι b t)) (z : Fits) (t : Torus) :
    E.evaluate (input E (z, t)) = ι z.1.1 (family E (z, t)) := by
  let y := output E (z, t)
  let ψ := E.trivialization
  have h := congrArg Subtype.val (ψ.apply_symm_apply y)
  have he := hmark (ψ.symm y).1 (ψ.symm y).2
  have hb : (ψ.symm y).1 = z.1.1 := (congrArg Prod.fst he).symm.trans (congrArg Prod.fst h)
  have hx := (congrArg Prod.snd h).symm.trans (congrArg Prod.snd he)
  exact hx.trans (congrArg (fun b ↦ ι b (ψ.symm y).2) hb)

private theorem slice_eq (E : FibreEvaluation Torus p q pr) (ι : Base → Torus → Total)
    (hmark : ∀ (b : Base) (t : Torus), (E.trivialization (b, t)).1 = (b, ι b t))
    (z : Fits) (u : C(Torus, Torus))
    (hu : ∀ (t : Torus) (w : FibreProduct pr p), w.1 = (z.1.2, ι z.1.1 t) →
      E.evaluate w = ι z.1.1 (u t)) :
    slice (family E) z = u := by
  apply ContinuousMap.ext
  intro t
  let ψ := E.trivialization
  let w := input E (z, t)
  have hin : (ψ (z.1.1, t)).1.2 = ι z.1.1 t := congrArg Prod.snd (hmark z.1.1 t)
  have hw : w.1 = (z.1.2, ι z.1.1 t) := Prod.ext rfl hin
  have hout : (output E (z, t)).1 = (z.1.1, ι z.1.1 (u t)) := Prod.ext rfl (hu t w hw)
  have hz : output E (z, t) = ψ (z.1.1, u t) := Subtype.ext (hout.trans (hmark z.1.1 (u t)).symm)
  exact (congrArg (fun y ↦ (ψ.symm y).2) hz).trans
    (congrArg Prod.snd (ψ.symm_apply_apply (z.1.1, u t)))

end FibreEvaluation

open FibreEvaluation (slice)

private theorem pullback_eq_of_conjugates {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    (a : S ≃ₜ X) (f : C(S, S)) (g : C(X, X))
    (h : sheafPullback (TopCat.ofHom f) 1 =
      sheafPullback (TopCat.ofHom (conjugate a g)) 1) :
    sheafPullback (TopCat.ofHom (conjugate a.symm f)) 1 = sheafPullback (TopCat.ofHom g) 1 := by
  have hf : conjugate a (conjugate a.symm f) = f := by
    apply ContinuousMap.ext
    intro t
    change a.symm (a (f (a.symm (a t)))) = f t
    rw [a.symm_apply_apply, a.symm_apply_apply]
  apply AddMonoidHom.ext
  intro v
  apply (pullback_homeomorph_bijective a).1
  rw [← pullback_conjugate, ← pullback_conjugate, hf]
  exact DFunLike.congr_fun h _

section Evaluation

variable {n : ℕ} (hn : 3 ≤ n) {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)

local notation "A" => OrdinaryModel.family M hn
local notation "Y" => ComplexPoint (Over.mk (OrdinaryModel.πM M))
local notation "X" => ComplexPoint (Over.mk (WeilModel.πK K))
set_option quotPrecheck false in
local notation "Z" => ComplexPoint (Over.mk ((A).total.hom ≫ OrdinaryModel.πM M))
local notation "q" =>
  G34PDBridge.paperClassifyingMap (OrdinaryModel.pt M) (MarkedFibres.obj D) (MarkedFibres.thetaType D)
local notation "r" =>
  weilClassifyingMap (WeilModel.ptK K) (MarkedFibres.obj D) (MarkedFibres.thetaType D) (MarkedFibres.w D)
local notation "c" =>
  (Over.homMk (WeilModel.forget K) (WeilModel.forget_over K) :
    Over.mk (WeilModel.πK K) ⟶ Over.mk (OrdinaryModel.πM M))
local notation "p" => Point.map c
local notation "pr" => Point.map (G34PDBridge.totalProj (Over.mk (OrdinaryModel.πM M)) A)
local notation "Fits" => FibreProduct p q
local notation "Pulled" => FibreProduct pr q
local notation "Eval" => FibreProduct pr p

private abbrev includeFibre (m : B) (x : ComplexPoint (Over.mk (D.obj m).f)) : Z :=
  G34PDBridge.fibreIncl (Over.mk M.πM) A (q m)
    (Point.map (M.testIso hn ℂ (𝟙 _) (pairAt D m).1).inv x)

private theorem forget_at_mark (m : B) : p (r m) = q m :=
  Over.OverMorphism.ext (K.forget_point ℂ (𝟙 _) (pairAt D m))

private theorem proper_forget : IsProperMap p := by
  letI : LocallyOfFinitePresentation M.πM := M.finitePresentation
  letI : QuasiCompact M.πM := M.quasiCompact
  letI : IsSeparated M.πM := M.separated
  letI : IsFinite K.forget := K.finite
  have htypeM : LocallyOfFiniteType M.πM := inferInstance
  have htypeK : LocallyOfFiniteType K.πK := K.forget_over ▸
    (inferInstance : LocallyOfFiniteType (K.forget ≫ M.πM))
  have hqcK : QuasiCompact K.πK := K.forget_over ▸
    (inferInstance : QuasiCompact (K.forget ≫ M.πM))
  have hsepK : IsSeparated K.πK := K.forget_over ▸
    (inferInstance : IsSeparated (K.forget ≫ M.πM))
  exact @f4_isProperMap_of_isProper (Over.mk K.πK) (Over.mk M.πM) htypeK hqcK hsepK
    htypeM M.quasiCompact M.separated c (show IsProper K.forget from inferInstance)

private theorem ordinary_t2 : T2Space Y := by
  letI : LocallyOfFinitePresentation M.πM := M.finitePresentation
  exact @f4_t2Space (Over.mk M.πM)
    (show LocallyOfFiniteType M.πM from inferInstance) M.separated

private theorem includeFibre_comparison (m : B) (x : ComplexPoint ((F).univ m).X) :
    G34PDBridge.fibreIncl (Over.mk M.πM) A (q m) (Point.map (D.ordinaryIso M hn m).inv x) =
      includeFibre hn (M := M) D m (Point.map (D.objIso m).inv x) :=
  congrArg (G34PDBridge.fibreIncl (Over.mk M.πM) A (q m))
    (Point.map_comp_apply (D.objIso m).inv (M.testIso hn ℂ (𝟙 _) (pairAt D m).1).inv x)

private abbrev markedEvaluation (Ψ : B × T ≃ₜ Pulled)
    (hfirst : ∀ (m : B) (t : T), (Ψ (m, t)).1.1 = m)
    (ev : C(Eval, Z)) (hpr : ∀ z : Eval, pr (ev z) = pr z.1.2) : FibreEvaluation T p q pr where
  trivialization := Ψ
  first := hfirst
  evaluate := ev
  overBase := hpr

private abbrev markedFamily (E : FibreEvaluation T p q pr) : C(Fits × T, T) :=
  @FibreEvaluation.family B X Y Z T _ _ _ _ p q pr E

private abbrev markedInput (E : FibreEvaluation T p q pr) : C(Fits × T, Eval) :=
  @FibreEvaluation.input B X Y Z T _ _ _ _ p q pr E

private theorem marked_fibre_projective (m : B) : IsProjective (D.obj m).f := by
  change IsProjective (Over.mk (D.obj m).f).hom
  let e := (D.objIso m).hom
  haveI : IsIso e.left := inferInstanceAs (IsIso ((Over.forget _).map e))
  rw [← Over.w e]
  exact s0_projective_comp_closedImmersion e.left ((F).univ m).X.hom

set_option maxHeartbeats 400000 in
private theorem slice_at_mark
    (θ : ∀ m : B, T ≃ₜ ComplexPoint ((F).univ m).X) (Ψ : B × T ≃ₜ Pulled)
    (hmark : ∀ (m : B) (t : T), (Ψ (m, t)).1 =
      (m, includeFibre hn (M := M) D m (ordinaryTorusMark D θ m t)))
    (hfirst : ∀ (m : B) (t : T), (Ψ (m, t)).1.1 = m)
    (ev : C(Eval, Z)) (hpr : ∀ z : Eval, pr (ev z) = pr z.1.2)
    (hev : RealizesWeilGenerator hn M.fine (ptK := K.ptK) c ev) (m : B) :
    slice (markedFamily hn K D (markedEvaluation hn K D Ψ hfirst ev hpr)) ⟨(m, r m), forget_at_mark K D m⟩ =
      conjugate (ordinaryTorusMark D θ m) (Point.continuousMap (actionAt D m)) := by
  let ι : B → T → Z := fun m t ↦ includeFibre hn (M := M) D m (ordinaryTorusMark D θ m t)
  let a := ordinaryTorusMark D θ m
  let u := conjugate a (Point.continuousMap (actionAt D m))
  refine FibreEvaluation.slice_eq (Base := B) (Cover := X) (Moduli := Y) (Total := Z) (Torus := T)
    (markedEvaluation hn K D Ψ hfirst ev hpr) ι hmark
    ⟨(m, r m), forget_at_mark K D m⟩ u ?_
  intro t w hw
  exact (hev (pairAt D m) (a t) w hw).trans
    (congrArg (includeFibre hn (M := M) D m) (a.apply_symm_apply (Point.map (actionAt D m) (a t))).symm)

set_option maxHeartbeats 400000 in
private theorem chosen_of_pullback_eq_mark
    (θ : ∀ m : B, T ≃ₜ ComplexPoint ((F).univ m).X) (Ψ : B × T ≃ₜ Pulled)
    (hmark : ∀ (m : B) (t : T), (Ψ (m, t)).1 =
      (m, includeFibre hn (M := M) D m (ordinaryTorusMark D θ m t)))
    (hfirst : ∀ (m : B) (t : T), (Ψ (m, t)).1.1 = m)
    (ev : C(Eval, Z)) (hpr : ∀ z : Eval, pr (ev z) = pr z.1.2)
    (hev : RealizesWeilGenerator hn M.fine (ptK := K.ptK) c ev) (z : Fits)
    (hpull : sheafPullback (TopCat.ofHom (slice (markedFamily hn K D (markedEvaluation hn K D Ψ hfirst ev hpr)) z)) 1 =
      sheafPullback (TopCat.ofHom (conjugate (ordinaryTorusMark D θ z.1.1)
        (Point.continuousMap (actionAt D z.1.1)))) 1) :
    z.1.2 = r z.1.1 := by
  let m := z.1.1
  let a := ordinaryTorusMark D θ m
  let fs := slice (markedFamily hn K D (markedEvaluation hn K D Ψ hfirst ev hpr)) z
  let f := conjugate a.symm fs
  have hact : sheafPullback (TopCat.ofHom f) 1 =
      sheafPullback (TopCat.ofHom (Point.continuousMap (actionAt D m))) 1 :=
    pullback_eq_of_conjugates a fs (Point.continuousMap (actionAt D m)) hpull
  refine eq_weilPoint_of_generatorEvaluation_degreeOne hn M.fine K.fine c K.forget_point ev hev
    (pairAt D m) (marked_fibre_projective D m) z.1.2 z.2 f ?_ hact
  intro x w hw
  let E : FibreEvaluation T p q pr := markedEvaluation hn K D Ψ hfirst ev hpr
  let ι : B → T → Z := fun m t ↦ includeFibre hn (M := M) D m (ordinaryTorusMark D θ m t)
  have hi : (Ψ (m, a.symm x)).1.2 = includeFibre hn (M := M) D m x :=
    (congrArg Prod.snd (hmark m (a.symm x))).trans
      (congrArg (includeFibre hn (M := M) D m) (a.apply_symm_apply x))
  have hpair : (markedInput hn K D E (z, a.symm x)).1 = (z.1.2, includeFibre hn (M := M) D m x) :=
    Prod.ext rfl hi
  have hin : markedInput hn K D E (z, a.symm x) = w := Subtype.ext (hpair.trans hw.symm)
  exact (congrArg ev hin).symm.trans
    (FibreEvaluation.eq_on_slice (Base := B) (Cover := X) (Moduli := Y) (Total := Z) (Torus := T)
      E ι hmark z (a.symm x))

set_option maxHeartbeats 400000 in
/-- The proper closed graph cut out by the marked generator gives continuity in the supplied
Weil model. Consumer `G34PaperHmwcProofs.lean:39`.
Source: G34 v1.5, §2.1 `subsec:moduli` (TeX lines 149–151) and §6 `thm:transfer`
(TeX line 371, checked against source). -/
theorem continuous_markedWeilClassifyingMap
    (hroute : G34PDBridge.G34HModFamilyFibreIso (Over.mk M.πM) A q (D.ordinaryIso M hn)) :
    Continuous r := by
  letI := ordinary_t2 (M := M)
  have hq := G34PDBridge.continuous_of_g34HModFamilyFibreIso hroute
  obtain ⟨θ, Ψ, hΨ, hθ⟩ := hroute
  have hmark (m : B) (t : T) :
      (Ψ (m, t)).1 = (m, includeFibre hn (M := M) D m (ordinaryTorusMark D θ m t)) :=
    (hΨ m t).trans (Prod.ext rfl (includeFibre_comparison hn D m (θ m t)))
  have hfirst (m : B) (t : T) : (Ψ (m, t)).1.1 = m := congrArg Prod.fst (hmark m t)
  have hevaluation := exists_complexWeilGeneratorEvaluation hn M.fine K.fine c K.forget_point
  obtain ⟨ev, hpr, hev⟩ := hevaluation
  let u := conjugate (ordinaryTorusMark D θ origin) (Point.continuousMap (actionAt D origin))
  let family : C(Fits × T, T) := markedFamily hn K D (markedEvaluation hn K D Ψ hfirst ev hpr)
  apply continuous_of_degreeOnePullback_recognizes_lift p (proper_forget K) q hq r
    (forget_at_mark K D) family u
  intro z
  have hflat := markedAction_pullback_eq D θ hθ z.1.1 origin
  constructor
  · intro hz
    exact chosen_of_pullback_eq_mark hn K D θ Ψ hmark hfirst ev hpr hev z (hz.trans hflat.symm)
  · intro hz
    obtain ⟨⟨m, k⟩, hk⟩ := z
    change k = r m at hz
    subst k
    change sheafPullback (TopCat.ofHom (slice family ⟨(m, r m), hk⟩)) 1 = _
    have hs := slice_at_mark hn K D θ Ψ hmark hfirst ev hpr hev m
    exact (congrArg (fun f : C(T, T) ↦ sheafPullback (TopCat.ofHom f) 1) hs).trans hflat

#print axioms continuous_markedWeilClassifyingMap

end Evaluation

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcHCont
