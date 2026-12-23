module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentGraphDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentSchemeLift
public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyTransitions
import HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentThetaPersist

/-! # First-order PEL comparison and theta-type persistence -/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentGraph

open G34PaperModuliTangentSupport G34PaperHmwc G34PaperModuli HodgeLean.Papers
open G34PaperModuliTangentSchemeLift
open HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

local notation "SquareZero[" V "]" => TrivSqZeroExt ℂ V

section DeformationComparison

variable {sig N n : ℕ} {δ : Fin (2 * sig) → ℕ} [∀ i, NeZero (δ i)]

local notation "WeilPairFor[" a "," b "]" =>
  WeilPair (QuadraticAlgebra ℤ a b) star sig (2 * sig) (N + 1) n
local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally (N := N) (n := n) δ
local notation "PELPair[" a "," b "]" => WeilPairFor[a, b] Theta

section ForgetToScheme

variable {a b : ℤ} {d : ℕ}

variable {u : WeilPairWithoutTheta a b sig d n ℂ} {V W : Type}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] [Module ℂᵐᵒᵖ W] [IsCentralScalar ℂ W]

set_option maxHeartbeats 400000 in
private theorem markedSchemeIso_of_weilIso (hn : 3 ≤ n)
    (v w : PointedWeilPairs u V) (h : WeilStructure.Iso v.1.2 w.1.2) :
    (toMarkedWeilSchemeLift v).Isomorphic (toMarkedWeilSchemeLift w) := by
  unfold WeilStructure.Iso at h
  unfold MarkedWeilSchemeLift.Isomorphic
  rcases h with ⟨e, he, _⟩
  let x := toMarkedWeilSchemeLift v
  let y := toMarkedWeilSchemeLift w
  have hx : IsLocalPullbackHom (SquareZero.basePoint ℂ V) v.1.1.val u.1.val x.mark :=
    v.2.choose_spec.1
  have hy : IsLocalPullbackHom (SquareZero.basePoint ℂ V) w.1.1.val u.1.val y.mark :=
    w.2.choose_spec.1
  have hcomp : IsLocalPullbackHom (SquareZero.basePoint ℂ V ≫ 𝟙 _)
      w.1.1.val u.1.val (x.mark ≫ e.hom) :=
    IsLocalPullbackHom.comp he hx
  have hz : IsLocalPullbackHom (SquareZero.basePoint ℂ V)
      w.1.1.val u.1.val (x.mark ≫ e.hom) :=
    IsLocalPullbackHom.congr_base (Category.comp_id (SquareZero.basePoint ℂ V)) hcomp
  have heSquare : IsPullback e.hom v.1.1.val.f w.1.1.val.f (𝟙 _) := he.choose
  refine ⟨e, heSquare.w.trans (Category.comp_id v.1.1.val.f), ?_⟩
  exact isLocalPullbackHom_unique hn (TrivSqZeroExt.fstHom ℂ ℂ V).toRingHom
    (G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn) hz hy

set_option maxHeartbeats 400000 in
private theorem markedSchemeBaseChange_of_weilPullback (hn : 3 ≤ n) (φ : V →ₗ[ℂ] W)
    (v : PointedWeilPairs u V) (w : PointedWeilPairs u W)
    (h : WeilStructure.IsPullback (TrivSqZeroExt.map φ).toRingHom v.1.2 w.1.2) :
    (toMarkedWeilSchemeLift v).IsBaseChange φ (toMarkedWeilSchemeLift w) := by
  unfold WeilStructure.IsPullback at h
  unfold MarkedWeilSchemeLift.IsBaseChange
  rcases h with ⟨c, hc, _⟩
  let x := toMarkedWeilSchemeLift v
  let y := toMarkedWeilSchemeLift w
  have hx : IsLocalPullbackHom (SquareZero.basePoint ℂ V) v.1.1.val u.1.val x.mark :=
    v.2.choose_spec.1
  have hy : IsLocalPullbackHom (SquareZero.basePoint ℂ W) w.1.1.val u.1.val y.mark :=
    w.2.choose_spec.1
  have hcomp : IsLocalPullbackHom (SquareZero.basePoint ℂ W ≫ SquareZero.specMap ℂ φ)
      v.1.1.val u.1.val (y.mark ≫ c) :=
    IsLocalPullbackHom.comp hc hy
  have hz : IsLocalPullbackHom (SquareZero.basePoint ℂ V) v.1.1.val u.1.val (y.mark ≫ c) :=
    IsLocalPullbackHom.congr_base (SquareZero.basePoint_specMap ℂ φ) hcomp
  have hcSquare : IsPullback c w.1.1.val.f v.1.1.val.f (SquareZero.specMap ℂ φ) := hc.choose
  refine ⟨c, hcSquare, ?_⟩
  exact isLocalPullbackHom_unique hn (TrivSqZeroExt.fstHom ℂ ℂ V).toRingHom
    (G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn) hz hx

private noncomputable def pointedWeilClassesEquiv_schemeClasses (hn : 3 ≤ n) (u : WeilPairWithoutTheta a b sig d n ℂ)
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Module ℂᵐᵒᵖ V]
    [IsCentralScalar ℂ V] :
    PointedWeilPairClasses u V ≃ Quotient (MarkedWeilSchemeLift.instSetoid (u := u) (V := V)) := by
  let s := MarkedWeilSchemeLift.instSetoid (u := u) (V := V)
  let f : PointedWeilPairClasses u V → Quotient s :=
    Quot.lift (Quotient.mk s ∘ toMarkedWeilSchemeLift)
      (fun v w h ↦ Quotient.sound (s := s) (markedSchemeIso_of_weilIso hn v w h))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro v w h
    induction v using Quot.ind with
    | _ v =>
      induction w using Quot.ind with
      | _ w =>
        have hIso : (toMarkedWeilSchemeLift v).Isomorphic (toMarkedWeilSchemeLift w) :=
          Quotient.exact (s := s) h
        exact Quot.sound (G34PaperModuliTangentSchemeLift.pointedWeilPair_iso_of_schemeLift_iso hn u v w hIso)
  · intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      obtain ⟨v, hv⟩ := G34PaperModuliTangentSchemeLift.exists_pointedWeilPair_of_schemeLift hn u x
      exact ⟨v.isoClass, Quotient.sound (s := s) hv⟩

#print axioms markedSchemeIso_of_weilIso
#print axioms markedSchemeBaseChange_of_weilPullback

end ForgetToScheme

set_option maxHeartbeats 400000 in
/-- First-order PEL classification with symmetric presenting line and ordered level.
The paired graph coordinates feed the marked Weil tangent comparison.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
Cor. 2.2.4.10–12 and Thm. 2.2.4.13 (checked against source). -/
theorem pointedWeilPairClasses_equiv_pairedGraphs_withoutTheta_aux
    {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n) :
    let origin : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let u := objPair D.obj D.thetaType D.w origin
    PointedWeilPairGraphComparison (-3) 0 (forgetTheta u) := by
  intro origin u
  have hgraph : MarkedWeilSchemeLiftGraphComparison (forgetTheta u) :=
    G34PaperModuliTangentSchemeLift.markedWeilSchemeLiftClasses_equiv_pairedGraphs
      (by norm_num) (forgetTheta u)
  obtain ⟨γ, hγ⟩ := hgraph
  refine ⟨fun V ↦ (pointedWeilClassesEquiv_schemeClasses hn (forgetTheta u) V).trans (γ V), ?_⟩
  intro V W _ _ _ _ _ _ _ _ _ _ φ v w h
  exact hγ V W φ (toMarkedWeilSchemeLift v) (toMarkedWeilSchemeLift w)
    (markedSchemeBaseChange_of_weilPullback hn φ v w h)

set_option maxHeartbeats 400000 in
/-- The geometric theta type persists on a pointed square-zero lift of the same
symmetric polarized Weil pair with ordered level.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
Rem. 1.3.2.17 and Cor. 1.3.1.12 (citation not checked against the text); Mumford (1966),
*On the equations defining abelian varieties I*, §1 (citation not checked against the text). -/
theorem thetaTypeLocally_of_pointed_trivSqZeroExt_aux
    {a b : ℤ} (u : PELPair[a, b] ℂ)
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] (v : PointedWeilPairs (forgetTheta u) V) :
    Theta (SquareZero[V]) v.1.1.val := by
  obtain ⟨c, hpb, -⟩ := v.2
  exact G34PaperModuliTangentThetaPersist.thetaTypeLocally_of_trivSqZeroExt_fst
    δ V v.1.1.val u.1.val c hpb u.1.prop

#print axioms pointedWeilPairClasses_equiv_pairedGraphs_withoutTheta_aux
#print axioms thetaTypeLocally_of_pointed_trivSqZeroExt_aux

end DeformationComparison

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentGraph
