module

public import HodgeLean.Foundations.Library.Topology.ConstantQuotientLifts
import HodgeLean.Foundations.Library.SheafLocalSystem.ExtOneExtension
import HodgeLean.Foundations.Library.Topology.RationalSheafComparison
import HodgeLean.Foundations.Port.AlgebraicTopology.Sheaf.FlasqueGlobalSections
import HodgeLean.Ported.Stacks.StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyPi

/-! # Proofs for a pullback of a constant quotient boundary -/

@[expose] public noncomputable section

open AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits TopologicalSpace
open HodgeLean.Foundations.Program HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library.SheafLocalSystem

namespace HodgeLean.Topology.RationalSheafComparison

private abbrev IntegerConstant (X : TopCat.{0}) :=
  (TopCat.Sheaf.constantFunctor X).obj (AddCommGrpCat.of (ULift ℤ))

private abbrev Global (X : TopCat.{0}) :=
  TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

private abbrev Q (X : TopCat.{0}) := SingularCochainComplex ℚ X

private abbrev D (X : TopCat.{0}) := globalSingularCochainSheafComplex ℚ X

private abbrev forgetModule := forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}

private def globalCycle (X : TopCat.{0}) (a : (Q X).cycles 2) : (D X).cycles 2 :=
  HomologicalComplex.cyclesMap (singularGlobalComparison X) 2
    ((((Q X).sc 2).mapCyclesIso forgetModule).inv a)

private theorem globalCycle_i (X : TopCat.{0}) (a : (Q X).cycles 2) :
    (D X).iCycles 2 (globalCycle X a) = (singularGlobalComparison X).f 2 ((Q X).iCycles 2 a) := by
  let E := ((Q X).sc 2).mapCyclesIso forgetModule
  have h₁ := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (singularGlobalComparison X) 2) (E.inv a)
  have h₂ := ConcreteCategory.congr_hom
    (((Q X).sc 2).mapCyclesIso_inv_comp_iCycles forgetModule) a
  change (D X).iCycles 2 (globalCycle X a) =
    (singularGlobalComparison X).f 2 ((((Q X).sc 2).map forgetModule).iCycles (E.inv a)) at h₁
  change (((Q X).sc 2).map forgetModule).iCycles (E.inv a) = (Q X).iCycles 2 a at h₂
  exact h₁.trans (congrArg ((singularGlobalComparison X).f 2) h₂)

private def globalHomologyIso (X : TopCat.{0}) [T2Space X] [ParacompactSpace X] :
    forgetModule.obj ((Q X).homology 2) ≅ (D X).homology 2 := by
  letI := singularGlobalComparison_quasiIso X
  exact (((Q X).sc 2).mapHomologyIso forgetModule).symm ≪≫
    asIso (HomologicalComplex.homologyMap (singularGlobalComparison X) 2)

private theorem globalCycle_π (X : TopCat.{0}) [T2Space X] [ParacompactSpace X]
    (a : (Q X).cycles 2) :
    (D X).homologyπ 2 (globalCycle X a) = (globalHomologyIso X).hom ((Q X).homologyπ 2 a) := by
  let S := (Q X).sc 2
  let E := S.mapHomologyIso forgetModule
  let c := (S.mapCyclesIso forgetModule).inv a
  have h₁ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (singularGlobalComparison X) 2) c
  have h₂ := ConcreteCategory.congr_hom (S.mapCyclesIso_inv_comp_homologyπ forgetModule) a
  change E.hom ((S.map forgetModule).homologyπ c) = (Q X).homologyπ 2 a at h₂
  have h₃ : (S.map forgetModule).homologyπ c = E.inv ((Q X).homologyπ 2 a) :=
    (E.hom_inv_id_apply _).symm.trans (congrArg E.inv h₂)
  change HomologicalComplex.homologyMap (singularGlobalComparison X) 2
    ((S.map forgetModule).homologyπ c) = (D X).homologyπ 2 (globalCycle X a) at h₁
  rw [← h₁, h₃]
  rfl

private theorem exists_globalCochain_correction (X : TopCat.{0}) [T2Space X] [ParacompactSpace X]
    (z : (D X).X 2) (hz : (D X).d 2 3 z = 0) :
    ∃ (a : (Q X).cycles 2) (b : (D X).X 1),
      z = (singularGlobalComparison X).f 2 ((Q X).iCycles 2 a) + (D X).d 1 2 b := by
  let S := (D X).sc 2
  let zc : AddMonoidHom.ker S.g.hom := ⟨z, by
    change (D X).d 2 ((ComplexShape.up ℕ).next 2) z = 0
    rw [CochainComplex.next]
    exact hz⟩
  let y := S.abCyclesIso.inv zc
  have hy : S.iCycles y = z := S.abCyclesIso_inv_apply_iCycles zc
  let e := globalHomologyIso X
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective ((Q X).homologyπ 2)).mp inferInstance
    (e.inv (S.homologyπ y))
  let c : S.cycles := globalCycle X a
  have hclass : S.homologyπ c = S.homologyπ y :=
    (globalCycle_π X a).trans ((congrArg e.hom ha).trans (e.inv_hom_id_apply _))
  have hc : S.iCycles c = (singularGlobalComparison X).f 2 ((Q X).iCycles 2 a) :=
    globalCycle_i X a
  let E := ShortComplex.mk ((D X).toCycles 1 2) ((D X).homologyπ 2)
    ((D X).toCycles_comp_homologyπ 1 2)
  have hex : E.Exact := ShortComplex.exact_of_g_is_cokernel E
    ((D X).homologyIsCokernel 1 2 (CochainComplex.prev_nat_succ 1))
  obtain ⟨b, hb⟩ := (ShortComplex.ab_exact_iff E).1 hex (y - c) (by
    change S.homologyπ (y - c) = 0
    rw [map_sub, hclass, sub_self])
  have h := congrArg S.iCycles hb
  change S.iCycles ((D X).toCycles 1 2 b) = S.iCycles (y - c) at h
  rw [map_sub, hy, hc] at h
  have hd : S.iCycles ((D X).toCycles 1 2 b) = (D X).d 1 2 b :=
    ConcreteCategory.congr_hom ((D X).toCycles_i 1 2) b
  rw [hd] at h
  exact ⟨a, b, (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)⟩

private theorem globalClass_eq_of_coboundary (X : TopCat.{0}) [T2Space X] [ParacompactSpace X]
    (a a' : (Q X).cycles 2) (b : (D X).X 1)
    (h : (singularGlobalComparison X).f 2 ((Q X).iCycles 2 a) -
      (singularGlobalComparison X).f 2 ((Q X).iCycles 2 a') = (D X).d 1 2 b) :
    (Q X).homologyπ 2 a = (Q X).homologyπ 2 a' := by
  let S := (D X).sc 2
  have hi : Function.Injective S.iCycles := (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have hcycles : globalCycle X a - globalCycle X a' = (D X).toCycles 1 2 b := by
    apply hi
    rw [map_sub]
    change (D X).iCycles 2 (globalCycle X a) - (D X).iCycles 2 (globalCycle X a') = _
    rw [globalCycle_i, globalCycle_i, h]
    exact (ConcreteCategory.congr_hom ((D X).toCycles_i 1 2) b).symm
  have hπ : S.homologyπ (globalCycle X a - globalCycle X a') = 0 :=
    (congrArg S.homologyπ hcycles).trans
      (ConcreteCategory.congr_hom ((D X).toCycles_comp_homologyπ 1 2) b)
  rw [map_sub] at hπ
  have heq := sub_eq_zero.mp hπ
  change (D X).homologyπ 2 (globalCycle X a) = (D X).homologyπ 2 (globalCycle X a') at heq
  rw [globalCycle_π, globalCycle_π] at heq
  exact (globalHomologyIso X).addCommGroupIsoToAddEquiv.injective heq

private theorem integerHom_apply_comp {X : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat X}
    (d : F ⟶ G) (z : IntegerConstant X ⟶ F) :
    (integerHomIso X).hom.app G (z ≫ d) = (Global X).map d ((integerHomIso X).hom.app F z) :=
  ConcreteCategory.congr_hom ((integerHomIso X).hom.naturality d) z

private theorem integerHom_inv_apply_comp {X : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat X}
    (d : F ⟶ G) (s : (Global X).obj F) :
    (integerHomIso X).inv.app F s ≫ d = (integerHomIso X).inv.app G ((Global X).map d s) :=
  (ConcreteCategory.congr_hom ((integerHomIso X).inv.naturality d) s).symm

private theorem integerHom_eq_inv_add_comp {X : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat X}
    (d : F ⟶ G) (z : IntegerConstant X ⟶ G) (s : (Global X).obj G) (b : (Global X).obj F)
    (h : (integerHomIso X).hom.app G z = s + (Global X).map d b) :
    let t : IntegerConstant X ⟶ G := (integerHomIso X).inv.app G s
    let q : IntegerConstant X ⟶ F := (integerHomIso X).inv.app F b
    z = t + q ≫ d := by
  let inv : (Global X).obj G →+ (IntegerConstant X ⟶ G) :=
    ConcreteCategory.hom ((integerHomIso X).inv.app G)
  let q : IntegerConstant X ⟶ F := (integerHomIso X).inv.app F b
  change z = inv s + q ≫ d
  calc
    z = inv ((integerHomIso X).hom.app G z) :=
      (((integerHomIso X).app G).hom_inv_id_apply z).symm
    _ = inv (s + (Global X).map d b) := congrArg inv h
    _ = inv s + inv ((Global X).map d b) := inv.map_add _ _
    _ = inv s + q ≫ d :=
      congrArg (fun w : IntegerConstant X ⟶ G => inv s + w) (integerHom_inv_apply_comp d b).symm

private abbrev globalCochain (X : TopCat.{0}) (a : (Q X).cycles 2) : (D X).X 2 :=
  (singularGlobalComparison X).f 2 ((Q X).iCycles 2 a)

set_option maxHeartbeats 400000 in
private theorem exists_signed_base_lift (X : TopCat.{0}) [T2Space X]
    [∀ U : Opens X, ParacompactSpace U] {M : TopCat.Sheaf AddCommGrpCat X}
    (f : (singularZeroQuotientSequence X).X₃ ⟶ M) (g : M ⟶ IntegerConstant X)
    (hfg : f ≫ g = 0) (hS : (ShortComplex.mk f g hfg).ShortExact) :
    let L := singularCochainSheafComplex ℚ X
    ∃ (a : (Q X).cycles 2) (m : M ⟶ L.X 1), f ≫ m = singularQuotientToOne X ∧
      m ≫ L.d 1 2 = g ≫ (-((integerHomIso X).inv.app (L.X 2) (globalCochain X a))) := by
  let L := singularCochainSheafComplex ℚ X
  let k : (singularZeroQuotientSequence X).X₃ ⟶ L.X 1 := singularQuotientToOne X
  letI : (L.X 1).IsFlasque :=
    singularCochainSheaf_isFlasque_of_opens_paracompact 1
  have hext : hS.extClass.{0}.comp (Abelian.Ext.mk₀ k) (add_zero 1) = 0 :=
    TopCat.Sheaf.IsFlasque.cohomology_succ_eq_zero (L.X 1) 0 _
  obtain ⟨m, hm⟩ :=
    (ExtOneExtension.extClass_comp_mk₀_eq_zero_iff hS k).mp hext
  let m₀ : M ⟶ L.X 1 := m
  have hm₀ : f ≫ m₀ = k := hm
  have hk : k ≫ L.d 1 2 = 0 := by
    let S := singularZeroQuotientSequence X
    haveI : Epi S.g := (singularZeroQuotient_shortExact X).epi_g
    have h : S.g ≫ k = L.d 0 1 :=
      (singularZeroQuotient_comp_one X).trans (singularCochainSheafComplex_d ℚ X 0).symm
    apply (cancel_epi S.g).mp
    rw [← Category.assoc S.g k (L.d 1 2), h]
    exact (L.d_comp_d 0 1 2).trans Limits.comp_zero.symm
  have hc : f ≫ (-(m₀ ≫ L.d 1 2)) = 0 := by
    rw [Preadditive.comp_neg, ← Category.assoc f m₀ (L.d 1 2), hm₀, hk, neg_zero]
  let c := CokernelCofork.ofπ (-(m₀ ≫ L.d 1 2)) hc
  let z : IntegerConstant X ⟶ L.X 2 := hS.gIsCokernel.desc c
  have hz : g ≫ z = -(m₀ ≫ L.d 1 2) := Cofork.IsColimit.π_desc hS.gIsCokernel
  haveI : Epi g := hS.epi_g
  have hzClosed : z ≫ L.d 2 3 = 0 := by
    apply (cancel_epi g).mp
    rw [← Category.assoc g z (L.d 2 3), hz, Preadditive.neg_comp,
      Category.assoc m₀ (L.d 1 2) (L.d 2 3), L.d_comp_d,
      Limits.comp_zero, neg_zero, Limits.comp_zero]
  letI : ParacompactSpace X := (Homeomorph.Set.univ X).paracompactSpace_iff.mp
    (inferInstance : ParacompactSpace (⊤ : Opens X))
  let s := (integerHomIso X).hom.app (L.X 2) z
  have hs : (D X).d 2 3 s = 0 := by
    change (Global X).map (L.d 2 3) s = 0
    rw [← integerHom_apply_comp, hzClosed]
    exact (ConcreteCategory.hom ((integerHomIso X).hom.app (L.X 3))).map_zero
  obtain ⟨a, b, hab⟩ := exists_globalCochain_correction X s hs
  let q : IntegerConstant X ⟶ L.X 1 := (integerHomIso X).inv.app (L.X 1) b
  let t : IntegerConstant X ⟶ L.X 2 := (integerHomIso X).inv.app (L.X 2) (globalCochain X a)
  have hzForm : z = t + q ≫ L.d 1 2 :=
    integerHom_eq_inv_add_comp (X := X) (F := L.X 1) (G := L.X 2)
      (L.d 1 2) z (globalCochain X a) b hab
  have hd₀ : m₀ ≫ L.d 1 2 = -(g ≫ z) := by rw [hz, neg_neg]
  refine ⟨a, m₀ + g ≫ q, ?_, ?_⟩
  · rw [Preadditive.comp_add, hm₀, ← Category.assoc, hfg, Limits.zero_comp, add_zero]
  · change (m₀ + g ≫ q) ≫ L.d 1 2 = g ≫ (-t)
    rw [Preadditive.add_comp, hd₀, hzForm, Preadditive.comp_add, Category.assoc,
      Preadditive.comp_neg]
    abel

theorem singularClass_eq_pullback_boundary_of_lift_aux
    {T X : TopCat.{0}} [T2Space T] [ParacompactSpace T]
    [T2Space X] [∀ U : Opens X, ParacompactSpace U]
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (p : T ⟶ X) {M : TopCat.Sheaf AddCommGrpCat X}
    (f : (singularZeroQuotientSequence X).X₃ ⟶ M)
    (g : M ⟶ (TopCat.Sheaf.constantFunctor X).obj (AddCommGrpCat.of (ULift ℤ)))
    (hfg : f ≫ g = 0) (hS : (ShortComplex.mk f g hfg).ShortExact)
    (a : (SingularCochainComplex ℚ T).cycles 2)
    (m : M ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat p).obj (singularCochainSheaf ℚ T 1))
    (hm : f ≫ m = singularQuotientToOne X ≫ singularCochainSheafPullback ℚ p 1)
    (hd : m ≫ (TopCat.Sheaf.pushforward AddCommGrpCat p).map
        ((singularCochainSheafComplex ℚ T).d 1 2) =
      g ≫ (-((integerHomIso X).inv.app
        ((TopCat.Sheaf.pushforward AddCommGrpCat p).obj (singularCochainSheaf ℚ T 2)))
        ((singularGlobalComparison T).f 2 ((SingularCochainComplex ℚ T).iCycles 2 a))))
    (v : Cohomology ℚ X 2)
    (hv : comparison X hX 2 v =
      Sheaf.H.δ.{0} (singularZeroQuotient_shortExact X) 1 2 rfl
        (ShortComplex.ShortExact.extClass.{0} hS)) :
    (SingularCochainComplex ℚ T).homologyπ 2 a = cohomologyMap ℚ 2 p v := by
  let L := singularCochainSheafComplex ℚ X
  let N := singularCochainSheafComplex ℚ T
  let F := TopCat.Sheaf.pushforward AddCommGrpCat p
  let P := singularCochainSheafComplexPullback ℚ p
  let p₁ : L.X 1 ⟶ F.obj (N.X 1) := P.f 1
  let p₂ : L.X 2 ⟶ F.obj (N.X 2) := P.f 2
  let d : F.obj (N.X 1) ⟶ F.obj (N.X 2) := F.map (N.d 1 2)
  let I := integerHomIso X
  let k : (singularZeroQuotientSequence X).X₃ ⟶ L.X 1 := singularQuotientToOne X
  obtain ⟨a₀, m₀, hm₀, hd₀⟩ := exists_signed_base_lift X f g hfg hS
  have hclass : (Q X).homologyπ 2 a₀ = v := (comparison_linearEquiv X hX 2).1.1
    ((comparison_homologyπ_eq_boundary_of_lift X hX f g hfg hS a₀ m₀ hm₀ hd₀).trans hv.symm)
  let a' := HomologicalComplex.cyclesMap (singularCochainComplexMap ℚ p) 2 a₀
  have hπ : (Q T).homologyπ 2 a' = cohomologyMap ℚ 2 p v := by
    have h := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (singularCochainComplexMap ℚ p) 2) a₀
    change cohomologyMap ℚ 2 p ((Q X).homologyπ 2 a₀) = (Q T).homologyπ 2 a' at h
    exact h.symm.trans (congrArg (cohomologyMap ℚ 2 p) hclass)
  suffices (Q T).homologyπ 2 a = (Q T).homologyπ 2 a' from this.trans hπ
  let s₀ := globalCochain X a₀
  let s := globalCochain T a
  let s' := globalCochain T a'
  have hss : (Global X).map p₂ s₀ = s' := by
    have h := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (singularCochainComplexMap ℚ p) 2) a₀
    have hn := congrArg (fun φ => φ.f 2) (singularGlobalComparison_naturality p)
    have h₀ := ConcreteCategory.congr_hom hn ((Q X).iCycles 2 a₀)
    change (Q T).iCycles 2 a' = (singularCochainComplexMap ℚ p).f 2 ((Q X).iCycles 2 a₀) at h
    change (singularGlobalComparison T).f 2
      ((singularCochainComplexMap ℚ p).f 2 ((Q X).iCycles 2 a₀)) = (Global X).map p₂ s₀ at h₀
    exact h₀.symm.trans (congrArg ((singularGlobalComparison T).f 2) h.symm)
  let mPull : M ⟶ F.obj (N.X 1) := m₀ ≫ p₁
  let mT : M ⟶ F.obj (N.X 1) := m
  let u₀ : IntegerConstant X ⟶ L.X 2 := I.inv.app (L.X 2) s₀
  let u : IntegerConstant X ⟶ F.obj (N.X 2) := I.inv.app (F.obj (N.X 2)) s
  let u' : IntegerConstant X ⟶ F.obj (N.X 2) := I.inv.app (F.obj (N.X 2)) s'
  have hmPull : f ≫ mPull = k ≫ p₁ :=
    (Category.assoc f m₀ p₁).symm.trans (congrArg (· ≫ p₁) hm₀)
  have hmT : f ≫ mT = k ≫ p₁ := hm
  have hcomm : p₁ ≫ d = L.d 1 2 ≫ p₂ := P.comm 1 2
  have hdBase : m₀ ≫ L.d 1 2 = g ≫ (-u₀) := hd₀
  have hdT : mT ≫ d = g ≫ (-u) := hd
  have hnatural : u₀ ≫ p₂ = u' :=
    (integerHom_inv_apply_comp p₂ s₀).trans (congrArg (I.inv.app (F.obj (N.X 2))) hss)
  have hdPull : mPull ≫ d = g ≫ (-u') := by
    change (m₀ ≫ p₁) ≫ d = g ≫ (-u')
    rw [Category.assoc m₀ p₁ d, hcomm, ← Category.assoc m₀ (L.d 1 2) p₂, hdBase,
      Category.assoc g (-u₀) p₂, Preadditive.neg_comp, hnatural]
  have hzero : f ≫ (mPull - mT) = 0 := by
    rw [Preadditive.comp_sub, hmPull, hmT, sub_self]
  let c := CokernelCofork.ofπ (mPull - mT) hzero
  let b : IntegerConstant X ⟶ F.obj (N.X 1) := hS.gIsCokernel.desc c
  have hb : g ≫ b = mPull - mT := Cofork.IsColimit.π_desc hS.gIsCokernel
  haveI : Epi g := hS.epi_g
  let z := I.hom.app (F.obj (N.X 1)) b
  apply globalClass_eq_of_coboundary T a a' z
  change s - s' = (Global X).map d z
  have hbd : b ≫ d = u - u' := by
    apply (cancel_epi g).mp
    rw [← Category.assoc g b d, hb, Preadditive.sub_comp, hdPull, hdT, Preadditive.comp_sub,
      Preadditive.comp_neg, Preadditive.comp_neg, neg_sub_neg]
  let eval : (IntegerConstant X ⟶ F.obj (N.X 2)) →+ (D T).X 2 :=
    ConcreteCategory.hom (I.hom.app (F.obj (N.X 2)))
  have hu : eval u = s := (I.app (F.obj (N.X 2))).inv_hom_id_apply s
  have hu' : eval u' = s' := (I.app (F.obj (N.X 2))).inv_hom_id_apply s'
  exact (congrArg₂ (· - ·) hu hu').symm.trans
    ((eval.map_sub u u').symm.trans ((congrArg eval hbd).symm.trans (integerHom_apply_comp d b)))

end HodgeLean.Topology.RationalSheafComparison
