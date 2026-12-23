module

public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonDefs
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RationalInjectiveExtCocycleEquiv
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularQuotientOneCochain
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import Mathlib.CategoryTheory.Sites.LocallyBijective
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularInjectiveExtComparison
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularInjectiveCocycleComparison
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RationalExtBoundaryLift
import HodgeLean.Ported.Stacks.StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyPi

/-! # Proofs for lifts from extensions with constant integer quotient -/

@[expose] public noncomputable section

open AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CochainComplex.HomComplex
open HodgeLean.Foundations.Program HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Topology.RationalSheafComparison.ConstantQuotientLiftsProofs

private abbrev Sections {T : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat T) (V : Opens T) :=
  (F.obj.obj (op V) : Type)

private abbrev restrictSection {T : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat T)
    {W V : Opens T} (h : W ≤ V) : F.obj.obj (op V) ⟶ F.obj.obj (op W) :=
  F.obj.map (homOfLE h).op

private theorem restrictSection_restrict {T : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat T)
    {W V B : Opens T} (h : W ≤ V) (k : V ≤ B) (v : Sections F B) :
    restrictSection F h (restrictSection F k v) = restrictSection F (h.trans k) v := by
  rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp]
  rfl

private theorem restrictSection_app {T : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat T}
    (m : F ⟶ G) {W V : Opens T} (h : W ≤ V) (v : Sections F V) :
    restrictSection G h (m.hom.app (op V) v) = m.hom.app (op W) (restrictSection F h v) :=
  (NatTrans.naturality_apply m.hom (homOfLE h).op v).symm

private theorem sections_eq_of_nearby {T : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat T)
    {V : Opens T} (v u : Sections F V)
    (h : ∀ x ∈ V, ∃ (W : Opens T) (hWV : W ≤ V), x ∈ W ∧
      restrictSection F hWV v = restrictSection F hWV u) : v = u := by
  classical
  choose W hWV hx heq using fun x : V => h x x.property
  exact F.eq_of_locally_eq' W V (fun x => homOfLE (hWV x))
    (fun x hxV => Opens.mem_iSup.mpr ⟨⟨x, hxV⟩, hx ⟨x, hxV⟩⟩) v u heq

private theorem section_kernel_lift {T : TopCat.{0}} {A M C : TopCat.Sheaf AddCommGrpCat T}
    (f : A ⟶ M) (g : M ⟶ C) (hfg : f ≫ g = 0)
    (hS : (ShortComplex.mk f g hfg).ShortExact) (V : Opens T)
    (t : Sections M V) (ht : g.hom.app (op V) t = 0) :
    ∃ a : Sections A V, f.hom.app (op V) a = t := by
  let ev := sheafToPresheaf (Opens.grothendieckTopology T) AddCommGrpCat ⋙
    (evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (op V)
  let q : AddCommGrpCat.of ℤ ⟶ ev.obj M := AddCommGrpCat.ofHom (zmultiplesHom _ t)
  have hq : q ≫ ev.map g = 0 := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    change g.hom.app (op V) (n • t) = 0
    rw [map_zsmul, ht, smul_zero]
  have hk := isLimitForkMapOfIsLimit' ev hfg hS.fIsKernel
  let l : AddCommGrpCat.of ℤ ⟶ ev.obj A := hk.lift (KernelFork.ofι q hq)
  refine ⟨l 1, ?_⟩
  have hl := ConcreteCategory.congr_hom (Fork.IsLimit.lift_ι (t := KernelFork.ofι q hq) hk) (1 : ℤ)
  change f.hom.app (op V) (l 1) = (1 : ℤ) • t at hl
  exact hl.trans (one_smul ℤ t)

private abbrev IntegerPresheaf (T : TopCat.{0}) : (Opens T)ᵒᵖ ⥤ AddCommGrpCat :=
  (Functor.const _).obj (AddCommGrpCat.of (ULift ℤ))

private abbrev integerSection {T : TopCat.{0}} (V : Opens T) (n : ℤ) :=
  (toSheafify (Opens.grothendieckTopology T) (IntegerPresheaf T)).app (op V) ⟨n⟩

private theorem restrict_integerSection {T : TopCat.{0}} {W V : Opens T} (h : W ≤ V)
    (n : ℤ) :
    restrictSection ((TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of (ULift ℤ)))
      h (integerSection V n) = integerSection W n :=
  (NatTrans.naturality_apply (toSheafify (Opens.grothendieckTopology T) (IntegerPresheaf T))
    (homOfLE h).op (ULift.up n)).symm

private theorem integerSection_injective {T : TopCat.{0}} {V : Opens T}
    (x : V) : Function.Injective (integerSection V) := by
  intro n k h
  have hc := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology T)
    (toSheafify (Opens.grothendieckTopology T) (IntegerPresheaf T)) (X := op V) ⟨n⟩ ⟨k⟩ h
  obtain ⟨W, q, hq, _⟩ := (Opens.mem_grothendieckTopology T).mp hc x x.property
  exact congrArg ULift.down (show (ULift.up n : ULift ℤ) = ULift.up k from hq)

theorem exists_sheafMorphism_of_local_lifts_of_one_aux
    {T : TopCat.{0}} {ι : Type} (U : ι → Opens T) (hU : ∀ x : T, ∃ i, x ∈ U i)
    {A M F G : TopCat.Sheaf AddCommGrpCat T}
    (f : A ⟶ M)
    (g : M ⟶ (TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of (ULift ℤ)))
    (hfg : f ≫ g = 0) (hS : (ShortComplex.mk f g hfg).ShortExact)
    (j : A ⟶ F) (d : F ⟶ G) (hj : j ≫ d = 0)
    (w : (TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ G)
    (s : ∀ i, M.obj.obj (op (U i))) (b : ∀ i, F.obj.obj (op (U i)))
    (hs : ∀ i, g.hom.app (op (U i)) (s i) =
      (toSheafify (Opens.grothendieckTopology T)
        ((Functor.const _).obj (AddCommGrpCat.of (ULift ℤ)))).app (op (U i)) ⟨1⟩)
    (hb : ∀ i, d.hom.app (op (U i)) (b i) =
      w.hom.app (op (U i)) (g.hom.app (op (U i)) (s i)))
    (hab : ∀ i k, ∃ a : A.obj.obj (op (U i ⊓ U k)),
      M.obj.map (homOfLE (inf_le_left : U i ⊓ U k ≤ U i)).op (s i) -
        M.obj.map (homOfLE (inf_le_right : U i ⊓ U k ≤ U k)).op (s k) =
          f.hom.app (op (U i ⊓ U k)) a ∧
      F.obj.map (homOfLE (inf_le_left : U i ⊓ U k ≤ U i)).op (b i) -
        F.obj.map (homOfLE (inf_le_right : U i ⊓ U k ≤ U k)).op (b k) =
          j.hom.app (op (U i ⊓ U k)) a) :
    ∃ m : M ⟶ F, f ≫ m = j ∧ m ≫ d = g ≫ w := by
  classical
  let C := (TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of (ULift ℤ))
  let source {V : Opens T} {i : ι} (h : V ≤ U i) (a : Sections A V) (n : ℤ) :
      Sections M V := f.hom.app (op V) a + n • restrictSection M h (s i)
  let target {V : Opens T} {i : ι} (h : V ≤ U i) (a : Sections A V) (n : ℤ) :
      Sections F V := j.hom.app (op V) a + n • restrictSection F h (b i)
  have rsource {W V : Opens T} {i : ι} (k : W ≤ V) (h : V ≤ U i)
      (a : Sections A V) (n : ℤ) :
      restrictSection M k (source h a n) =
        source (k.trans h) (restrictSection A k a) n := by
    dsimp only [source]
    rw [map_add, restrictSection_app, map_zsmul, restrictSection_restrict]
  have rtarget {W V : Opens T} {i : ι} (k : W ≤ V) (h : V ≤ U i)
      (a : Sections A V) (n : ℤ) :
      restrictSection F k (target h a n) =
        target (k.trans h) (restrictSection A k a) n := by
    dsimp only [target]
    rw [map_add, restrictSection_app, map_zsmul, restrictSection_restrict]
  have gf (V : Opens T) (a : Sections A V) :
      g.hom.app (op V) (f.hom.app (op V) a) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app (op V)) hfg) a
  have gs {V : Opens T} {i : ι} (h : V ≤ U i) (n : ℤ) :
      g.hom.app (op V) (n • restrictSection M h (s i)) = integerSection V n := by
    rw [map_zsmul, ← restrictSection_app, hs, restrict_integerSection]
    change n • integerSection V 1 = integerSection V n
    rw [← map_zsmul]
    congr 1
    exact ULift.ext (mul_one n)
  have localRep {V : Opens T} (t : Sections M V) (x : T) (hx : x ∈ V)
      (i : ι) (hi : x ∈ U i) :
      ∃ (W : Opens T) (k : W ≤ V) (h : W ≤ U i) (a : Sections A W) (n : ℤ),
        x ∈ W ∧ restrictSection M k t = source h a n := by
    let q : Sections C V := g.hom.app (op V) t
    have hq := Presheaf.imageSieve_mem (Opens.grothendieckTopology T)
      (toSheafify (Opens.grothendieckTopology T) (IntegerPresheaf T)) (U := op V) q
    obtain ⟨B, iBV, ⟨n, hn⟩, hxB⟩ := (Opens.mem_grothendieckTopology T).mp hq x hx
    let W := B ⊓ U i
    let k : W ≤ V := inf_le_left.trans iBV.le
    let h : W ≤ U i := inf_le_right
    have hn' : g.hom.app (op W) (restrictSection M k t) = integerSection W n.down := by
      rw [← restrictSection_app, ← restrictSection_restrict C inf_le_left iBV.le q]
      change restrictSection C inf_le_left (restrictSection C iBV.le q) = _
      rw [← show integerSection B n.down = restrictSection C iBV.le q from hn,
        restrict_integerSection]
    obtain ⟨a, ha⟩ := section_kernel_lift f g hfg hS W
      (restrictSection M k t - n.down • restrictSection M h (s i)) (by
        rw [map_sub, hn', gs h, sub_self])
    exact ⟨W, k, h, a, n.down, ⟨hxB, hi⟩, (eq_add_of_sub_eq ha.symm)⟩
  have agree {V : Opens T} {i k : ι} (hi : V ≤ U i) (hk : V ≤ U k)
      (a c : Sections A V) (n p : ℤ) (e : source hi a n = source hk c p) :
      target hi a n = target hk c p := by
    apply sections_eq_of_nearby F
    intro x hx
    refine ⟨V, le_rfl, hx, ?_⟩
    have hn := congrArg (fun t : Sections M V => g.hom.app (op V) t) e
    dsimp only [source] at hn
    simp only [map_add, gf, zero_add, gs] at hn
    have hnp := integerSection_injective ⟨x, hx⟩ hn
    subst p
    obtain ⟨z, hzM, hzF⟩ := hab i k
    let h := le_inf hi hk
    have hzM' := congrArg (fun t => restrictSection M h t) hzM
    have hzF' := congrArg (fun t => restrictSection F h t) hzF
    simp only [map_sub, restrictSection_restrict, restrictSection_app] at hzM' hzF'
    haveI : Mono f := hS.mono_f
    haveI : Mono (f.hom.app (op V)) :=
      (NatTrans.mono_iff_mono_app ((sheafToPresheaf (Opens.grothendieckTopology T)
        AddCommGrpCat).map f)).mp inferInstance (op V)
    have hac : c = a + n • restrictSection A h z := by
      apply (AddCommGrpCat.mono_iff_injective (f.hom.app (op V))).mp inferInstance
      dsimp only [source] at e
      rw [map_add, map_zsmul, ← hzM', smul_sub, ← add_sub_assoc, e, add_sub_cancel_right]
    have he : target hi a n = target hk c n := by
      dsimp only [target]
      rw [hac, map_add, map_zsmul, ← hzF', smul_sub, ← add_sub_assoc, sub_add_cancel]
    exact congrArg (restrictSection F le_rfl) he
  have agree_restrictions {W V B : Opens T} {i i' : ι} (l : W ≤ V) (r : W ≤ B)
      (hi : V ≤ U i) (hi' : B ≤ U i') (a : Sections A V) (c : Sections A B) (n p : ℤ)
      (e : restrictSection M l (source (i := i) hi a n) =
        restrictSection M r (source (i := i') hi' c p)) :
      restrictSection F l (target (i := i) hi a n) =
        restrictSection F r (target (i := i') hi' c p) := by
    rw [rtarget (i := i) l hi a n, rtarget (i := i') r hi' c p]
    exact agree (i := i) (k := i') (l.trans hi) (r.trans hi') (restrictSection A l a)
      (restrictSection A r c) n p
      ((rsource (i := i) l hi a n).symm.trans (e.trans (rsource (i := i') r hi' c p)))
  have hspecific {V : Opens T} (t : Sections M V) :
      ∃ u : Sections F V, ∀ (W : Opens T) (k : W ≤ V) (i : ι) (h : W ≤ U i)
        (a : Sections A W) (n : ℤ), restrictSection M k t = source (i := i) h a n →
          restrictSection F k u = target (i := i) h a n := by
    choose chart hchart using fun x : V => hU x
    choose W k h a n hx ht using fun x : V => localRep t x x.property (chart x) (hchart x)
    have hcover : V ≤ iSup W := fun x hxV => Opens.mem_iSup.mpr ⟨⟨x, hxV⟩, hx ⟨x, hxV⟩⟩
    obtain ⟨u, hu, _⟩ := F.existsUnique_gluing' W V (fun x => homOfLE (k x))
      hcover (fun x => target (i := chart x) (h x) (a x) (n x)) (by
        intro x y
        exact agree_restrictions (i := chart x) (i' := chart y) inf_le_left inf_le_right
          (h x) (h y) (a x) (a y) (n x) (n y) (by
            rw [← ht x, ← ht y, restrictSection_restrict M inf_le_left (k x),
              restrictSection_restrict M inf_le_right (k y)]))
    refine ⟨u, ?_⟩
    intro B l i hBi c p hrep
    apply sections_eq_of_nearby F
    intro x hxB
    let y : V := ⟨x, l hxB⟩
    refine ⟨B ⊓ W y, inf_le_left, ⟨hxB, hx y⟩, ?_⟩
    rw [restrictSection_restrict F inf_le_left l,
      ← restrictSection_restrict F inf_le_right (k y), hu y]
    exact agree_restrictions (i := chart y) (i' := i) inf_le_right inf_le_left
      (h y) hBi (a y) c (n y) p (by
        rw [← ht y, ← hrep, restrictSection_restrict M inf_le_right (k y),
          restrictSection_restrict M inf_le_left l])
  let value (V : Opens T) (t : Sections M V) := (hspecific t).choose
  have value_spec {V B : Opens T} {t : Sections M V} {i : ι} (k : B ≤ V)
      (h : B ≤ U i) (a : Sections A B) (n : ℤ)
      (e : restrictSection M k t = source h a n) :
      restrictSection F k (value V t) = target h a n :=
    (hspecific t).choose_spec B k i h a n e
  let m : M ⟶ F := ⟨{
    app V := AddCommGrpCat.ofHom {
      toFun := value V.unop
      map_zero' := by
        apply sections_eq_of_nearby F
        intro x hx
        obtain ⟨i, hi⟩ := hU x
        refine ⟨V.unop ⊓ U i, inf_le_left, ⟨hx, hi⟩, ?_⟩
        rw [value_spec (i := i) inf_le_left inf_le_right 0 0, map_zero]
        · simp only [target, map_zero, zero_smul, add_zero]
        · simp only [source, map_zero, zero_smul, add_zero]
      map_add' := by
        intro t u
        apply sections_eq_of_nearby F
        intro x hx
        obtain ⟨i, hi⟩ := hU x
        obtain ⟨B, k, h, a, n, hxB, ht⟩ := localRep t x hx i hi
        obtain ⟨D, l, h', c, p, hxD, hu⟩ := localRep u x hx i hi
        let B' := B ⊓ D
        let k' : B' ≤ V.unop := inf_le_left.trans k
        let h'' : B' ≤ U i := inf_le_left.trans h
        have ht' : restrictSection M k' t = source h'' (restrictSection A inf_le_left a) n := by
          rw [← restrictSection_restrict M inf_le_left k, ht, rsource]
        have hu' : restrictSection M k' u = source h'' (restrictSection A inf_le_right c) p := by
          rw [← restrictSection_restrict M inf_le_right l, hu, rsource]
        refine ⟨B', k', ⟨hxB, hxD⟩, ?_⟩
        have hadd : restrictSection M k' (t + u) =
            source h'' (restrictSection A inf_le_left a + restrictSection A inf_le_right c)
              (n + p) := by
          rw [map_add, ht', hu']
          dsimp only [source]
          rw [map_add, add_zsmul]
          exact add_add_add_comm
            (f.hom.app (op B') (restrictSection A inf_le_left a))
            (n • restrictSection M h'' (s i))
            (f.hom.app (op B') (restrictSection A inf_le_right c))
            (p • restrictSection M h'' (s i))
        rw [value_spec k' h'' _ _ hadd, map_add, value_spec k' h'' _ _ ht',
          value_spec k' h'' _ _ hu']
        dsimp only [target]
        rw [map_add, add_zsmul]
        exact (add_add_add_comm
          (j.hom.app (op B') (restrictSection A inf_le_left a))
          (n • restrictSection F h'' (b i))
          (j.hom.app (op B') (restrictSection A inf_le_right c))
          (p • restrictSection F h'' (b i))).symm }
    naturality V W q := by
      ext t
      change value W.unop (restrictSection M q.unop.le t) =
        restrictSection F q.unop.le (value V.unop t)
      apply sections_eq_of_nearby F
      intro x hx
      obtain ⟨i, hi⟩ := hU x
      obtain ⟨B, k, h, a, n, hxB, ht⟩ := localRep (restrictSection M q.unop.le t) x hx i hi
      exact ⟨B, k, hxB, (value_spec k h a n ht).trans
        (by rw [restrictSection_restrict, value_spec _ h a n (by
          rw [← restrictSection_restrict M k q.unop.le, ht])])⟩ }⟩
  refine ⟨m, ?_, ?_⟩
  · ext V a
    change value V.unop (f.hom.app V a) = j.hom.app V a
    apply sections_eq_of_nearby F
    intro x hx
    obtain ⟨i, hi⟩ := hU x
    let B := V.unop ⊓ U i
    let k : B ≤ V.unop := inf_le_left
    let h : B ≤ U i := inf_le_right
    have ht : restrictSection M k (f.hom.app V a) =
        source (i := i) h (restrictSection A k a) 0 := by
      rw [restrictSection_app f k a]
      simp only [source, zero_smul, add_zero]
    refine ⟨B, k, ⟨hx, hi⟩, ?_⟩
    rw [value_spec (i := i) k h (restrictSection A k a) 0 ht, restrictSection_app j k a]
    simp only [target, zero_smul, add_zero]
  · ext V t
    change d.hom.app V (value V.unop t) = w.hom.app V (g.hom.app V t)
    apply sections_eq_of_nearby G
    intro x hx
    obtain ⟨i, hi⟩ := hU x
    obtain ⟨B, k, h, a, n, hxB, ht⟩ := localRep t x hx i hi
    refine ⟨B, k, hxB, ?_⟩
    have hj' : d.hom.app (op B) (j.hom.app (op B) a) = 0 :=
      ConcreteCategory.congr_hom (congrArg (fun r => r.hom.app (op B)) hj) a
    rw [restrictSection_app d, value_spec k h a n ht, restrictSection_app w,
      restrictSection_app g, ht]
    simp only [source, target, map_add, map_zsmul, hj', gf, zero_add]
    rw [← restrictSection_app d, hb, restrictSection_app w, restrictSection_app g]

private theorem shifted_iso_cancel {C : Type*} [Category* C] (F : C ⥤ C) {X Y W : C}
    (j : X ⟶ Y) [IsIso j] (r : W ⟶ F.obj Y) :
    r ≫ F.map (inv j ≫ 𝟙 X) ≫ F.map j = r := by
  rw [Category.comp_id, ← F.map_comp, IsIso.inv_hom_id, F.map_id, Category.comp_id]

private theorem comparison_resolution_ext {T : TopCat.{0}}
    (z : Cocycle ((CochainComplex.singleFunctor _ 0).obj
      ((TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of (ULift ℤ))))
      (rationalConstantInjectiveComplex T) 2) :
    rationalInjectiveExtCocycleEquiv T _ 2
      ((resolution T).extAddEquivCohomologyClass.symm (CohomologyClass.mk z)) =
      CohomologyClass.mk z := by
  let C := TopCat.Sheaf AddCommGrpCat T
  let A := (TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of (ULift ℤ))
  letI : HasDerivedCategory C := HasDerivedCategory.standard C
  let K := (resolution T).cochainComplex
  letI : K.IsKInjective :=
    CochainComplex.isKInjective_of_injective _ 0
  let e := CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass
    ((CochainComplex.singleFunctor C 0).obj A) K 2
  let ξ : Abelian.Ext.{0} A 𝓒[T; AddCommGrpCat.of ℚ] 2 :=
    (resolution T).extAddEquivCohomologyClass.symm (CohomologyClass.mk z)
  have h : ξ.hom ≫
      (CategoryTheory.shiftFunctor (DerivedCategory C) (2 : ℤ)).map
        (DerivedCategory.Q.map (resolution T).ι') =
      e.symm (CohomologyClass.mk z) := by
    have hξ := (resolution T).extEquivCohomologyClass_symm_mk_hom.{0} z
    change ξ.hom = _ at hξ
    refine Eq.trans ?_ (CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass_symm_mk
      ((CochainComplex.singleFunctor C 0).obj A) K 2 z).symm
    rw [hξ, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
    simp only [Category.assoc, DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom,
      Iso.refl_inv, NatTrans.id_app, Category.id_comp]
    let Q : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
    let j := Q.map (resolution T).ι'
    letI hj : IsIso j := (DerivedCategory.isIso_Q_map_iff_quasiIso C (resolution T).ι').mpr
      inferInstance
    let F := CategoryTheory.shiftFunctor (DerivedCategory C) (2 : ℤ)
    let r := ShiftedHom.map (Cocycle.equivHomShift.symm z) Q
    exact @shifted_iso_cancel _ _ F _ _ _ j hj r
  change rationalInjectiveExtCocycleEquiv T A 2 ξ = _
  exact (rationalInjectiveExtCocycleEquiv_apply T A 2 ξ).trans
    ((congrArg e h).trans (e.apply_symm_apply _))

private theorem mapped_homologyπ {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (S : ShortComplex C) (F : C ⥤ D) [F.Additive]
    [F.PreservesLeftHomologyOf S] :
    F.map S.homologyπ ≫ (S.mapHomologyIso F).inv =
      (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ := by
  apply (cancel_mono (S.mapHomologyIso F).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  exact (S.mapCyclesIso_inv_comp_homologyπ F).symm

set_option maxHeartbeats 400000 in
/-- The degree-two comparison carries a singular cocycle to its image in the fixed
injective resolution. -/
theorem comparison_representation (T : TopCat.{0})
    (hT : ∀ (x : T) (U : Opens T), x ∈ U →
      ∃ V : Opens T, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (a : (SingularCochainComplex ℚ T).cycles 2) :
    let I := (resolution T).cocomplex
    let ρ := singularToConstantInjectiveResolution T hT
    let v := (singularGlobalComparison T).f 2 ((SingularCochainComplex ℚ T).iCycles 2 a)
    let w := (integerHomIso T).inv.app (singularCochainSheaf ℚ T 2) v ≫ ρ.f 2 ≫
      (I.extendXIso ComplexShape.embeddingUpNat (i := 2) rfl).inv
    ∃ hw : w ≫ (rationalConstantInjectiveComplex T).d 2 3 = 0,
      rationalInjectiveExtCocycleEquiv T _ 2
        (comparison T hT 2 ((SingularCochainComplex ℚ T).homologyπ 2 a)) =
        CohomologyClass.mk (Cocycle.fromSingleMk w (zero_add 2) 3 rfl hw) := by
  dsimp only
  let I := (resolution T).cocomplex
  let K := rationalConstantInjectiveComplex T
  let ρ := singularToConstantInjectiveResolution T hT
  let Γ := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
  let E := ComplexShape.embeddingUpNat
  let A := (TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of (ULift ℤ))
  let Q := SingularCochainComplex ℚ T
  let F := forget₂ (ModuleCat ℚ) AddCommGrpCat
  let B := (Γ.mapHomologicalComplex (.up ℕ)).obj I
  let D := TopCat.Sheaf.globalSectionsComplexInt T K
  let R := HomologicalComplex.mapExtendCanonicalIso Γ I E
  let e := I.extendXIso E (i := 2) (i' := 2) rfl
  let a₀ := ((Q.sc 2).mapCyclesIso F).inv a
  let a₁ := HomologicalComplex.cyclesMap (comparisonComplex T hT) 2 a₀
  let a₂ := (B.extendCyclesIso E (j := 2) (j' := 2) rfl).inv a₁
  let a₃ : D.cycles 2 := HomologicalComplex.cyclesMap R.inv 2 a₂
  let v := (singularGlobalComparison T).f 2 (Q.iCycles 2 a)
  let w : A ⟶ K.X 2 := (integerHomIso T).inv.app (singularCochainSheaf ℚ T 2) v ≫
    ρ.f 2 ≫ e.inv
  have h₀ : ((F.mapHomologicalComplex (.up ℕ)).obj Q).iCycles 2 a₀ = Q.iCycles 2 a := by
    have h := ConcreteCategory.congr_hom ((Q.sc 2).mapCyclesIso_hom_iCycles F) a₀
    change Q.iCycles 2 (((Q.sc 2).mapCyclesIso F).hom a₀) =
      ((F.mapHomologicalComplex (.up ℕ)).obj Q).iCycles 2 a₀ at h
    rw [show ((Q.sc 2).mapCyclesIso F).hom a₀ = a from
      ((Q.sc 2).mapCyclesIso F).inv_hom_id_apply a] at h
    exact h.symm
  have h₁ : B.iCycles 2 a₁ = Γ.map (ρ.f 2) v := by
    have h := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (comparisonComplex T hT) 2) a₀
    change B.iCycles 2 a₁ = (comparisonComplex T hT).f 2
      (((F.mapHomologicalComplex (.up ℕ)).obj Q).iCycles 2 a₀) at h
    rw [h, h₀]
    rfl
  have hR : R.inv.f 2 = (B.extendXIso E (i := 2) (i' := 2) rfl).hom ≫ Γ.map e.inv := by
    apply (cancel_epi (R.hom.f 2)).mp
    have h := congrArg (fun (f : D ⟶ D) => f.f (2 : ℤ)) R.hom_inv_id
    change R.hom.f 2 ≫ R.inv.f 2 = 𝟙 _ at h
    rw [h, HomologicalComplex.mapExtendCanonicalIso_hom_f Γ I E (i := 2) (j := 2) rfl]
    change 𝟙 _ = (Γ.map e.hom ≫ _) ≫ _
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Γ.map_comp, e.hom_inv_id, Γ.map_id]
  have h₃ : D.iCycles 2 a₃ = Γ.map e.inv (Γ.map (ρ.f 2) v) := by
    have ha := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i R.inv 2) a₂
    change D.iCycles 2 a₃ = R.inv.f 2 ((B.extend E).iCycles 2 a₂) at ha
    have hb := ConcreteCategory.congr_hom (B.extendCyclesIso_inv_iCycles E
      (j := 2) (j' := 2) rfl) a₁
    change (B.extend E).iCycles 2 a₂ =
      (B.extendXIso E (i := 2) (i' := 2) rfl).inv (B.iCycles 2 a₁) at hb
    rw [ha, hb, h₁, hR, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  have hw' : (integerHomIso T).inv.app (K.X 2) (D.iCycles 2 a₃) = w := by
    rw [h₃]
    exact (NatTrans.naturality_apply (integerHomIso T).inv e.inv _).trans
      (congrArg (fun u => u ≫ e.inv)
        (NatTrans.naturality_apply (integerHomIso T).inv (ρ.f 2) v))
  have hw : w ≫ K.d 2 3 = 0 := by
    have h := NatTrans.naturality_apply (integerHomIso T).inv (K.d 2 3) (D.iCycles 2 a₃)
    change (integerHomIso T).inv.app (K.X 3) (Γ.map (K.d 2 3) (D.iCycles 2 a₃)) =
      (integerHomIso T).inv.app (K.X 2) (D.iCycles 2 a₃) ≫ K.d 2 3 at h
    have hz := ConcreteCategory.congr_hom (D.iCycles_d 2 3) a₃
    change Γ.map (K.d 2 3) (D.iCycles 2 a₃) = 0 at hz
    rw [hz, map_zero, hw'] at h
    exact h.symm
  refine ⟨hw, ?_⟩
  have hp₀ : ((Q.sc 2).mapHomologyIso F).inv (Q.homologyπ 2 a) =
      ((F.mapHomologicalComplex (.up ℕ)).obj Q).homologyπ 2 a₀ :=
    ConcreteCategory.congr_hom (mapped_homologyπ (Q.sc 2) F) a
  have hp₁ : HomologicalComplex.homologyMap (comparisonComplex T hT) 2
      (((F.mapHomologicalComplex (.up ℕ)).obj Q).homologyπ 2 a₀) = B.homologyπ 2 a₁ :=
    ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (comparisonComplex T hT) 2) a₀
  have hp₂ : (B.extendHomologyIso E (j := 2) (j' := 2) rfl).inv (B.homologyπ 2 a₁) =
      (B.extend E).homologyπ 2 a₂ :=
    ConcreteCategory.congr_hom
      (B.homologyπ_extendHomologyIso_inv E (j := 2) (j' := 2) rfl) a₁
  have hp₃ : HomologicalComplex.homologyMap R.inv 2 ((B.extend E).homologyπ 2 a₂) =
      D.homologyπ 2 a₃ :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality R.inv 2) a₂
  have hcomp : comparison T hT 2 (Q.homologyπ 2 a) =
      resolutionCohomologyEquiv T 2 (D.homologyπ 2 a₃) := by
    change resolutionCohomologyEquiv T 2 (HomologicalComplex.homologyMap R.inv 2
      ((B.extendHomologyIso E (j := 2) (j' := 2) rfl).inv
        (HomologicalComplex.homologyMap (comparisonComplex T hT) 2
          (((Q.sc 2).mapHomologyIso F).inv (Q.homologyπ 2 a))))) = _
    exact congrArg (resolutionCohomologyEquiv T 2)
      ((congrArg _ ((congrArg _ ((congrArg _ hp₀).trans hp₁)).trans hp₂)).trans hp₃)
  rw [hcomp]
  let J := integerHomComplexIso T K
  let H := CochainComplex.HomComplex ((CochainComplex.singleFunctor _ 0).obj A) K
  let z := Cocycle.fromSingleMk w (zero_add 2) 3 rfl hw
  let L := CochainComplex.HomComplex.leftHomologyData ((CochainComplex.singleFunctor _ 0).obj A) K 2
  let az : H.cycles 2 := L.cyclesIso.inv z
  have haz : HomologicalComplex.cyclesMap J.inv 2 a₃ = az := by
    apply (AddCommGrpCat.mono_iff_injective (H.iCycles 2)).mp inferInstance
    have h₄ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i J.inv 2) a₃
    have h₅ := ConcreteCategory.congr_hom L.cyclesIso_inv_comp_iCycles z
    change H.iCycles 2 (HomologicalComplex.cyclesMap J.inv 2 a₃) =
      J.inv.f 2 (D.iCycles 2 a₃) at h₄
    change H.iCycles 2 az = (z : Cochain _ _ 2) at h₅
    rw [h₄, h₅]
    change (Cochain.fromSingleEquiv (zero_add (2 : ℤ))).symm
      ((integerHomIso T).inv.app (K.X 2) (D.iCycles 2 a₃)) = _
    rw [hw']
    rfl
  have hp := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality J.inv 2) a₃
  change HomologicalComplex.homologyMap J.inv 2 (D.homologyπ 2 a₃) =
    H.homologyπ 2 (HomologicalComplex.cyclesMap J.inv 2 a₃) at hp
  have hz' : (CochainComplex.HomComplex.homologyAddEquiv _ _ 2) (H.homologyπ 2 az) =
      CohomologyClass.mk z :=
    (ConcreteCategory.congr_hom L.homologyπ_comp_homologyIso_hom az).trans
      (congrArg CohomologyClass.mk (L.cyclesIso.inv_hom_id_apply z))
  change rationalInjectiveExtCocycleEquiv T _ 2 ((resolution T).extAddEquivCohomologyClass.symm
    ((CochainComplex.HomComplex.homologyAddEquiv _ _ 2)
      (HomologicalComplex.homologyMap J.inv 2 (D.homologyπ 2 a₃)))) = _
  rw [hp, haz]
  let toRepresentative (c : CohomologyClass ((CochainComplex.singleFunctor _ 0).obj A) K 2) :=
    rationalInjectiveExtCocycleEquiv T A 2 ((resolution T).extAddEquivCohomologyClass.symm c)
  exact (congrArg toRepresentative hz').trans (comparison_resolution_ext z)

theorem comparison_homologyπ_eq_boundary_of_lift_aux
    (T : TopCat.{0})
    (hT : ∀ (x : T) (U : Opens T), x ∈ U → ∃ V : Opens T, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    {M : TopCat.Sheaf AddCommGrpCat T}
    (f : (singularZeroQuotientSequence T).X₃ ⟶ M)
    (g : M ⟶ (TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of (ULift ℤ)))
    (hfg : f ≫ g = 0) (hS : (ShortComplex.mk f g hfg).ShortExact)
    (a : (SingularCochainComplex ℚ T).cycles 2)
    (m : M ⟶ singularCochainSheaf ℚ T 1)
    (hm : f ≫ m = singularQuotientToOne T)
    (hd : m ≫ (singularCochainSheafComplex ℚ T).d 1 2 =
      g ≫ (-((integerHomIso T).inv.app (singularCochainSheaf ℚ T 2))
        ((singularGlobalComparison T).f 2 ((SingularCochainComplex ℚ T).iCycles 2 a)))) :
    comparison T hT 2 ((SingularCochainComplex ℚ T).homologyπ 2 a) =
      Sheaf.H.δ.{0} (singularZeroQuotient_shortExact T) 1 2 rfl
        (ShortComplex.ShortExact.extClass.{0} hS) := by
  let I := (resolution T).cocomplex
  let K := rationalConstantInjectiveComplex T
  let E := ComplexShape.embeddingUpNat
  let ρ := singularToConstantInjectiveResolution T hT
  let e₁ := I.extendXIso E (i := 1) (i' := 1) rfl
  let e₂ := I.extendXIso E (i := 2) (i' := 2) rfl
  let v := (singularGlobalComparison T).f 2 ((SingularCochainComplex ℚ T).iCycles 2 a)
  let t := (integerHomIso T).inv.app (singularCochainSheaf ℚ T 2) v
  let w := t ≫ ρ.f 2 ≫ e₂.inv
  let b := -(m ≫ ρ.f 1 ≫ e₁.inv)
  let q := (singularInjectiveZeroQuotientMap T hT).τ₃
  let z : (singularZeroQuotientSequence T).X₃ ⟶ K.X 1 := -(q ≫ injectiveQuotientIntegerOne T)
  let S := ShortComplex.mk f g hfg
  have hz : z ≫ K.d 1 2 = 0 := by
    dsimp only [z, K]
    rw [Preadditive.neg_comp, Category.assoc, injectiveQuotientIntegerOne_cycle,
      Limits.comp_zero, neg_zero]
  have he : rationalInjectiveExtCocycleEquiv T _ 1
      ((singularZeroQuotient_shortExact T).extClass.{0}) =
      CohomologyClass.mk (Cocycle.fromSingleMk z (zero_add 1) 2 rfl hz) := by
    rw [singularQuotientExt_injective T hT]
    refine (rationalInjectiveExtCocycleEquiv_quotient T q).trans ?_
    exact congrArg CohomologyClass.mk
      (Cocycle.fromSingleMk_neg (q ≫ injectiveQuotientIntegerOne T) (zero_add 1) 2 rfl
        (by rw [Category.assoc, injectiveQuotientIntegerOne_cycle, Limits.comp_zero])).symm
  have hb : S.f ≫ b = z := by
    dsimp only [S, ShortComplex.mk, b, z]
    rw [Preadditive.comp_neg, ← Category.assoc f m, hm]
    congr 1
    have hq : q ≫ injectiveZeroQuotientToOne T = singularQuotientToOne T ≫ ρ.f 1 :=
      singularInjectiveQuotient_comp_one T hT
    calc
      _ = (singularQuotientToOne T ≫ ρ.f 1) ≫ e₁.inv := (Category.assoc _ _ _).symm
      _ = (q ≫ injectiveZeroQuotientToOne T) ≫ e₁.inv := congrArg (· ≫ e₁.inv) hq.symm
      _ = _ := Category.assoc _ _ _
  have hd' : S.g ≫ w = b ≫ K.d 1 2 := by
    let L := singularCochainSheafComplex ℚ T
    let m₁ : M ⟶ L.X 1 := m
    let t₂ : S.X₃ ⟶ L.X 2 := t
    let ρ₀ : L ⟶ I := ρ
    let d := (I.extend E).d 1 2
    let p := ρ₀.f 2 ≫ e₂.inv
    let b₀ := m₁ ≫ ρ₀.f 1 ≫ e₁.inv
    have hstep : ρ₀.f 1 ≫ e₁.inv ≫ d = L.d 1 2 ≫ p := by
      calc
        _ = (ρ₀.f 1 ≫ I.d 1 2) ≫ e₂.inv := by
          rw [show d = e₁.hom ≫ I.d 1 2 ≫ e₂.inv from
            I.extend_d_eq E (i := 1) (j := 2) (i' := 1) (j' := 2) rfl rfl]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
        _ = (L.d 1 2 ≫ ρ₀.f 2) ≫ e₂.inv := congrArg (· ≫ e₂.inv) (ρ₀.comm 1 2)
        _ = _ := Category.assoc _ _ _
    have hd₀ : m₁ ≫ L.d 1 2 = g ≫ (-t₂) := hd
    have hmap : b₀ ≫ d = -(g ≫ t₂ ≫ p) := by
      calc
        _ = m₁ ≫ (ρ₀.f 1 ≫ e₁.inv ≫ d) := by simp only [b₀, Category.assoc]
        _ = m₁ ≫ L.d 1 2 ≫ p := congrArg (m₁ ≫ ·) hstep
        _ = (m₁ ≫ L.d 1 2) ≫ p := (Category.assoc _ _ _).symm
        _ = (g ≫ (-t₂)) ≫ p := congrArg (· ≫ p) hd₀
        _ = _ := by rw [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc]
    have hsign : (-(b₀)) ≫ d = g ≫ t₂ ≫ p := by
      rw [Preadditive.neg_comp, hmap, neg_neg]
    exact hsign.symm
  obtain ⟨hw, ha⟩ := comparison_representation T hT a
  apply (rationalInjectiveExtCocycleEquiv T _ 2).injective
  refine ha.trans ?_
  exact (rationalExt_boundary_lift T S hS _ b z w hz hw he hb hd').symm

#print axioms exists_sheafMorphism_of_local_lifts_of_one_aux
#print axioms comparison_homologyπ_eq_boundary_of_lift_aux

end HodgeLean.Topology.RationalSheafComparison.ConstantQuotientLiftsProofs
