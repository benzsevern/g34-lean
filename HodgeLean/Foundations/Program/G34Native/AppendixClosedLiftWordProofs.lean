module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWordDefs
import HodgeLean.Foundations.Program.G34Native.PeripheralStemPrefixDifference
import HodgeLean.Foundations.Program.PrymParabolicRealization
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cGeneration

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Topology
open HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells

namespace HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWord

local notation "C₀" => markedPrintedCover printedCoverBase

namespace Proofs

private theorem wordClass_cons (i : Fin 20) (inv : Bool) (w : Word) :
    wordClass ((i, inv) :: w) =
      wordClass w * (if inv then (appendixBaseClasses i)⁻¹ else appendixBaseClasses i) := by
  simp [wordClass, BasedCoverSignedWords.eval, List.prod_append]

private theorem root_product : (List.ofFn (C₀).root).prod = 1 := by
  rw [(markedPrintedCover_marking printedCoverBase).1]
  exact printedMonodromy_nielsen.1

private theorem word_monodromy_cons (A : AppendixCells) (i : Fin 20) (inv : Bool) (w : Word) :
    let m := (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
    (m (wordClass ((i, inv) :: w))).unop =
      (if inv then ((C₀).root i)⁻¹ else (C₀).root i) * (m (wordClass w)).unop := by
  dsimp only
  rw [wordClass_cons, map_mul, MulOpposite.unop_mul]
  cases inv
  · simp only [Bool.false_eq_true, ↓reduceIte, A.monodromy, MulOpposite.unop_op]
  · simp only [↓reduceIte, map_inv, A.monodromy, MulOpposite.unop_inv, MulOpposite.unop_op]

private theorem letter_targets (i : Fin 20) (inv : Bool) (x : PrintedReflectionGroup) :
    hg2_tgt (C₀).root (regularEdge (if inv then finRotate 20 i else i) x) =
      hg2_tgt (C₀).root (regularEdge (if inv then i else finRotate 20 i) (nextSheet x (i, inv))) := by
  cases inv
  · exact ((hg2_loop_transport (C₀).root root_product i x (x * (C₀).root i)).2 rfl).symm
  · exact (hg2_loop_transport (C₀).root root_product i (x * ((C₀).root i)⁻¹) x).2
      (by simp only [mul_assoc, inv_mul_cancel, mul_one])

private theorem word_boundary (A : AppendixCells) (w : Word) (x : PrintedReflectionGroup) :
    let m := (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
    let V := fun y : PrintedReflectionGroup ↦
      (Finsupp.single (Sum.inl y) (1 : ℤ) : hg2_Vert (C₀).root →₀ ℤ)
    hg2_bd1 ℤ (C₀).root (edgeChain x w) = V (x * (m (wordClass w)).unop) - V x := by
  dsimp only
  induction w generalizing x with
  | nil =>
    simp only [edgeChain, map_zero, show wordClass [] = 1 from rfl, map_one,
      MulOpposite.unop_one, mul_one, sub_self]
  | cons letter w ih =>
    obtain ⟨i, inv⟩ := letter
    rw [edgeChain, map_add, ih, word_monodromy_cons, ← mul_assoc]
    rw [map_sub]
    have single_bd (j : Fin 20) (y : PrintedReflectionGroup) :
        hg2_bd1 ℤ (C₀).root (Finsupp.single (regularEdge j y) 1) =
          Finsupp.single (hg2_tgt (C₀).root (regularEdge j y)) 1 - Finsupp.single (Sum.inl y) 1 := by
      simp [hg2_bd1, regularEdge, hg2_src]
    rw [single_bd, single_bd, letter_targets]
    change _ = Finsupp.single (Sum.inl (nextSheet x (i, inv) *
      ((C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
        (wordClass w)).unop)) 1 - Finsupp.single (Sum.inl x) 1
    abel

set_option maxHeartbeats 400000 in
theorem appendix_closed_word_boundary_aux (A : AppendixCells) (w : Word)
    (hγ : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
      (wordClass w) = 1) :
    hg2_bd1 ℤ (C₀).root (edgeChain 1 w) = 0 := by
  rw [word_boundary, hγ, MulOpposite.unop_one, mul_one, sub_self]

private def sheetPoint (A : AppendixCells) (x : PrintedReflectionGroup) : (C₀).puncturedSurface :=
  x • (A.sheet : (C₀).puncturedSurface)

private theorem deck_edge (A : AppendixCells) (i : Fin 20) (x : PrintedReflectionGroup)
    (s : unitInterval) :
    x • A.cells.edge (regularEdge i 1) s = A.cells.edge (regularEdge i x) s := by
  have hε : hg2_actEdge x (regularEdge i 1) = regularEdge i x := by
    change regularEdge i (x * 1) = regularEdge i x
    rw [mul_one]
  have h := A.deck x (regularEdge i 1)
  rw [hε] at h
  exact congrArg (fun e : C(unitInterval, (C₀).C) ↦ e s) h

private theorem arc_member (A : AppendixCells) (i : Fin 20) (x : PrintedReflectionGroup)
    (s : unitInterval) : A.cells.edge (regularEdge i x) s ∈ (C₀).puncturedSurface := by
  obtain ⟨L, hL, _⟩ := appendix_cells_arc_lift_punctured A i
  have h : ((L s : (C₀).puncturedSurface) : (C₀).C) =
      A.cells.edge (regularEdge i 1) s := hL s
  rw [← deck_edge A i x s, ← h]
  exact (x • L s).2

private def arcEnd (A : AppendixCells) (i : Fin 20) (x : PrintedReflectionGroup) :
    (C₀).puncturedSurface := ⟨A.cells.edge (regularEdge i x) 1, arc_member A i x 1⟩

private def puncturedArc (A : AppendixCells) (i : Fin 20) (x : PrintedReflectionGroup) :
    Path (sheetPoint A x) (arcEnd A i x) :=
  ⟨⟨fun s ↦ ⟨A.cells.edge (regularEdge i x) s, arc_member A i x s⟩,
      (A.cells.edge (regularEdge i x)).continuous.subtype_mk _⟩,
    Subtype.ext (by
      change A.cells.edge (regularEdge i x) 0 = x • ((A.sheet : (C₀).puncturedSurface) : (C₀).C)
      rw [← deck_edge, (A.cells.ends (regularEdge i 1)).1]
      exact congrArg (fun p : (C₀).C ↦ x • p) A.starts),
    rfl⟩

private theorem puncturedArc_projects (A : AppendixCells) (i : Fin 20) (x : PrintedReflectionGroup)
    (s : unitInterval) :
    (C₀).puncturedMap (puncturedArc A i x s) = (A.base.arc i).toContinuousMap.toFun s := by
  obtain ⟨L, hL, hp⟩ := appendix_cells_arc_lift_punctured A i
  apply Subtype.ext
  change (C₀).map (A.cells.edge (regularEdge i x) s) = _
  have h : ((L s : (C₀).puncturedSurface) : (C₀).C) =
      A.cells.edge (regularEdge i 1) s := hL s
  rw [← deck_edge A i x s, (C₀).galois.1, ← h]
  exact congrArg Subtype.val (hp s)

private def outSlot (i : Fin 20) (inv : Bool) : Fin 20 := if inv then finRotate 20 i else i
private def backSlot (i : Fin 20) (inv : Bool) : Fin 20 := if inv then i else finRotate 20 i

private theorem arcEnd_eq (A : AppendixCells) (i : Fin 20) (inv : Bool) (x : PrintedReflectionGroup) :
    arcEnd A (backSlot i inv) (nextSheet x (i, inv)) = arcEnd A (outSlot i inv) x := by
  apply Subtype.ext
  change A.cells.edge _ 1 = A.cells.edge _ 1
  rw [(A.cells.ends _).2, (A.cells.ends _).2]
  exact congrArg A.cells.vert (letter_targets i inv x).symm

private def letterLift (A : AppendixCells) (i : Fin 20) (inv : Bool) (x : PrintedReflectionGroup) :
    Path (sheetPoint A x) (sheetPoint A (nextSheet x (i, inv))) :=
  (puncturedArc A (outSlot i inv) x).trans
    (((puncturedArc A (backSlot i inv) (nextSheet x (i, inv))).cast rfl
      (arcEnd_eq A i inv x).symm).symm)

private def letterPath (A : AppendixCells) (i : Fin 20) (inv : Bool) :
    Path appendixBasepoint appendixBasepoint :=
  (A.base.arc (outSlot i inv)).trans (A.base.arc (backSlot i inv)).symm

theorem appendix_retrace_projects_aux {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x y z : X} {a b : Y} (f : X → Y)
    (L : Path x y) (M : Path z y) (P Q : Path a b)
    (hL : ∀ s : unitInterval, f (L.toContinuousMap.toFun s) = P.toContinuousMap.toFun s)
    (hM : ∀ s : unitInterval, f (M.toContinuousMap.toFun s) = Q.toContinuousMap.toFun s)
    (s : unitInterval) :
    f ((L.trans M.symm).toContinuousMap.toFun s) = (P.trans Q.symm).toContinuousMap.toFun s := by
  change f ((L.trans M.symm) s) = (P.trans Q.symm) s
  simp only [Path.trans_apply, Path.symm_apply]
  split
  · exact hL _
  · exact hM _

theorem appendix_retrace_class_inv_aux {X : Type} [TopologicalSpace X] {a b : X}
    (p q : Path a b) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.trans p.symm)) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q.symm)))⁻¹ := by
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.trans p.symm)) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q.symm).symm)
  simp only [Path.trans_symm, Path.symm_symm]

private theorem letterLift_projects (A : AppendixCells) (i : Fin 20) (inv : Bool)
    (x : PrintedReflectionGroup) (s : unitInterval) :
    (C₀).puncturedMap (letterLift A i inv x s) = letterPath A i inv s := by
  let out := puncturedArc A (outSlot i inv) x
  let back := (puncturedArc A (backSlot i inv) (nextSheet x (i, inv))).cast rfl
    (arcEnd_eq A i inv x).symm
  exact appendix_retrace_projects_aux (C₀).puncturedMap out back
    (A.base.arc (outSlot i inv)) (A.base.arc (backSlot i inv))
    (puncturedArc_projects A (outSlot i inv) x)
    (puncturedArc_projects A (backSlot i inv) (nextSheet x (i, inv))) s

private theorem letterPath_class (A : AppendixCells) (i : Fin 20) (inv : Bool) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (letterPath A i inv)) =
      if inv then (appendixBaseClasses i)⁻¹ else appendixBaseClasses i := by
  cases inv
  · exact A.base.arc_class i
  · exact (appendix_retrace_class_inv_aux (A.base.arc i) (A.base.arc (finRotate 20 i))).trans
      (congrArg Inv.inv (A.base.arc_class i))

private theorem edge_generator_chain (A : AppendixCells) (ε : hg2_Edge PrintedReflectionGroup 20) :
    b6m_chainQuotientMap _ (hg5_chain1 A.cells.edge (Finsupp.single ε 1)) =
      b6m_pathChain (A.cells.edge ε) := by
  simp only [hg5_chain1, Finsupp.linearCombination_single]
  erw [one_smul]
  rfl

private theorem letterLift_chain (A : AppendixCells) (i : Fin 20) (inv : Bool)
    (x : PrintedReflectionGroup) :
    b6m_pathChain ((letterLift A i inv x).map
      (continuous_subtype_val : Continuous (fun p : (C₀).puncturedSurface ↦ (p : (C₀).C)))).toContinuousMap =
      b6m_chainQuotientMap _ (hg5_chain1 A.cells.edge
        (Finsupp.single (regularEdge (outSlot i inv) x) 1 -
          Finsupp.single (regularEdge (backSlot i inv) (nextSheet x (i, inv))) 1)) := by
  rw [map_sub, map_sub, edge_generator_chain, edge_generator_chain, letterLift, Path.map_trans,
    b6m_pathChain_trans, ← Path.map_symm, b6m_pathChain_symm, ← sub_eq_add_neg] <;> rfl

private theorem wordLift (A : AppendixCells) (w : Word) (x : PrintedReflectionGroup) :
    let m := (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
    ∃ (β : Path appendixBasepoint appendixBasepoint)
      (L : Path (sheetPoint A x) (sheetPoint A (x * (m (wordClass w)).unop))),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) = wordClass w ∧
      (∀ s, (C₀).puncturedMap (L s) = β s) ∧
      b6m_pathChain (L.map
          (continuous_subtype_val : Continuous (fun p : (C₀).puncturedSurface ↦ (p : (C₀).C)))).toContinuousMap =
        b6m_chainQuotientMap _ (hg5_chain1 A.cells.edge (edgeChain x w)) := by
  dsimp only
  induction w generalizing x with
  | nil =>
    have he : x * ((C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
        (wordClass [])).unop = x := by
      simp only [show wordClass [] = 1 from rfl, map_one, MulOpposite.unop_one, mul_one]
    refine ⟨Path.refl _, (Path.refl _).cast rfl (congrArg (sheetPoint A) he), rfl, ?_, ?_⟩
    · intro s
      apply Subtype.ext
      change (C₀).map (x • ((A.sheet : (C₀).puncturedSurface) : (C₀).C)) = (appendixBasepoint : OnePoint ℂ)
      rw [(C₀).galois.1]
      exact congrArg Subtype.val A.sheet.property
    · rw [edgeChain, map_zero, map_zero]
      exact b6m_pathChain_const _
  | cons letter w ih =>
    obtain ⟨i, inv⟩ := letter
    let y := nextSheet x (i, inv)
    obtain ⟨β, L, hβ, hL, hchain⟩ := ih y
    have he : x * ((C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
        (wordClass ((i, inv) :: w))).unop =
        y * ((C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
          (wordClass w)).unop := by
      rw [word_monodromy_cons, ← mul_assoc]
      rfl
    refine ⟨(letterPath A i inv).trans β,
      ((letterLift A i inv x).trans L).cast rfl (congrArg (sheetPoint A) he), ?_, ?_, ?_⟩
    · exact (peripheral_loop_prefix_product (letterPath A i inv) β).trans
        ((congrArg₂ (· * ·) hβ (letterPath_class A i inv)).trans (wordClass_cons i inv w).symm)
    · intro s
      simp only [Path.cast_coe, Path.trans_apply]
      split
      · exact letterLift_projects A i inv x _
      · exact hL _
    · have hcast :
          (((letterLift A i inv x).trans L).cast rfl (congrArg (sheetPoint A) he)).toContinuousMap
            = ((letterLift A i inv x).trans L).toContinuousMap := rfl
      change b6m_pathChain ((⟨Subtype.val, continuous_subtype_val⟩ : C((C₀).puncturedSurface, (C₀).C)).comp
        _) = _
      rw [hcast]
      change b6m_pathChain (((letterLift A i inv x).trans L).map
        (continuous_subtype_val : Continuous (fun p : (C₀).puncturedSurface ↦ (p : (C₀).C)))).toContinuousMap = _
      rw [Path.map_trans, b6m_pathChain_trans, letterLift_chain, hchain, edgeChain, map_add, map_add] <;> rfl

set_option maxHeartbeats 400000 in
theorem appendix_closed_word_path_chain_aux (A : AppendixCells) (w : Word)
    (hγ : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
      (wordClass w) = 1) :
    ∃ (β : Path appendixBasepoint appendixBasepoint)
      (lift : Path (A.sheet : (C₀).puncturedSurface) A.sheet) (loop : C(UnitAddCircle, (C₀).C)),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) = wordClass w ∧
      (∀ s, (C₀).puncturedMap (lift s) = β s) ∧
      (∀ s : unitInterval, loop ((s : ℝ) : UnitAddCircle) = ((lift s : (C₀).puncturedSurface) : (C₀).C)) ∧
      b6m_chainQuotientMap _ (hg5_chain1 A.cells.edge (edgeChain 1 w)) =
        b6m_chainQuotientMap _ (loopCycle ℤ loop).1 := by
  obtain ⟨β, L, hβ, hL, hchain⟩ := wordLift A w 1
  have hstart : (A.sheet : (C₀).puncturedSurface) = sheetPoint A 1 :=
    (one_smul PrintedReflectionGroup (A.sheet : (C₀).puncturedSurface)).symm
  have hend : (A.sheet : (C₀).puncturedSurface) = sheetPoint A
      (1 * ((C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
        A.sheet (wordClass w)).unop) := by
    rw [hγ, MulOpposite.unop_one, mul_one]
    exact hstart
  let lift := L.cast hstart hend
  let p := lift.map
    (continuous_subtype_val : Continuous (fun q : (C₀).puncturedSurface ↦ (q : (C₀).C)))
  obtain ⟨loop, hloop⟩ := RiemannRochTop_path_circle_factor p
  refine ⟨β, lift, loop, hβ, hL, hloop, ?_⟩
  have hp : p.toContinuousMap = simplexPath (loopSimplex loop) := by
    rw [spec_simplexPath_loopSimplex]
    ext s
    exact (hloop s).symm
  change b6m_pathChain p.toContinuousMap = _ at hchain
  rw [hp, b6m_pathChain, b3Rest2_pathSimplex_simplexPath] at hchain
  exact hchain.symm

private theorem covering_loop_homotopy {U X : Type} [TopologicalSpace U] [TopologicalSpace X]
    {f : U → X} (cov : IsCoveringMap f) {x : X} {u : U} {a b : Path x x}
    (L M : Path u u) (hL : ∀ s, f (L s) = a s) (hM : ∀ s, f (M s) = b s)
    (H : a.Homotopy b) :
    L.Homotopic M := by
  let Hmap : C(unitInterval × unitInterval, X) := ⟨H, H.continuous⟩
  have h₀ : ∀ s, Hmap (0, s) = f (L s) := fun s ↦ (H.apply_zero s).trans (hL s).symm
  let F := cov.liftHomotopy Hmap L.toContinuousMap h₀
  have hF (t s : unitInterval) : f (F (t, s)) = H (t, s) :=
    congrFun (cov.liftHomotopy_lifts Hmap L.toContinuousMap h₀) (t, s)
  have hF₀ (s : unitInterval) : F (0, s) = L s :=
    cov.liftHomotopy_zero Hmap L.toContinuousMap h₀ s
  have hu : f u = x := by
    have h := hL 0
    rwa [L.source, a.source] at h
  have hfixed (s : unitInterval) (hs : L s = u) (hHs : ∀ t, H (t, s) = x) :
      ∀ t, F (t, s) = u := by
    have heq := cov.eq_of_comp_eq
      (F.continuous.comp (continuous_id.prodMk continuous_const))
      (continuous_const (y := u))
      (funext fun t ↦ (hF t s).trans ((hHs t).trans hu.symm))
      0 ((hF₀ s).trans hs)
    exact congrFun heq
  have hsource : ∀ t, F (t, 0) = u := hfixed 0 L.source H.source
  have htarget : ∀ t, F (t, 1) = u := hfixed 1 L.target H.target
  have hF₁ : ∀ s, F (1, s) = M s := by
    have heq := cov.eq_of_comp_eq
      (F.continuous.comp (continuous_const.prodMk continuous_id)) M.continuous
      (funext fun s ↦ (hF 1 s).trans ((H.apply_one s).trans (hM s).symm))
      0 ((hsource 1).trans M.source.symm)
    exact congrFun heq
  refine ⟨{
    toFun := F
    continuous_toFun := F.continuous
    map_zero_left := hF₀
    map_one_left := hF₁
    prop' := ?_ }⟩
  intro t s hs
  rcases hs with h | h
  · subst s
    exact (hsource t).trans L.source.symm
  · rw [Set.mem_singleton_iff] at h
    subst s
    exact (htarget t).trans L.target.symm

private theorem circle_class_of_path_homotopy {T : Type} [TopologicalSpace T] {x : T}
    {L M : Path x x} (K : L.Homotopy M) (p q : C(UnitAddCircle, T))
    (hp : ∀ s : unitInterval, p ((s : ℝ) : UnitAddCircle) = L s)
    (hq : ∀ s : unitInterval, q ((s : ℝ) : UnitAddCircle) = M s) :
    ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass (loopCycle ℤ p) =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass (loopCycle ℤ q) := by
  let F : C(unitInterval, C(unitInterval, T)) :=
    ContinuousMap.curry ⟨fun t : unitInterval × unitInterval ↦ K (t.2, t.1),
      K.continuous.comp continuous_swap⟩
  let E : Path (ContinuousMap.const unitInterval x) (ContinuousMap.const unitInterval x) :=
    ⟨F, ContinuousMap.ext K.source, ContinuousMap.ext K.target⟩
  obtain ⟨G, hG⟩ := RiemannRochTop_path_circle_factor E
  have hG' (s t : unitInterval) : G ((s : ℝ) : UnitAddCircle) t = K (t, s) :=
    congrArg (fun g : C(unitInterval, T) ↦ g t) (hG s)
  apply b6m_integral_loopClass_homotopy
  refine
    { toFun := fun t ↦ G t.2 t.1
      continuous_toFun := (ContinuousMap.uncurry G).continuous.comp continuous_swap
      map_zero_left := ?_
      map_one_left := ?_ }
  · intro z
    let a := AddCircle.equivIco (1 : ℝ) 0 z
    have ha : a.1 ∈ Set.Ico (0 : ℝ) 1 := by simpa only [zero_add] using a.2
    let s : unitInterval := ⟨a.1, ⟨ha.1, ha.2.le⟩⟩
    have hs : ((s : ℝ) : UnitAddCircle) = z := AddCircle.coe_equivIco
    rw [← hs]
    exact (hG' s 0).trans ((K.apply_zero s).trans (hp s).symm)
  · intro z
    let a := AddCircle.equivIco (1 : ℝ) 0 z
    have ha : a.1 ∈ Set.Ico (0 : ℝ) 1 := by simpa only [zero_add] using a.2
    let s : unitInterval := ⟨a.1, ⟨ha.1, ha.2.le⟩⟩
    have hs : ((s : ℝ) : UnitAddCircle) = z := AddCircle.coe_equivIco
    rw [← hs]
    exact (hG' s 1).trans ((K.apply_one s).trans (hq s).symm)

set_option maxHeartbeats 400000 in
theorem appendix_closed_word_representative_aux (A : AppendixCells) (w : Word)
    (hγ : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
      (wordClass w) = 1)
    (β : Path appendixBasepoint appendixBasepoint)
    (hβ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) = wordClass w)
    (lift : Path (A.sheet : (C₀).puncturedSurface) A.sheet)
    (hlift : ∀ s, (C₀).puncturedMap (lift s) = β s)
    (loop : C(UnitAddCircle, (C₀).C))
    (hloop : ∀ s : unitInterval, loop ((s : ℝ) : UnitAddCircle) =
      ((lift s : (C₀).puncturedSurface) : (C₀).C))
    (z : LinearMap.ker (hg2_bd1 ℤ (C₀).root)) (hz : z.1 = edgeChain 1 w) :
    hg8_H1map A.cells (Submodule.Quotient.mk z) =
      ((SingularChainComplex ℤ (TopCat.of (C₀).C)).sc 1).moduleCatHomologyClass (loopCycle ℤ loop) := by
  obtain ⟨α, L, p, hα, hL, hp, hchain⟩ := appendix_closed_word_path_chain_aux A w hγ
  have hbase : Path.Homotopic.Quotient.mk α = Path.Homotopic.Quotient.mk β :=
    congrArg FundamentalGroup.toPath (hα.trans hβ.symm)
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.mp hbase
  have hKM := covering_loop_homotopy
    (C₀).puncturedMap_isQuotientCoveringMap.isCoveringMap L lift hL hlift H
  let inc : C((C₀).puncturedSurface, (C₀).C) := ⟨Subtype.val, continuous_subtype_val⟩
  have hK : (L.map inc.continuous).Homotopic (lift.map inc.continuous) :=
    hKM.map inc
  obtain ⟨K'⟩ := hK
  refine Eq.trans ?_ (circle_class_of_path_homotopy K' p loop hp hloop)
  obtain ⟨j, hj, hJ⟩ := b6m_homology_chain_embedding (C₀).C
  apply hj
  refine (hJ (hg8_cycle1 A.cells z)).trans (Eq.trans ?_ (hJ (loopCycle ℤ p)).symm)
  change b6m_chainQuotientMap _ (hg5_chain1 A.cells.edge z.1) = _
  rw [hz]
  exact hchain

end Proofs

end HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWord
