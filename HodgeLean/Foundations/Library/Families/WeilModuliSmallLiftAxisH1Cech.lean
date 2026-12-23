module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1Defs
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import Mathlib.Topology.Sheaves.LocallySurjective

/-! # The fixed-cover degree-one Čech comparison -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1.WeilModuliSmallLiftAxisH1Cech

open WeilModuliSmallLiftRosatiRigid

private theorem restrict_comp {X : Scheme.{u}} {T V W : X.Opens}
    (h : T ≤ V) (k : V ≤ W) (s : Γ(X, W)) :
    restrictSection h (restrictSection k s) = restrictSection (h.trans k) s := by
  change (X.presheaf.map (homOfLE h).op) ((X.presheaf.map (homOfLE k).op) s) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem restrict_refl {X : Scheme.{u}} {W : X.Opens} (s : Γ(X, W)) :
    restrictSection le_rfl s = s := by
  exact congrArg (fun f : Γ(X, W) ⟶ Γ(X, W) => f s) (X.presheaf.map_id (op W))

private theorem restrict_app {X Y : Scheme.{u}} (g : Y ⟶ X) {V W : X.Opens}
    (h : V ≤ W) (s : Γ(X, W)) :
    restrictSection ((Opens.map g.base).monotone h) ((g.app W).hom s) =
      (g.app V).hom (restrictSection h s) :=
  (congrArg (fun f : Γ(X, W) ⟶ Γ(Y, g ⁻¹ᵁ V) => f s) (g.naturality (homOfLE h).op)).symm

variable {X : Scheme.{u}} {I : Type u}

private abbrev localFamily (U : I → X.Opens) (W : X.Opens) : I → X.Opens :=
  fun a => W ⊓ U a

private theorem pair_le {U : I → X.Opens} {V W : X.Opens} (h : V ≤ W) (a b : I) :
    localFamily U V a ⊓ localFamily U V b ≤ localFamily U W a ⊓ localFamily U W b :=
  inf_le_inf (inf_le_inf_right _ h) (inf_le_inf_right _ h)

private def restrictCocycles (U : I → X.Opens) {V W : X.Opens} (h : V ≤ W) :
    structureCechCocycles (localFamily U W) →+
      structureCechCocycles (localFamily U V) where
  toFun z := ⟨fun a b => restrictSection (pair_le h a b) (z.1 a b), by
    intro a b c
    let h' : (localFamily U V a ⊓ localFamily U V b) ⊓ localFamily U V c ≤
        (localFamily U W a ⊓ localFamily U W b) ⊓ localFamily U W c :=
      inf_le_inf (pair_le h a b) (inf_le_inf_right _ h)
    have eq := congrArg (restrictSection h') (z.2 a b c)
    simp only [map_add, restrict_comp] at eq ⊢
    exact eq⟩
  map_zero' := Subtype.ext (funext fun a => funext fun b => map_zero _)
  map_add' z t := Subtype.ext (funext fun a => funext fun b => map_add _ _ _)

private def cochainPresheaf (U : I → X.Opens) : (X : TopCat).Presheaf AddCommGrpCat.{u} where
  obj W := AddCommGrpCat.of (∀ a, Γ(X, localFamily U W.unop a))
  map f := AddCommGrpCat.ofHom
    { toFun s := fun a => restrictSection (inf_le_inf_right _ (leOfHom f.unop)) (s a)
      map_zero' := funext fun _ => map_zero _
      map_add' _ _ := funext fun _ => map_add _ _ _ }
  map_id W := by
    ext s a
    exact restrict_refl (s a)
  map_comp f g := by
    ext s a
    exact (restrict_comp _ _ (s a)).symm

private def cocyclePresheaf (U : I → X.Opens) : (X : TopCat).Presheaf AddCommGrpCat.{u} where
  obj W := AddCommGrpCat.of (structureCechCocycles (localFamily U W.unop))
  map f := AddCommGrpCat.ofHom (restrictCocycles U (leOfHom f.unop))
  map_id W := by
    apply AddCommGrpCat.ext
    intro s
    exact Subtype.ext (funext fun a => funext fun b => restrict_refl (s.1 a b))
  map_comp f g := by
    apply AddCommGrpCat.ext
    intro s
    exact Subtype.ext (funext fun a => funext fun b => (restrict_comp _ _ (s.1 a b)).symm)

private theorem inf_cover {J : Type u} (V : J → X.Opens) (W : X.Opens) :
    (⨆ j, V j ⊓ W) = iSup V ⊓ W := by
  simp only [inf_comm _ W, inf_iSup_eq]

private theorem glue_sections {J : Type u} (V : J → X.Opens) (W : X.Opens)
    (s : ∀ j, Γ(X, V j ⊓ W))
    (hs : ∀ i j, restrictSection (V := (V i ⊓ V j) ⊓ W)
        (inf_le_inf_right W inf_le_left) (s i) =
      restrictSection (inf_le_inf_right W inf_le_right) (s j)) :
    ∃! t : Γ(X, iSup V ⊓ W),
      ∀ j, restrictSection (inf_le_inf_right W (le_iSup V j)) t = s j := by
  apply X.sheaf.existsUnique_gluing' (fun j => V j ⊓ W) _
    (fun j => homOfLE (inf_le_inf_right W (le_iSup V j))) (inf_cover V W).ge s
  intro i j
  have h : (V i ⊓ W) ⊓ (V j ⊓ W) ≤ (V i ⊓ V j) ⊓ W := by
    exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)
  exact (restrict_comp h _ (s i)).symm.trans
    ((congrArg (restrictSection h) (hs i j)).trans (restrict_comp h _ (s j)))

private def cochainSheaf (U : I → X.Opens) :
    TopCat.Sheaf AddCommGrpCat.{u} (X : TopCat) := by
  refine ⟨cochainPresheaf U, (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 ?_⟩
  intro J V s hs
  have h (a : I) := glue_sections V (U a) (fun j => s j a)
    (fun i j => congrFun (hs i j) a)
  choose t ht huniq using h
  exact ⟨t, fun j => funext fun a => ht a j,
    fun s' hs' => funext fun a => huniq a (s' a) (fun j => congrFun (hs' j) a)⟩

private theorem overlap_le {V W : X.Opens} (h : V ≤ W) (A B : X.Opens) :
    V ⊓ (A ⊓ B) ≤ (W ⊓ A) ⊓ (W ⊓ B) :=
  le_inf (inf_le_inf h inf_le_left) (inf_le_inf h inf_le_right)

private theorem overlap_ge (V A B : X.Opens) :
    (V ⊓ A) ⊓ (V ⊓ B) ≤ V ⊓ (A ⊓ B) :=
  le_inf (inf_le_left.trans inf_le_left)
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))

private def cocycleSheaf (U : I → X.Opens) :
    TopCat.Sheaf AddCommGrpCat.{u} (X : TopCat) := by
  refine ⟨cocyclePresheaf U, (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 ?_⟩
  intro J V s hs
  have h (a b : I) := glue_sections V (U a ⊓ U b)
    (fun j => restrictSection (overlap_le le_rfl _ _) ((s j).1 a b)) (by
      intro i j
      have eq := congrArg (fun z : structureCechCocycles (localFamily U (V i ⊓ V j)) =>
        restrictSection (overlap_le le_rfl _ _) (z.1 a b)) (hs i j)
      change restrictSection _ (restrictSection _ ((s i).1 a b)) =
        restrictSection _ (restrictSection _ ((s j).1 a b)) at eq
      simpa only [restrict_comp] using eq)
  choose t ht huniq using h
  let z : OneCochain (localFamily U (iSup V)) :=
    fun a b => restrictSection (overlap_ge _ _ _) (t a b)
  have hz (j : J) (a b : I) : restrictSection (pair_le (le_iSup V j) a b) (z a b) =
      (s j).1 a b := by
    have eq := congrArg (restrictSection (overlap_ge (V j) (U a) (U b))) (ht a b j)
    simpa only [z, restrict_comp, restrict_refl] using eq
  have hcz : IsStructureCechCocycle (localFamily U (iSup V)) z := by
    intro a b c
    let T := U a ⊓ U b ⊓ U c
    let D := (localFamily U (iSup V) a ⊓ localFamily U (iSup V) b) ⊓ localFamily U (iSup V) c
    let L := fun j => (V j ⊓ T : X.Opens)
    have inc (j : J) :
        L j ≤ (localFamily U (V j) a ⊓ localFamily U (V j) b) ⊓ localFamily U (V j) c :=
      le_inf ((inf_le_inf_left _ inf_le_left).trans (overlap_le le_rfl _ _))
        (inf_le_inf_left _ inf_le_right)
    have hD : D ≤ iSup L := by
      rw [inf_cover V T]
      exact le_inf (inf_le_right.trans inf_le_left)
        (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
          (inf_le_left.trans (inf_le_right.trans inf_le_right))) (inf_le_right.trans inf_le_right))
    let incD (j : J) : L j ≤ D :=
      (inc j).trans (inf_le_inf (pair_le (le_iSup V j) a b) (inf_le_inf_right _ (le_iSup V j)))
    apply X.sheaf.eq_of_locally_eq' L D (fun j => homOfLE (incD j)) hD
    intro j
    change restrictSection (incD j) (_ + _) = restrictSection (incD j) _
    have eq := congrArg (restrictSection (inc j)) ((s j).2 a b c)
    rw [map_add] at eq ⊢
    rw [← hz j a b, ← hz j b c, ← hz j a c] at eq
    simpa only [restrict_comp] using eq
  refine ⟨⟨z, hcz⟩, fun j => Subtype.ext (funext fun a => funext fun b => hz j a b), ?_⟩
  intro z' hz'
  apply Subtype.ext
  funext a b
  have eq : restrictSection (overlap_le le_rfl _ _) (z'.1 a b) = t a b :=
    huniq a b _ (by
      intro j
      have e := congrArg (fun w : structureCechCocycles (localFamily U (V j)) =>
        restrictSection (overlap_le le_rfl _ _) (w.1 a b)) (hz' j)
      change restrictSection _ (restrictSection _ (z'.1 a b)) = _ at e
      simpa only [restrict_comp] using e)
  have e := congrArg (restrictSection (overlap_ge (iSup V) (U a) (U b))) eq
  simpa only [z, restrict_comp, restrict_refl] using e

private def augmentation (U : I → X.Opens) : structureAdditiveSheaf X ⟶ cochainSheaf U :=
  ⟨{ app := fun W => AddCommGrpCat.ofHom
        { toFun := fun s a => restrictSection inf_le_left s
          map_zero' := funext fun _ => map_zero _
          map_add' _ _ := funext fun _ => map_add _ _ _ }
     naturality := by
       intro V W f
       apply AddCommGrpCat.ext
       intro s
       funext a
       exact (restrict_comp _ _ s).trans (restrict_comp _ _ s).symm }⟩

private def boundary (U : I → X.Opens) : cochainSheaf U ⟶ cocycleSheaf U :=
  ⟨{ app := fun W => AddCommGrpCat.ofHom
        { toFun := fun s => ⟨fun a b =>
            restrictSection inf_le_right (s b) - restrictSection inf_le_left (s a), by
              intro a b c
              simp only [map_sub, restrict_comp]
              abel⟩
          map_zero' := Subtype.ext (funext fun a => funext fun b => by
            change restrictSection (U := localFamily U W.unop b) inf_le_right 0 -
              restrictSection (U := localFamily U W.unop a) inf_le_left 0 = (0 :
                Γ(X, localFamily U W.unop a ⊓ localFamily U W.unop b))
            simp only [map_zero, sub_zero])
          map_add' := fun s t => Subtype.ext (funext fun a => funext fun b => by
            let rB := restrictSection (V := localFamily U W.unop a ⊓ localFamily U W.unop b)
              inf_le_right
            let rA := restrictSection (V := localFamily U W.unop a ⊓ localFamily U W.unop b)
              inf_le_left
            change rB (s b + t b) - rA (s a + t a) =
              (rB (s b) - rA (s a)) + (rB (t b) - rA (t a))
            rw [map_add, map_add]
            abel) }
     naturality := by
       intro V W f
       apply AddCommGrpCat.ext
       intro s
       apply Subtype.ext
       funext a b
       change restrictSection _ (restrictSection _ (s b)) -
         restrictSection _ (restrictSection _ (s a)) =
         restrictSection _ (restrictSection _ (s b) - restrictSection _ (s a))
       simp only [map_sub, restrict_comp] }⟩

private theorem augmentation_boundary (U : I → X.Opens) :
    augmentation U ≫ boundary U = 0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  apply AddCommGrpCat.ext
  intro s
  apply Subtype.ext
  funext a b
  change restrictSection _ (restrictSection _ s) -
    restrictSection _ (restrictSection _ s) = 0
  simp only [restrict_comp, sub_self]

private def cechSequence (U : I → X.Opens) :=
  ShortComplex.mk (augmentation U) (boundary U) (augmentation_boundary U)

private theorem localFamily_cover (U : I → X.Opens) (hU : iSup U = ⊤) (W : X.Opens) :
    iSup (localFamily U W) = W := by
  rw [show iSup (localFamily U W) = W ⊓ iSup U from (inf_iSup_eq W U).symm, hU, inf_top_eq]

private theorem shortExact_cechSequence (U : I → X.Opens) (hU : iSup U = ⊤) :
    (cechSequence U).ShortExact := by
  have epi_of_local (A B : TopCat.Sheaf AddCommGrpCat.{u} (X : TopCat)) (f : A ⟶ B)
      (h : TopCat.Presheaf.IsLocallySurjective f.hom) : Epi f :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi f).1 h
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · change (ShortComplex.mk (augmentation U) (boundary U) (augmentation_boundary U)).Exact
    rw [ShortComplex.exact_iff_epi_kernel_lift]
    apply epi_of_local
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro W t x hx
    let s := (kernel.ι (boundary U)).hom.app (op W) t
    have hs : (boundary U).hom.app (op W) s = 0 :=
      congrArg (fun f => f.hom.app (op W) t) (kernel.condition (boundary U))
    have hc : TopCat.Presheaf.IsCompatible X.presheaf (localFamily U W) s := by
      intro a b
      have eq := congrArg (fun z : structureCechCocycles (localFamily U W) => z.1 a b) hs
      exact (sub_eq_zero.mp eq).symm
    obtain ⟨r, hr, _⟩ := X.sheaf.existsUnique_gluing' (localFamily U W) W
      (fun _ => homOfLE inf_le_left) (localFamily_cover U hU W).ge s hc
    refine ⟨W, le_rfl, ⟨r, ?_⟩, hx⟩
    let evaluationAtW : TopCat.Sheaf AddCommGrpCat.{u} (X : TopCat) ⥤ AddCommGrpCat.{u} :=
      sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op W)
    apply (AddCommGrpCat.mono_iff_injective _).mp (evaluationAtW.map_mono (kernel.ι (boundary U)))
    change (kernel.lift (boundary U) (augmentation U) (augmentation_boundary U) ≫
      kernel.ι (boundary U)).hom.app (op W) r =
      (kernel.ι (boundary U)).hom.app (op W)
        ((kernel (boundary U)).obj.map (𝟙 (op W)) t)
    rw [kernel.lift_ι]
    have ht := congrArg (fun f : (kernel (boundary U)).obj.obj (op W) ⟶
      (kernel (boundary U)).obj.obj (op W) => f t)
      ((kernel (boundary U)).obj.map_id (op W))
    exact (funext hr).trans (congrArg ((kernel.ι (boundary U)).hom.app (op W)) ht.symm)
  · change Mono (augmentation U)
    constructor
    intro Z f g e
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply AddCommGrpCat.ext
    intro s
    apply X.sheaf.eq_of_locally_eq' (localFamily U W.unop) W.unop
      (fun _ => homOfLE inf_le_left) (localFamily_cover U hU W.unop).ge
    intro a
    exact congrArg (fun k : Z ⟶ cochainSheaf U => (k.hom.app W s) a) e
  · change Epi (boundary U)
    apply epi_of_local
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro W z x hx
    have hx' : x ∈ iSup U := by rw [hU]; trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx'
    let V := W ⊓ U a
    let s (b : I) : Γ(X, localFamily U V b) :=
      restrictSection (le_inf inf_le_left (inf_le_inf inf_le_left le_rfl)) (z.1 a b)
    refine ⟨V, inf_le_left, ⟨s, ?_⟩, ⟨hx, ha⟩⟩
    apply Subtype.ext
    funext b c
    change restrictSection _ (s c) - restrictSection _ (s b) = restrictSection _ (z.1 b c)
    have inc : localFamily U V b ⊓ localFamily U V c ≤
        (localFamily U W a ⊓ localFamily U W b) ⊓ localFamily U W c :=
      le_inf (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_left.trans (inf_le_inf_right _ inf_le_left)))
        (inf_le_right.trans (inf_le_inf_right _ inf_le_left))
    have eq := congrArg (restrictSection inc) (z.2 a b c)
    simp only [map_add, restrict_comp] at eq
    simp only [s, restrict_comp]
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans eq)).symm

private def globalCocycle (U : I → X.Opens) :
    structureCechCocycles U →+ (cocycleSheaf U).obj.obj (op ⊤) where
  toFun z := ⟨fun a b => restrictSection (inf_le_inf inf_le_right inf_le_right) (z.1 a b), by
    intro a b c
    let h : localFamily U ⊤ a ⊓ localFamily U ⊤ b ⊓ localFamily U ⊤ c ≤
        U a ⊓ U b ⊓ U c := inf_le_inf (inf_le_inf inf_le_right inf_le_right) inf_le_right
    have eq := congrArg (restrictSection h) (z.2 a b c)
    simpa only [map_add, restrict_comp] using eq⟩
  map_zero' := Subtype.ext (funext fun a => funext fun b => map_zero _)
  map_add' s t := Subtype.ext (funext fun a => funext fun b => map_add _ _ _)

private def compare (U : I → X.Opens) (hU : iSup U = ⊤) :
    structureCechCocycles U →+ StructureH1 X :=
  (Sheaf.H.δ (shortExact_cechSequence U hU) 0 1 rfl).comp
    ((Sheaf.H.equiv₀ (cocycleSheaf U) isTerminalTop).symm.toAddMonoidHom.comp (globalCocycle U))

private theorem compare_eq_zero (U : I → X.Opens) (hU : iSup U = ⊤)
    (z : structureCechCocycles U) :
    compare U hU z = 0 ↔ IsStructureCechCoboundary U z.1 := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Sheaf.H.longSequence_equiv₀_exact₃ (shortExact_cechSequence U hU)
      isTerminalTop (globalCocycle U z) h
    refine ⟨fun a => restrictSection (le_inf le_top le_rfl) (s a), fun a b => ?_⟩
    have eq := congrArg (fun c : structureCechCocycles (localFamily U ⊤) =>
      restrictSection (V := U a ⊓ U b)
        (inf_le_inf (le_inf le_top le_rfl) (le_inf le_top le_rfl)) (c.1 a b)) hs
    change restrictSection _ (restrictSection _ (s b) - restrictSection _ (s a)) =
      restrictSection _ (restrictSection _ (z.1 a b)) at eq
    simpa only [map_sub, restrict_comp, restrict_refl] using eq.symm
  · rintro ⟨s, hs⟩
    let t : (cochainSheaf U).obj.obj (op ⊤) := fun a => restrictSection inf_le_right (s a)
    have e : (boundary U).hom.app (op ⊤) t = globalCocycle U z := by
      apply Subtype.ext
      funext a b
      change restrictSection _ (t b) - restrictSection _ (t a) = restrictSection _ (z.1 a b)
      rw [hs a b, map_sub]
      simp only [t, restrict_comp]
    show (Sheaf.H.δ (shortExact_cechSequence U hU) 0 1 rfl)
      ((Sheaf.H.equiv₀ (cocycleSheaf U) isTerminalTop).symm (globalCocycle U z)) = 0
    rw [← e, ← Sheaf.H.equiv₀_symm_naturality isTerminalTop (boundary U)]
    let S := ShortComplex.mk (AddCommGrpCat.ofHom (Sheaf.H.map (boundary U) 0))
      (AddCommGrpCat.ofHom (Sheaf.H.δ (shortExact_cechSequence U hU) 0 1 rfl))
      ((Sheaf.H.longSequence_exact (shortExact_cechSequence U hU) 0 1 rfl).zero 1)
    exact congrArg (fun f => f ((Sheaf.H.equiv₀ (cochainSheaf U) isTerminalTop).symm t)) S.zero

open TopCat.SheafCohomology
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open CategoryTheory.Abelian

variable {Y : Scheme.{u}}

private abbrev inverseFamily (g : Y ⟶ X) (U : I → X.Opens) : I → Y.Opens :=
  fun a => g ⁻¹ᵁ U a

private def structurePush (g : Y ⟶ X) :
    structureAdditiveSheaf X ⟶ (sheafPushforward g.base).obj (structureAdditiveSheaf Y) :=
  ⟨Functor.whiskerRight g.c (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)⟩

private def cochainPush (g : Y ⟶ X) (U : I → X.Opens) :
    cochainSheaf U ⟶ (sheafPushforward g.base).obj (cochainSheaf (inverseFamily g U)) :=
  ⟨{ app := fun W => AddCommGrpCat.ofHom
        { toFun := fun s a => (g.app (localFamily U W.unop a)).hom (s a)
          map_zero' := funext fun _ => map_zero _
          map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
     naturality := by
       intro V W f
       apply AddCommGrpCat.ext
       intro s
       funext a
       exact (restrict_app g _ (s a)).symm }⟩

private def cocyclePush (g : Y ⟶ X) (U : I → X.Opens) :
    cocycleSheaf U ⟶ (sheafPushforward g.base).obj (cocycleSheaf (inverseFamily g U)) :=
  ⟨{ app := fun W => AddCommGrpCat.ofHom
        { toFun := fun z => ⟨pullbackOneCochain g z.1, by
            intro a b c
            let V := localFamily U W.unop
            let T := V a ⊓ V b ⊓ V c
            have hab := restrict_app g (V := T) inf_le_left (z.1 a b)
            have hbc := restrict_app g (V := T)
              (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (z.1 b c)
            have hac := restrict_app g (V := T)
              (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (z.1 a c)
            exact (congrArg₂ (· + ·) hab hbc).trans
              (((map_add (g.app T).hom _ _).symm.trans (congrArg (g.app T).hom (z.2 a b c))).trans hac.symm)⟩
          map_zero' := Subtype.ext (funext fun _ => funext fun _ => map_zero _)
          map_add' := fun _ _ => Subtype.ext (funext fun _ => funext fun _ => map_add _ _ _) }
     naturality := by
       intro V W f
       apply AddCommGrpCat.ext
       intro z
       apply Subtype.ext
       funext a b
       exact (restrict_app g _ (z.1 a b)).symm }⟩

private def pullbackSequence (g : Y ⟶ X) (U : I → X.Opens)
    [(sheafPullback g.base).PreservesZeroMorphisms] :
    (cechSequence U).map (sheafPullback g.base) ⟶ cechSequence (inverseFamily g U) where
  τ₁ := ((pullbackAdjunction g.base).homEquiv _ _).symm (structurePush g)
  τ₂ := ((pullbackAdjunction g.base).homEquiv _ _).symm (cochainPush g U)
  τ₃ := ((pullbackAdjunction g.base).homEquiv _ _).symm (cocyclePush g U)
  comm₁₂ := by
    symm
    change (sheafPullback g.base).map (augmentation U) ≫
      ((pullbackAdjunction g.base).homEquiv (cochainSheaf U)
        (cochainSheaf (inverseFamily g U))).symm (cochainPush g U) =
      ((pullbackAdjunction g.base).homEquiv (structureAdditiveSheaf X)
        (structureAdditiveSheaf Y)).symm (structurePush g) ≫ augmentation (inverseFamily g U)
    rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
    congr 1
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply AddCommGrpCat.ext
    intro s
    funext a
    exact (restrict_app g _ s).symm
  comm₂₃ := by
    symm
    change (sheafPullback g.base).map (boundary U) ≫
      ((pullbackAdjunction g.base).homEquiv (cocycleSheaf U)
        (cocycleSheaf (inverseFamily g U))).symm (cocyclePush g U) =
      ((pullbackAdjunction g.base).homEquiv (cochainSheaf U)
        (cochainSheaf (inverseFamily g U))).symm (cochainPush g U) ≫ boundary (inverseFamily g U)
    rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
    congr 1
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply AddCommGrpCat.ext
    intro s
    apply Subtype.ext
    funext a b
    change (g.app (localFamily U W.unop a ⊓ localFamily U W.unop b)).hom
      (restrictSection inf_le_right (s b) - restrictSection inf_le_left (s a)) = _
    exact (map_sub _ _ _).trans
      (congrArg₂ (· - ·) (restrict_app g inf_le_right (s b)).symm
        (restrict_app g inf_le_left (s a)).symm)

private def sectionEquiv {T : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} T) :
    (((constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat).obj
        (AddCommGrpCat.of (ULift ℤ))) ⟶ F) ≃+ F.obj.obj (op ⊤) :=
  ((constantSheafAdjunction T).homAddEquiv _ F).trans (AddCommGrpCat.uliftZMultiplesAddEquiv _)

private theorem pullbackSection {T T' : TopCat.{u}} (f : T' ⟶ T)
    {F : TopCat.Sheaf AddCommGrpCat.{u} T} {G : TopCat.Sheaf AddCommGrpCat.{u} T'}
    (k : F ⟶ (sheafPushforward f).obj G) (s : F.obj.obj (op ⊤)) :
    (constantSheafIsoPullback f).hom.app (AddCommGrpCat.of (ULift ℤ)) ≫
      (sheafPullback f).map ((sectionEquiv F).symm s) ≫ ((pullbackAdjunction f).homEquiv _ _).symm k =
        (sectionEquiv G).symm (k.hom.app (op ⊤) s) := by
  let m := (sectionEquiv F).symm s
  rw [← Adjunction.homEquiv_naturality_left_symm]
  have e : (constantSheafAdjunction T').homEquiv _ _
      ((constantSheafIsoPullback f).hom.app (AddCommGrpCat.of (ULift ℤ)) ≫
        ((pullbackAdjunction f).homEquiv _ _).symm (m ≫ k)) =
      (constantSheafAdjunction T).homEquiv _ _ (m ≫ k) := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
      ← Category.assoc, constantSheafIsoPullback_unit]
    conv_rhs => rw [← ((pullbackAdjunction f).homEquiv _ _).apply_symm_apply (m ≫ k),
      Adjunction.homEquiv_unit, Functor.map_comp]
    exact Category.assoc _ _ _
  change _ ≫ ((pullbackAdjunction f).homEquiv _ _).symm (m ≫ k) = _
  apply (sectionEquiv G).injective
  refine Eq.trans ?_ ((sectionEquiv G).apply_symm_apply _).symm
  refine (congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv (G.obj.obj (op ⊤))) e).trans ?_
  rw [Adjunction.homEquiv_naturality_right]
  exact congrArg (k.hom.app (op ⊤)) ((sectionEquiv F).apply_symm_apply s)

private theorem compare_apply (U : I → X.Opens) (hU : iSup U = ⊤)
    (z : structureCechCocycles U) :
    compare U hU z =
      (Ext.mk₀ ((sectionEquiv (cocycleSheaf U)).symm (globalCocycle U z))).comp
        (shortExact_cechSequence U hU).extClass (zero_add 1) := rfl

private theorem compare_pullback (g : Y ⟶ X) (U : I → X.Opens) (hU : iSup U = ⊤)
    (hV : iSup (inverseFamily g U) = ⊤) (z : structureCechCocycles U)
    (hz : IsStructureCechCocycle (inverseFamily g U) (pullbackOneCochain g z.1)) :
    compare (inverseFamily g U) hV ⟨pullbackOneCochain g z.1, hz⟩ =
      structureH1Pullback g (compare U hU z) := by
  letI : (sheafPullback.{u} g.base).PreservesZeroMorphisms :=
    Stacks.Cohomology.AbelianColimit.sheafPullback_preservesZeroMorphisms _
  letI : PreservesFiniteLimits (sheafPullback.{u} g.base) :=
    Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteLimits _
  letI : PreservesFiniteColimits (sheafPullback.{u} g.base) :=
    Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteColimits _
  letI : @Functor.Additive
      (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) _ _ _ _ (sheafPullback.{u} g.base) :=
    Stacks.Cohomology.AbelianColimit.sheafPullback_additive
      (X := (Y : TopCat.{u})) (Y := (X : TopCat.{u})) g.base
  have hnat := ((shortExact_cechSequence U hU).map_of_exact (sheafPullback.{u} g.base)).extClass_naturality
    (shortExact_cechSequence (inverseFamily g U) hV) (pullbackSequence g U)
  let m := (sectionEquiv (cocycleSheaf U)).symm (globalCocycle U z)
  have hsec : (cocyclePush g U).hom.app (op ⊤) (globalCocycle U z) =
      globalCocycle (inverseFamily g U) ⟨pullbackOneCochain g z.1, hz⟩ := by
    apply Subtype.ext
    funext a b
    exact (restrict_app g _ (z.1 a b)).symm
  have hsection := pullbackSection g.base (cocyclePush g U) (globalCocycle U z)
  rw [hsec] at hsection
  let e := (constantSheafIsoPullback g.base).hom.app (AddCommGrpCat.of (ULift.{u} ℤ))
  let F := sheafPullback.{u} g.base
  let hS := shortExact_cechSequence U hU
  have hcomp : ((Ext.mk₀ m).comp hS.extClass (zero_add 1)).mapExactFunctor F =
      (Ext.mk₀ (F.map m)).comp (hS.map_of_exact F).extClass (zero_add 1) :=
    (Ext.mapExactFunctor_comp F (Ext.mk₀ m) hS.extClass (zero_add 1)).trans
      (congrArg₂ (fun a b => a.comp b (zero_add 1)) (Ext.mapExactFunctor_mk₀ F m)
        (Ext.mapExactFunctor_extClass F hS))
  rw [compare_apply, compare_apply]
  change _ = ((Ext.mk₀ e).comp
    (((Ext.mk₀ m).comp hS.extClass (zero_add 1)).mapExactFunctor F) (zero_add 1)).comp
      (Ext.mk₀ (pullbackSequence g U).τ₁) (add_zero 1)
  rw [hcomp]
  let mappedClass := (hS.map_of_exact F).extClass
  let coefficientMap := Ext.mk₀ (pullbackSequence g U).τ₁
  let mappedSection := Ext.mk₀ (e ≫ F.map m)
  let targetClass := (shortExact_cechSequence (inverseFamily g U) hV).extClass
  refine Eq.trans ?_ (congrArg (fun α => α.comp coefficientMap (add_zero 1))
    (Ext.mk₀_comp_mk₀_assoc e (F.map m) mappedClass)).symm
  refine Eq.trans ?_ (Ext.comp_assoc_of_third_deg_zero
    mappedSection mappedClass coefficientMap (zero_add 1)).symm
  refine Eq.trans ?_ (congrArg (fun α => mappedSection.comp α (zero_add 1)) hnat).symm
  refine Eq.trans ?_ (Ext.mk₀_comp_mk₀_assoc
    (e ≫ F.map m) (pullbackSequence g U).τ₃ targetClass).symm
  exact congrArg (fun f => (Ext.mk₀ f).comp targetClass (zero_add 1))
    ((Category.assoc (f := e) (g := F.map m) (h := (pullbackSequence g U).τ₃)).trans hsection).symm

/-- The connecting map for the sheaf sequence of a fixed cover gives the Čech comparison.
Source: Stacks Project (2026), Lemmas 20.11.2–3 (Tags 01EQ, 0B8R). -/
theorem comparison : StructureCechH1Comparison.{u} := by
  refine ⟨fun X I U hU => compare U hU, fun X I U hU => compare_eq_zero U hU, ?_⟩
  intro X Y g I U hU hV z hz
  exact compare_pullback g U hU hV z hz

#print axioms comparison

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1.WeilModuliSmallLiftAxisH1Cech
