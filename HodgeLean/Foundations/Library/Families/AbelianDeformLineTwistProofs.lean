module

public import HodgeLean.Foundations.Library.Families.AbelianDeformLineTwistDefs
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Proof of the line-obstruction comparison for a twist of a marked lift.

Each chart map of a lift cover identifies the sections over a lifted intersection with the
sections of a fixed chart lift. Steps: (1) the ideal Čech complexes of the two lifts are
identified through the chart of the first index; (2) the logarithmic derivatives of the line
cocycle along the derivation cycle form a two-cycle; (3) the two line defects differ by that
cycle up to a boundary. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.CategoryTheory.CechComplex (inter)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformLineTwist

open AbelianDeformGluing (LiftAtlas MarkedSmoothLift derivationCech)
open AbelianDeformLine (LiftedTransitions idealCech)

universe u v

section Transport

open Opposite
open scoped TensorProduct
open Stacks.CategoryTheory.CechComplex (interπ interMap inter_eq_iInf)
open Scheme.Modules.GlueOfCocycle (rO)
open AbelianDeformLine (idealPresheaf idealSections)

local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
  {A : LiftAtlas π f K}

private theorem iso_hom_injective {P Q : CommRingCat.{u}} (i : P ≅ Q) :
    Function.Injective i.hom.hom := by
  intro x y h
  have h' := congrArg i.inv.hom h
  change (i.hom ≫ i.inv).hom x = (i.hom ≫ i.inv).hom y at h'
  rwa [i.hom_inv_id] at h'

private theorem rO_self {Y : Scheme.{u}} {U : Y.Opens} (h : U ≤ U) (x : Γ(Y, U)) :
    rO h x = x := by
  change (Y.presheaf.map (𝟙 (op U))).hom x = x
  rw [Y.presheaf.map_id]
  rfl

private theorem appLE_congr_hom {Y Z : Scheme.{u}} {a b : Y ⟶ Z} (hab : a = b)
    {U : Z.Opens} {V : Y.Opens} (ha : V ≤ a ⁻¹ᵁ U) :
    a.appLE U V ha = b.appLE U V (hab ▸ ha) := by
  subst hab
  rfl

private theorem isIso_appLE_of_eq {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
    {U : Z.Opens} {V : Y.Opens} (hU : U ≤ j.opensRange) (hV : V = j ⁻¹ᵁ U)
    (e : V ≤ j ⁻¹ᵁ U) : IsIso (j.appLE U V e) := by
  subst hV
  rw [Scheme.Hom.appLE_eq_app]
  exact Scheme.Hom.isIso_app j U hU

private theorem isIso_sections {L : MarkedSmoothLift f π} (B : LiftCover A L) {n : ℕ}
    (s : Fin n → K.ι) (a : Fin n) : IsIso (B.sections s a) := by
  have := B.openChart (s a)
  refine isIso_appLE_of_eq (B.chart (s a)) ?_ (B.inter_preimage s a) _
  rw [B.range_eq (s a)]
  exact leOfHom (interπ B.U s a)

/-- The chart map of the index `a` identifies the sections over a lifted intersection. -/
private noncomputable def sectionsIso {L : MarkedSmoothLift f π} (B : LiftCover A L) {n : ℕ}
    (s : Fin n → K.ι) (a : Fin n) :
    Γ(L.Y, inter B.U s) ≅ A.ring (s a) (leOfHom (interπ K.U s a)) :=
  haveI := isIso_sections B s a
  asIso (B.sections s a)

private theorem sections_injective {L : MarkedSmoothLift f π} (B : LiftCover A L) {n : ℕ}
    (s : Fin n → K.ι) (a : Fin n) : Function.Injective (B.sections s a).hom :=
  iso_hom_injective (sectionsIso B s a)

private theorem preimage_inter {L : MarkedSmoothLift f π} (B : LiftCover A L) {n : ℕ}
    (s : Fin n → K.ι) : L.reduction ⁻¹ᵁ inter B.U s = inter K.U s := by
  apply le_antisymm
  · rw [inter_eq_iInf K.U s]
    refine le_iInf fun a => ?_
    rw [← B.preimage (s a)]
    exact fun _ hx => leOfHom (interπ B.U s a) hx
  · intro x hx
    change L.reduction.base x ∈ inter B.U s
    rw [inter_eq_iInf] at hx ⊢
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter] at hx ⊢
    intro a
    have hxa := hx a
    rw [SetLike.mem_coe, ← B.preimage (s a)] at hxa
    exact hxa

private theorem appLE_comp_appLE_apply {Y Z T : Scheme.{u}} (a : Y ⟶ Z) (b : Z ⟶ T)
    (U : T.Opens) (V : Z.Opens) (W : Y.Opens) (e₁ : V ≤ b ⁻¹ᵁ U) (e₂ : W ≤ a ⁻¹ᵁ V)
    (x : Γ(T, U)) :
    (a.appLE V W e₂).hom ((b.appLE U V e₁).hom x) =
      ((a ≫ b).appLE U W
        (e₂.trans ((TopologicalSpace.Opens.map a.base).map (homOfLE e₁)).le)).hom x :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE a b U V W e₁ e₂) x

private theorem restrictFunctorΓ_ι_appLE_apply {Y : Scheme.{u}} {W V : Y.Opens} (h : W ≤ V)
    (e : ⊤ ≤ W.ι ⁻¹ᵁ V) (y : Γ(Y, V)) :
    (Y.restrictFunctorΓ.hom.app (op W)).hom ((W.ι.appLE V ⊤ e).hom y) = rO h y := by
  have H : W.ι.appLE V ⊤ e ≫ Y.restrictFunctorΓ.hom.app (op W) =
      Y.presheaf.map (homOfLE h).op := by
    rw [Scheme.Opens.ι_appLE, Scheme.restrictFunctorΓ_hom_app]
    exact (Y.presheaf.map_comp _ _).symm
  exact ConcreteCategory.congr_hom H y

private theorem sections_reduce_apply {L : MarkedSmoothLift f π} (B : LiftCover A L) {n : ℕ}
    (s : Fin n → K.ι) (a : Fin n) (x : Γ(L.Y, inter B.U s)) :
    ((A.chart (s a)).reduce (leOfHom (interπ K.U s a))).hom ((B.sections s a).hom x) =
      rO (preimage_inter B s).ge ((L.reduction.app (inter B.U s)).hom x) := by
  have hm : (X.homOfLE (leOfHom (interπ K.U s a)) ≫ (A.chart (s a)).lift.reduction) ≫
      B.chart (s a) = (inter K.U s).ι ≫ L.reduction := by
    rw [Category.assoc, B.reduce (s a), ← Category.assoc, Scheme.homOfLE_ι]
  unfold LiftCover.sections AbelianDeformGluing.ChartLift.reduce
  change (X.restrictFunctorΓ.hom.app (op (inter K.U s))).hom
      (((X.homOfLE (leOfHom (interπ K.U s a)) ≫ (A.chart (s a)).lift.reduction).appLE
        ((A.chart (s a)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s a)⟩) ⊤ _).hom
          (((B.chart (s a)).appLE (inter B.U s)
            ((A.chart (s a)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s a)⟩) _).hom x)) = _
  rw [appLE_comp_appLE_apply, appLE_congr_hom hm, Scheme.Hom.comp_appLE]
  change (X.restrictFunctorΓ.hom.app (op (inter K.U s))).hom
      (((inter K.U s).ι.appLE (L.reduction ⁻¹ᵁ inter B.U s) ⊤ _).hom
        ((L.reduction.app (inter B.U s)).hom x)) = _
  exact restrictFunctorΓ_ι_appLE_apply _ _ _

private theorem reduce_sections_eq_zero_iff {L : MarkedSmoothLift f π} (B : LiftCover A L)
    {n : ℕ} (s : Fin n → K.ι) (a : Fin n) (x : Γ(L.Y, inter B.U s)) :
    ((A.chart (s a)).reduce (leOfHom (interπ K.U s a))).hom ((B.sections s a).hom x) = 0 ↔
      x ∈ idealSections L.reduction (inter B.U s) := by
  rw [sections_reduce_apply]
  change _ ↔ (L.reduction.app (inter B.U s)).hom x = 0
  constructor
  · intro h
    have h' := congrArg (rO (preimage_inter B s).le) h
    rwa [Scheme.Modules.GlueOfCocycle.rO_rO, rO_self, map_zero] at h'
  · intro h
    rw [h, map_zero]

/-- Sections over lifted intersections restrict compatibly with the chart lift of a common
index. -/
private theorem sections_restrict {L : MarkedSmoothLift f π} (B : LiftCover A L) {m m' : ℕ}
    (s : Fin m → K.ι) (φ : Fin m' → Fin m) (a : Fin m') :
    B.sections (s ∘ φ) a ≫ A.res (s (φ a)) (interMap K.U s φ).le
        (leOfHom (interπ K.U (s ∘ φ) a)) =
      L.Y.presheaf.map (interMap B.U s φ).op ≫ B.sections s (φ a) := by
  unfold LiftCover.sections LiftAtlas.res
  exact (Scheme.Hom.appLE_map _ _ _).trans (Scheme.Hom.map_appLE _ _ _).symm

private theorem sections_restrict_apply {L : MarkedSmoothLift f π} (B : LiftCover A L)
    {m m' : ℕ} (s : Fin m → K.ι) (φ : Fin m' → Fin m) (a : Fin m')
    (x : Γ(L.Y, inter B.U (s ∘ φ))) :
    (A.res (s (φ a)) (interMap K.U s φ).le (leOfHom (interπ K.U (s ∘ φ) a))).hom
        ((B.sections (s ∘ φ) a).hom x) =
      (B.sections s (φ a)).hom (rO (interMap B.U s φ).le x) :=
  ConcreteCategory.congr_hom (sections_restrict B s φ a) x

/-- On ideal sections the two transitions of a twist agree. -/
private theorem transition_agree {e e' : A.Transitions}
    {z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1}
    (htwist : e.ChangesBy e' z) (t : Fin 2 → K.ι) (W : X.Opens) (h : W ≤ inter K.U t)
    (hW : IsAffineOpen W) (hi : W ≤ K.U (t 0)) (hj : W ≤ K.U (t 1)) (x : A.ring (t 1) hj)
    (hx : ((A.chart (t 1)).reduce hj).hom x = 0) :
    (e'.app (t 0) (t 1) W hi hj).hom.hom x = (e.app (t 0) (t 1) W hi hj).hom.hom x := by
  have H := htwist t W h hW hi hj x
  dsimp only at H
  rw [hx, map_zero, map_zero] at H
  exact sub_eq_zero.mp H

private theorem inter_le_pair (U : K.ι → X.Opens) {m : ℕ} (s : Fin m → K.ι) (a b : Fin m) :
    inter U s ≤ inter U ![s a, s b] := by
  rw [inter_eq_iInf U ![s a, s b]]
  refine le_iInf fun c => ?_
  fin_cases c
  · exact leOfHom (interπ U s a)
  · exact leOfHom (interπ U s b)

variable {L L' : MarkedSmoothLift f π}

/-- The comparison of the sections of the two lifts through the chart of the first index. -/
private noncomputable def ringTransport (B : LiftCover A L) (B' : LiftCover A L') {n : ℕ}
    (s : Fin (n + 1) → K.ι) : Γ(L.Y, inter B.U s) ≅ Γ(L'.Y, inter B'.U s) :=
  sectionsIso B s 0 ≪≫ (sectionsIso B' s 0).symm

private theorem sections_ringTransport (B : LiftCover A L) (B' : LiftCover A L') {n : ℕ}
    (s : Fin (n + 1) → K.ι) (x : Γ(L.Y, inter B.U s)) :
    (B'.sections s 0).hom ((ringTransport B B' s).hom.hom x) = (B.sections s 0).hom x :=
  ConcreteCategory.congr_hom (sectionsIso B' s 0).inv_hom_id ((B.sections s 0).hom x)

private theorem ringTransport_mem (B : LiftCover A L) (B' : LiftCover A L') {n : ℕ}
    (s : Fin (n + 1) → K.ι) {x : Γ(L.Y, inter B.U s)}
    (hx : x ∈ idealSections L.reduction (inter B.U s)) :
    (ringTransport B B' s).hom.hom x ∈ idealSections L'.reduction (inter B'.U s) := by
  rw [← reduce_sections_eq_zero_iff B' s 0, sections_ringTransport,
    reduce_sections_eq_zero_iff B s 0]
  exact hx

private theorem ringTransport_inv_mem (B : LiftCover A L) (B' : LiftCover A L') {n : ℕ}
    (s : Fin (n + 1) → K.ι) {y : Γ(L'.Y, inter B'.U s)}
    (hy : y ∈ idealSections L'.reduction (inter B'.U s)) :
    (ringTransport B B' s).inv.hom y ∈ idealSections L.reduction (inter B.U s) := by
  have hy' : (ringTransport B B' s).hom.hom ((ringTransport B B' s).inv.hom y) = y :=
    ConcreteCategory.congr_hom (ringTransport B B' s).inv_hom_id y
  rw [← reduce_sections_eq_zero_iff B s 0, ← sections_ringTransport B B' s, hy',
    reduce_sections_eq_zero_iff B' s 0]
  exact hy

/-- On ideal sections the comparison is compatible with the chart of every index. -/
private theorem sections_ringTransport_ideal
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {e e' : A.Transitions}
    {z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1}
    (htwist : e.ChangesBy e' z) (B : LiftCover A L) (B' : LiftCover A L')
    (hB : B.Realizes e) (hB' : B'.Realizes e') {n : ℕ} (s : Fin (n + 1) → K.ι)
    (a : Fin (n + 1)) {x : Γ(L.Y, inter B.U s)}
    (hx : x ∈ idealSections L.reduction (inter B.U s)) :
    (B'.sections s a).hom ((ringTransport B B' s).hom.hom x) = (B.sections s a).hom x := by
  let y := (ringTransport B B' s).hom.hom x
  let ea := e.app (s 0) (s a) (inter K.U s) (leOfHom (interπ K.U s 0)) (leOfHom (interπ K.U s a))
  let ea' := e'.app (s 0) (s a) (inter K.U s) (leOfHom (interπ K.U s 0))
    (leOfHom (interπ K.U s a))
  have hy : ((A.chart (s a)).reduce (leOfHom (interπ K.U s a))).hom
      ((B'.sections s a).hom y) = 0 :=
    (reduce_sections_eq_zero_iff B' s a y).mpr (ringTransport_mem B B' s hx)
  have h₁ : ea'.hom.hom ((B'.sections s a).hom y) = (B'.sections s 0).hom y :=
    ConcreteCategory.congr_hom (hB' s 0 a) y
  have h₂ : ea.hom.hom ((B.sections s a).hom x) = (B.sections s 0).hom x :=
    ConcreteCategory.congr_hom (hB s 0 a) x
  have h₃ : ea'.hom.hom ((B'.sections s a).hom y) = ea.hom.hom ((B'.sections s a).hom y) :=
    transition_agree htwist ![s 0, s a] (inter K.U s) (inter_le_pair K.U s 0 a)
      (hAff s) (leOfHom (interπ K.U s 0)) (leOfHom (interπ K.U s a))
      ((B'.sections s a).hom y) hy
  apply iso_hom_injective ea
  rw [← h₃, h₁, h₂]
  exact sections_ringTransport B B' s x

/-- The comparison on ideal sections as an isomorphism of integral modules. -/
private noncomputable def idealTransport (B : LiftCover A L) (B' : LiftCover A L') {n : ℕ}
    (s : Fin (n + 1) → K.ι) :
    (idealPresheaf L.reduction).obj (op (inter B.U s)) ≅
      (idealPresheaf L'.reduction).obj (op (inter B'.U s)) :=
  LinearEquiv.toModuleIso (AddEquiv.toIntLinearEquiv
    { toFun := fun x => ⟨(ringTransport B B' s).hom.hom x.val, ringTransport_mem B B' s x.property⟩
      invFun := fun y =>
        ⟨(ringTransport B B' s).inv.hom y.val, ringTransport_inv_mem B B' s y.property⟩
      left_inv := fun x => Subtype.ext
        (ConcreteCategory.congr_hom (ringTransport B B' s).hom_inv_id x.val)
      right_inv := fun y => Subtype.ext
        (ConcreteCategory.congr_hom (ringTransport B B' s).inv_hom_id y.val)
      map_add' := fun x y => Subtype.ext (map_add (ringTransport B B' s).hom.hom x.val y.val) })

private theorem idealTransport_val (B : LiftCover A L) (B' : LiftCover A L') {n : ℕ}
    (s : Fin (n + 1) → K.ι) (x : (idealPresheaf L.reduction).obj (op (inter B.U s))) :
    ((idealTransport B B' s).hom.hom x).val = (ringTransport B B' s).hom.hom x.val :=
  rfl

private theorem idealTransport_naturality
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {e e' : A.Transitions}
    {z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1}
    (htwist : e.ChangesBy e' z) (B : LiftCover A L) (B' : LiftCover A L')
    (hB : B.Realizes e) (hB' : B'.Realizes e') {n : ℕ} (s : Fin (n + 2) → K.ι)
    (k : Fin (n + 2)) :
    (idealTransport B B' (s ∘ k.succAbove)).hom ≫
        (idealPresheaf L'.reduction).map (interMap B'.U s k.succAbove).op =
      (idealPresheaf L.reduction).map (interMap B.U s k.succAbove).op ≫
        (idealTransport B B' s).hom := by
  ext x
  apply Subtype.ext
  apply sections_injective B' s (k.succAbove 0)
  change (B'.sections s (k.succAbove 0)).hom
      (rO (interMap B'.U s k.succAbove).le
        ((idealTransport B B' (s ∘ k.succAbove)).hom.hom x).val) =
    (B'.sections s (k.succAbove 0)).hom
      ((idealTransport B B' s).hom.hom ((idealPresheaf L.reduction).map
        (interMap B.U s k.succAbove).op |>.hom x)).val
  rw [← sections_restrict_apply B' s k.succAbove 0, idealTransport_val, idealTransport_val,
    sections_ringTransport, sections_restrict_apply B s k.succAbove 0,
    sections_ringTransport_ideal hAff htwist B B' hB hB' s (k.succAbove 0)
      ((idealPresheaf L.reduction).map (interMap B.U s k.succAbove).op |>.hom x).property]
  rfl

/-- Step 1: the ideal Čech complexes of the two lifts agree in the fixed chart of the first
index. -/
private theorem idealCech_iso_of_changesBy
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {e e' : A.Transitions}
    {z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1}
    (htwist : e.ChangesBy e' z) (B : LiftCover A L) (B' : LiftCover A L')
    (hB : B.Realizes e) (hB' : B'.Realizes e') :
    ∃ F : idealCech L.reduction B.cover ≅ idealCech L'.reduction B'.cover,
      B.PreservesIdealSections B' F.hom := by
  let P := idealPresheaf L.reduction
  let P' := idealPresheaf L'.reduction
  let Fn (n : ℕ) : ((cechComplexFunctor B.U).obj P).X n ≅ ((cechComplexFunctor B'.U).obj P').X n :=
    { hom := Stacks.CategoryTheory.CechComplex.lift B'.U P'
        (fun s => cechπ B.U P n s ≫ (idealTransport B B' s).hom)
      inv := Stacks.CategoryTheory.CechComplex.lift B.U P
        (fun s => cechπ B'.U P' n s ≫ (idealTransport B B' s).inv)
      hom_inv_id := by
        apply Stacks.CategoryTheory.CechComplex.hom_ext B.U P
        intro s
        simp only [Category.assoc, Stacks.CategoryTheory.CechComplex.lift_comp_π,
          Stacks.CategoryTheory.CechComplex.lift_comp_π_assoc, Iso.hom_inv_id, Category.comp_id,
          Category.id_comp]
      inv_hom_id := by
        apply Stacks.CategoryTheory.CechComplex.hom_ext B'.U P'
        intro s
        simp only [Category.assoc, Stacks.CategoryTheory.CechComplex.lift_comp_π,
          Stacks.CategoryTheory.CechComplex.lift_comp_π_assoc, Iso.inv_hom_id, Category.comp_id,
          Category.id_comp] }
  have hFn (n : ℕ) (s : Fin (n + 1) → K.ι) :
      (Fn n).hom ≫ cechπ B'.U P' n s = cechπ B.U P n s ≫ (idealTransport B B' s).hom :=
    Stacks.CategoryTheory.CechComplex.lift_comp_π _ _ _ s
  refine ⟨HomologicalComplex.Hom.isoOfComponents Fn (fun i j hij => ?_), ?_⟩
  · obtain rfl : i + 1 = j := hij
    change (Fn i).hom ≫ ((cechComplexFunctor B'.U).obj P').d i (i + 1) =
      ((cechComplexFunctor B.U).obj P).d i (i + 1) ≫ (Fn (i + 1)).hom
    apply Stacks.CategoryTheory.CechComplex.hom_ext B'.U P'
    intro s
    rw [Category.assoc, Stacks.CategoryTheory.CechComplex.d_comp_π, Preadditive.comp_sum,
      Category.assoc, hFn, ← Category.assoc, Stacks.CategoryTheory.CechComplex.d_comp_π,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, ← Category.assoc, hFn,
      Category.assoc, Category.assoc,
      idealTransport_naturality hAff htwist B B' hB hB' s k]
  · intro n s v
    have hv : (cechπ B'.U P' n s).hom ((Fn n).hom.hom v) =
        (idealTransport B B' s).hom.hom ((cechπ B.U P n s).hom v) :=
      ConcreteCategory.congr_hom (hFn n s) v
    change (B'.sections s 0).hom ((cechπ B'.U P' n s).hom ((Fn n).hom.hom v)).val = _
    rw [hv]
    exact sections_ringTransport B B' s _

/-! ### Step 2: the logarithmic derivative cycle -/

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom

/-- An element of a Čech cochain group from its components. -/
private noncomputable def cechElem {Y : Scheme.{u}} {ι : Type u} (U : ι → Y.Opens)
    {S₀ : Type v} [Ring S₀] (P : Y.Opensᵒᵖ ⥤ ModuleCat.{u} S₀) {n : ℕ}
    (v : ∀ t : Fin (n + 1) → ι, P.obj (op (inter U t))) : ((cechComplexFunctor U).obj P).X n :=
  (ModuleCat.piIsoPi (fun t : Fin (n + 1) → ι => P.obj (op (inter U t)))).inv.hom v

private theorem π_cechElem {Y : Scheme.{u}} {ι : Type u} (U : ι → Y.Opens)
    {S₀ : Type v} [Ring S₀] (P : Y.Opensᵒᵖ ⥤ ModuleCat.{u} S₀) {n : ℕ}
    (v : ∀ t : Fin (n + 1) → ι, P.obj (op (inter U t))) (t : Fin (n + 1) → ι) :
    (cechπ U P n t).hom (cechElem U P v) = v t :=
  ConcreteCategory.congr_hom
    (ModuleCat.piIsoPi_inv_kernel_ι (fun t : Fin (n + 1) → ι => P.obj (op (inter U t))) t) v

private theorem cech_ext {Y : Scheme.{u}} {ι : Type u} (U : ι → Y.Opens)
    {S₀ : Type v} [Ring S₀] (P : Y.Opensᵒᵖ ⥤ ModuleCat.{u} S₀) {n : ℕ}
    {x y : ((cechComplexFunctor U).obj P).X n}
    (h : ∀ t, (cechπ U P n t).hom x = (cechπ U P n t).hom y) : x = y := by
  let Z := fun t : Fin (n + 1) → ι => P.obj (op (inter U t))
  have hc (w : ((cechComplexFunctor U).obj P).X n) (t : Fin (n + 1) → ι) :
      ((ModuleCat.piIsoPi Z).hom.hom w) t = (cechπ U P n t).hom w :=
    ConcreteCategory.congr_hom (ModuleCat.piIsoPi_hom_ker_subtype Z t) w
  apply (ModuleCat.mono_iff_injective (ModuleCat.piIsoPi Z).hom).mp inferInstance
  funext t
  rw [hc, hc, h]

private theorem sum_fin_three_signs {M : Type*} [AddCommGroup M] (a : Fin 3 → M) :
    ∑ k : Fin 3, (-1 : ℤ) ^ (k : ℕ) • a k = a 0 - a 1 + a 2 := by
  rw [Fin.sum_univ_three]
  change (1 : ℤ) • a 0 + (-1 : ℤ) • a 1 + (1 : ℤ) • a 2 = _
  rw [one_zsmul, neg_one_zsmul, one_zsmul, sub_eq_add_neg]

private theorem sum_fin_four_signs {M : Type*} [AddCommGroup M] (a : Fin 4 → M) :
    ∑ k : Fin 4, (-1 : ℤ) ^ (k : ℕ) • a k = a 0 - a 1 + a 2 - a 3 := by
  rw [Fin.sum_univ_four]
  change (1 : ℤ) • a 0 + (-1 : ℤ) • a 1 + (1 : ℤ) • a 2 + (-1 : ℤ) • a 3 = _
  rw [one_zsmul, neg_one_zsmul, one_zsmul, neg_one_zsmul, sub_eq_add_neg, sub_eq_add_neg]

private theorem cech_d_apply {Y : Scheme.{u}} {ι : Type u} (U : ι → Y.Opens)
    {S₀ : Type v} [Ring S₀] (P : Y.Opensᵒᵖ ⥤ ModuleCat.{u} S₀) (n : ℕ)
    (x : ((cechComplexFunctor U).obj P).X n) (t : Fin (n + 2) → ι) :
    (cechπ U P (n + 1) t).hom ((((cechComplexFunctor U).obj P).d n (n + 1)).hom x) =
      ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) •
        (P.map (interMap U t k.succAbove).op).hom ((cechπ U P n (t ∘ k.succAbove)).hom x) := by
  let ev : (((cechComplexFunctor U).obj P).X n ⟶ P.obj (op (inter U t))) →+
      P.obj (op (inter U t)) :=
    { toFun := fun φ => φ.hom x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h := congrArg ev (Stacks.CategoryTheory.CechComplex.d_comp_π U P n t)
  rw [map_sum] at h
  simp only [map_zsmul] at h
  exact h

private theorem iCycles_d_apply {Y : Scheme.{u}} {ι : Type u} (U : ι → Y.Opens)
    {S₀ : Type v} [Ring S₀] (P : Y.Opensᵒᵖ ⥤ ModuleCat.{u} S₀) (n : ℕ)
    (z : ((cechComplexFunctor U).obj P).cycles n) :
    (((cechComplexFunctor U).obj P).d n (n + 1)).hom
      ((((cechComplexFunctor U).obj P).iCycles n).hom z) = 0 :=
  ConcreteCategory.congr_hom (((cechComplexFunctor U).obj P).iCycles_d n (n + 1)) z

private theorem coeff_transition (e : A.Transitions) (i j : K.ι) {W : X.Opens}
    (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hW : IsAffineOpen W) :
    letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) W
    ∀ v : Γ(X, W) ⊗[R'] RingHom.ker π,
      (e.app i j W hi hj).hom.hom ((A.idealSections j W hj hW).coeff v) =
        (A.idealSections i W hi hW).coeff v := by
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) W
  let := sectionAlg (A.chart j).lift.g ((A.chart j).liftOpen ⟨W, hj⟩)
  let := sectionAlg (A.chart i).lift.g ((A.chart i).liftOpen ⟨W, hi⟩)
  let φ := (e.app i j W hi hj).hom
  let a := A.idealSections i W hi hW
  let b := A.idealSections j W hj hW
  intro v
  change φ.hom (b.coeff v) = a.coeff v
  induction v using TensorProduct.inductionOn with
  | tmul x t =>
    obtain ⟨y, rfl⟩ := b.surj x
    have hr : ((A.chart i).reduce hi).hom (φ.hom y) = ((A.chart j).reduce hj).hom y :=
      ConcreteCategory.congr_hom (e.reduce i j W hi hj) y
    have hs : φ.hom (algebraMap R' _ t.val) = algebraMap R' _ t.val :=
      ConcreteCategory.congr_hom (e.overBase i j W hi hj)
        ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom t.val)
    rw [b.coeff_tmul, map_mul, hs, ← hr, a.coeff_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem reduction_rO {U V : L.Y.Opens} (h : V ≤ U) (x : Γ(L.Y, U)) :
    (L.reduction.app V).hom (rO h x) =
      rO (show L.reduction ⁻¹ᵁ V ≤ L.reduction ⁻¹ᵁ U from fun _ hx => h hx)
        ((L.reduction.app U).hom x) :=
  ConcreteCategory.congr_hom (L.reduction.naturality (homOfLE h).op) x

/-- Chart restriction between lifted intersections commutes with reduction. -/
private theorem chart_res_reduce (B : LiftCover A L) {m m' : ℕ} (s : Fin m → K.ι)
    (φ : Fin m' → Fin m) (a : Fin m') (y : A.ring ((s ∘ φ) a) (leOfHom (interπ K.U (s ∘ φ) a))) :
    ((A.chart (s (φ a))).reduce (leOfHom (interπ K.U s (φ a)))).hom
        ((A.res (s (φ a)) (interMap K.U s φ).le (leOfHom (interπ K.U (s ∘ φ) a))).hom y) =
      rO (interMap K.U s φ).le
        (((A.chart ((s ∘ φ) a)).reduce (leOfHom (interπ K.U (s ∘ φ) a))).hom y) := by
  obtain ⟨x, rfl⟩ : ∃ x, (B.sections (s ∘ φ) a).hom x = y :=
    ⟨(sectionsIso B (s ∘ φ) a).inv.hom y,
      ConcreteCategory.congr_hom (sectionsIso B (s ∘ φ) a).inv_hom_id y⟩
  rw [sections_restrict_apply, sections_reduce_apply B s (φ a),
    sections_reduce_apply B (s ∘ φ) a, reduction_rO, Scheme.Modules.GlueOfCocycle.rO_rO,
    Scheme.Modules.GlueOfCocycle.rO_rO]

private theorem coeff_restrict (B : LiftCover A L)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {m m' : ℕ} (s : Fin (m + 1) → K.ι) (φ : Fin (m' + 1) → Fin (m + 1)) (a : Fin (m' + 1)) :
    letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U (s ∘ φ))
    ∀ v : Γ(X, inter K.U (s ∘ φ)) ⊗[R'] RingHom.ker π,
      (A.res (s (φ a)) (interMap K.U s φ).le (leOfHom (interπ K.U (s ∘ φ) a))).hom
          ((A.idealSections ((s ∘ φ) a) (inter K.U (s ∘ φ)) (leOfHom (interπ K.U (s ∘ φ) a))
            (hAff (s ∘ φ))).coeff v) =
        (A.idealSections (s (φ a)) (inter K.U s) (leOfHom (interπ K.U s (φ a))) (hAff s)).coeff
          (AbelianDeformGluing.restrictIdealCoefficient (f ≫ Spec.map (CommRingCat.ofHom π))
            (RingHom.ker π) (interMap K.U s φ).le v) := by
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U (s ∘ φ))
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U s)
  let C := A.chart (s (φ a))
  let S := C.liftOpen ⟨inter K.U (s ∘ φ), leOfHom (interπ K.U (s ∘ φ) a)⟩
  let T := C.liftOpen ⟨inter K.U s, leOfHom (interπ K.U s (φ a))⟩
  let := sectionAlg C.lift.g S
  let := sectionAlg C.lift.g T
  let ρ := A.res (s (φ a)) (interMap K.U s φ).le (leOfHom (interπ K.U (s ∘ φ) a))
  let α := A.idealSections ((s ∘ φ) a) (inter K.U (s ∘ φ)) (leOfHom (interπ K.U (s ∘ φ) a))
    (hAff (s ∘ φ))
  let β := A.idealSections (s (φ a)) (inter K.U s) (leOfHom (interπ K.U s (φ a))) (hAff s)
  have hb : C.lift.g.appLE ⊤ S le_top ≫ ρ = C.lift.g.appLE ⊤ T le_top :=
    C.lift.g.appLE_map le_top (homOfLE (C.liftOpen.monotone (interMap K.U s φ).le)).op
  let := sectionAlg (A.chart ((s ∘ φ) a)).lift.g
    ((A.chart ((s ∘ φ) a)).liftOpen ⟨inter K.U (s ∘ φ), leOfHom (interπ K.U (s ∘ φ) a)⟩)
  have hbase (r : R') : ρ.hom (algebraMap R' Γ((A.chart ((s ∘ φ) a)).lift.Y,
      (A.chart ((s ∘ φ) a)).liftOpen ⟨inter K.U (s ∘ φ), leOfHom (interπ K.U (s ∘ φ) a)⟩) r) =
      algebraMap R' Γ(C.lift.Y, T) r :=
    ConcreteCategory.congr_hom hb ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom r)
  intro v
  change ρ.hom (α.coeff v) = β.coeff _
  induction v using TensorProduct.inductionOn with
  | tmul x t =>
    obtain ⟨y, rfl⟩ := α.surj x
    have hr : (sectionRes (f ≫ Spec.map (CommRingCat.ofHom π)) (interMap K.U s φ).le)
        (((A.chart ((s ∘ φ) a)).reduce (leOfHom (interπ K.U (s ∘ φ) a))).hom y) =
        ((A.chart (s (φ a))).reduce (leOfHom (interπ K.U s (φ a)))).hom (ρ.hom y) :=
      (chart_res_reduce B s φ a y).symm
    rw [α.coeff_tmul, map_mul, hbase]
    have hrt : AbelianDeformGluing.restrictIdealCoefficient (f ≫ Spec.map (CommRingCat.ofHom π))
        (RingHom.ker π) (interMap K.U s φ).le
          (((A.chart ((s ∘ φ) a)).reduce (leOfHom (interπ K.U (s ∘ φ) a))).hom y ⊗ₜ[R'] t) =
        ((A.chart (s (φ a))).reduce (leOfHom (interπ K.U s (φ a)))).hom (ρ.hom y) ⊗ₜ[R'] t := by
      change (sectionRes (f ≫ Spec.map (CommRingCat.ofHom π)) (interMap K.U s φ).le)
        (((A.chart ((s ∘ φ) a)).reduce (leOfHom (interπ K.U (s ∘ φ) a))).hom y) ⊗ₜ[R'] t = _
      rw [hr]
    rw [hrt, β.coeff_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A lifted section whose chart coefficient is known restricts to the coefficient of the
restricted tensor, read in the chart of the first index. -/
private theorem sections_restrict_coeff
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {e : A.Transitions} (B : LiftCover A L) (hB : B.Realizes e) {m m' : ℕ}
    (s : Fin (m + 1) → K.ι) (φ : Fin (m' + 1) → Fin (m + 1)) (y : Γ(L.Y, inter B.U (s ∘ φ)))
    (v : letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U (s ∘ φ))
      Γ(X, inter K.U (s ∘ φ)) ⊗[R'] RingHom.ker π)
    (hy : (B.sections (s ∘ φ) 0).hom y =
      (A.idealSections ((s ∘ φ) 0) (inter K.U (s ∘ φ)) (leOfHom (interπ K.U (s ∘ φ) 0))
        (hAff (s ∘ φ))).coeff v) :
    (B.sections s 0).hom (rO (interMap B.U s φ).le y) =
      (A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) (hAff s)).coeff
        (AbelianDeformGluing.restrictIdealCoefficient (f ≫ Spec.map (CommRingCat.ofHom π))
          (RingHom.ker π) (interMap K.U s φ).le v) := by
  have h1 : (A.res (s (φ 0)) (interMap K.U s φ).le (leOfHom (interπ K.U (s ∘ φ) 0))).hom
      ((B.sections (s ∘ φ) 0).hom y) = (B.sections s (φ 0)).hom (rO (interMap B.U s φ).le y) :=
    sections_restrict_apply B s φ 0 y
  have h2 := coeff_restrict B hAff s φ 0 v
  have h3 : (e.app (s 0) (s (φ 0)) (inter K.U s) (leOfHom (interπ K.U s 0))
      (leOfHom (interπ K.U s (φ 0)))).hom.hom
        ((B.sections s (φ 0)).hom (rO (interMap B.U s φ).le y)) =
      (B.sections s 0).hom (rO (interMap B.U s φ).le y) :=
    ConcreteCategory.congr_hom (hB s 0 (φ 0)) _
  have h4 := coeff_transition e (s 0) (s (φ 0)) (leOfHom (interπ K.U s 0))
    (leOfHom (interπ K.U s (φ 0))) (hAff s)
    (AbelianDeformGluing.restrictIdealCoefficient (f ≫ Spec.map (CommRingCat.ofHom π))
      (RingHom.ker π) (interMap K.U s φ).le v)
  rw [← h3, ← h1, hy, h2, h4]

private theorem coeff_mem_ideal (B : LiftCover A L)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {n : ℕ} (s : Fin (n + 1) → K.ι)
    (v : letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U s)
      Γ(X, inter K.U s) ⊗[R'] RingHom.ker π) :
    (sectionsIso B s 0).inv.hom
        ((A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) (hAff s)).coeff v) ∈
      idealSections L.reduction (inter B.U s) := by
  let c := (A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) (hAff s)).coeff v
  rw [← reduce_sections_eq_zero_iff B s 0]
  have hc : (B.sections s 0).hom ((sectionsIso B s 0).inv.hom c) = c :=
    ConcreteCategory.congr_hom (sectionsIso B s 0).inv_hom_id c
  rw [hc]
  have hm : c ∈ Set.range
      (A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) (hAff s)).coeff :=
    ⟨v, rfl⟩
  rw [(A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) (hAff s)).range_eq_ker]
    at hm
  exact RingHom.mem_ker.mp hm

private theorem map_ringInverse {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) {x : S}
    (hx : IsUnit x) : φ (Ring.inverse x) = Ring.inverse (φ x) := by
  have hy : IsUnit (φ x) := hx.map φ
  calc φ (Ring.inverse x) = φ (Ring.inverse x) * (φ x * Ring.inverse (φ x)) := by
        rw [Ring.mul_inverse_cancel _ hy, mul_one]
    _ = φ (Ring.inverse x * x) * Ring.inverse (φ x) := by rw [map_mul, mul_assoc]
    _ = Ring.inverse (φ x) := by rw [Ring.inverse_mul_cancel _ hx, map_one, one_mul]

private theorem logDeriv_mul {R₀ S M : Type*} [CommRing R₀] [CommRing S] [Algebra R₀ S]
    [AddCommGroup M] [Module S M] [Module R₀ M] (D : Derivation R₀ S M) {a b : S}
    (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) • D (a * b) = Ring.inverse a • D a + Ring.inverse b • D b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, Units.val_mul,
    Derivation.leibniz, smul_add, smul_smul, smul_smul]
  have h1 : (↑(u * v)⁻¹ : S) * u = ↑v⁻¹ := by
    rw [← Units.val_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have h2 : (↑(u * v)⁻¹ : S) * v = ↑u⁻¹ := by
    rw [← Units.val_mul, mul_comm u v, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [h1, h2, add_comm]

private theorem logDeriv_cocycle {R₀ S M : Type*} [CommRing R₀] [CommRing S] [Algebra R₀ S]
    [AddCommGroup M] [Module S M] [Module R₀ M] (D₀₁ D₁₂ D₀₂ : Derivation R₀ S M)
    (hD : ∀ x, D₁₂ x - D₀₂ x + D₀₁ x = 0) {a b c : S} (ha : IsUnit a) (hb : IsUnit b)
    (hc : a * b = c) :
    Ring.inverse b • D₁₂ b - Ring.inverse b • D₀₂ b + Ring.inverse c • D₀₁ c -
      Ring.inverse a • D₀₁ a = 0 := by
  subst hc
  have h02 : D₀₂ b = D₁₂ b + D₀₁ b := by
    rw [← sub_eq_zero, show D₀₂ b - (D₁₂ b + D₀₁ b) = -(D₁₂ b - D₀₂ b + D₀₁ b) by abel, hD b,
      neg_zero]
  rw [logDeriv_mul D₀₁ ha hb, h02, smul_add]
  abel

/-- The derivation of the cycle on an affine open of a double intersection. -/
private noncomputable abbrev Dz
    (z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1)
    (t : Fin 2 → K.ι) (W : X.Opens) (h : W ≤ inter K.U t) (hW : IsAffineOpen W) :
    AbelianDeformGluing.derivationsAt (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) W :=
  ((cechπ K.U (AbelianDeformGluing.derivationPresheaf (f ≫ Spec.map (CommRingCat.ofHom π))
      (RingHom.ker π)) 1 t).hom
    (((derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).iCycles 1).hom
      z)).val ⟨W, h, hW⟩

private theorem Dz_congr
    (z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1)
    {t t' : Fin 2 → K.ι} (ht : t = t') (W : X.Opens) (h : W ≤ inter K.U t)
    (h' : W ≤ inter K.U t') (hW : IsAffineOpen W) : Dz z t W h hW = Dz z t' W h' hW := by
  subst ht
  rfl

private theorem Dz_restrict
    (z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1)
    (t : Fin 2 → K.ι) {V W : X.Opens} (e : V ≤ W) (h : W ≤ inter K.U t) (hW : IsAffineOpen W)
    (hV : IsAffineOpen V) (x : Γ(X, W)) :
    AbelianDeformGluing.restrictIdealCoefficient (f ≫ Spec.map (CommRingCat.ofHom π))
        (RingHom.ker π) e (Dz z t W h hW x) =
      Dz z t V (e.trans h) hV (sectionRes (f ≫ Spec.map (CommRingCat.ofHom π)) e x) :=
  ((cechπ K.U (AbelianDeformGluing.derivationPresheaf (f ≫ Spec.map (CommRingCat.ofHom π))
      (RingHom.ker π)) 1 t).hom
    (((derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).iCycles 1).hom
      z)).property ⟨V, e.trans h, hV⟩ ⟨W, h, hW⟩ e x

private theorem rIC_smul {V W : X.Opens} (e : V ≤ W) :
    letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) W
    letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) V
    ∀ (r : Γ(X, W)) (m : Γ(X, W) ⊗[R'] RingHom.ker π),
      AbelianDeformGluing.restrictIdealCoefficient (f ≫ Spec.map (CommRingCat.ofHom π))
          (RingHom.ker π) e (r • m) =
        sectionRes (f ≫ Spec.map (CommRingCat.ofHom π)) e r •
          AbelianDeformGluing.restrictIdealCoefficient (f ≫ Spec.map (CommRingCat.ofHom π))
            (RingHom.ker π) e m := by
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) W
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) V
  intro r m
  induction m using TensorProduct.inductionOn with
  | tmul x i =>
    simp only [AbelianDeformGluing.restrictIdealCoefficient, TensorProduct.smul_tmul',
      smul_eq_mul, TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
      map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

private theorem inter_le_tail (U : K.ι → X.Opens) (s : Fin 3 → K.ι) :
    inter U s ≤ inter U (fun a : Fin 2 => s a.castSucc) := by
  rw [inter_eq_iInf U (fun a : Fin 2 => s a.castSucc)]
  exact le_iInf fun a => leOfHom (interπ U s a.castSucc)

private theorem inter_le_inf {Y : Scheme.{u}} (U : K.ι → Y.Opens) {m : ℕ} (s : Fin m → K.ι)
    (a b : Fin m) :
    inter U s ≤ U (s a) ⊓ U (s b) :=
  le_inf (leOfHom (interπ U s a)) (leOfHom (interπ U s b))

/-- The logarithmic derivative of the second transition unit on a triple intersection. -/
private noncomputable def logDerivativeCoeff
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    (z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1)
    (g : Scheme.Modules.UnitCocycle K.U) (s : Fin 3 → K.ι) :
    letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U s)
    Γ(X, inter K.U s) ⊗[R'] RingHom.ker π :=
  letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U s)
  Ring.inverse (rO (inter_le_inf K.U s 1 2) (g.u (s 1) (s 2))) •
    Dz z (fun a => s a.castSucc) (inter K.U s) (inter_le_tail K.U s) (hAff s)
      (rO (inter_le_inf K.U s 1 2) (g.u (s 1) (s 2)))

private theorem rIC_logDerivativeCoeff
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    (z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1)
    (g : Scheme.Modules.UnitCocycle K.U) (s : Fin 3 → K.ι) {W : X.Opens}
    (hW : W ≤ inter K.U s) (hWa : IsAffineOpen W) :
    letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) W
    AbelianDeformGluing.restrictIdealCoefficient (f ≫ Spec.map (CommRingCat.ofHom π))
        (RingHom.ker π) hW (logDerivativeCoeff hAff z g s) =
      Ring.inverse (rO (hW.trans (inter_le_inf K.U s 1 2)) (g.u (s 1) (s 2))) •
        Dz z (fun a => s a.castSucc) W (hW.trans (inter_le_tail K.U s)) hWa
          (rO (hW.trans (inter_le_inf K.U s 1 2)) (g.u (s 1) (s 2))) := by
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) W
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U s)
  have hu : IsUnit (rO (inter_le_inf K.U s 1 2) (g.u (s 1) (s 2))) :=
    (g.isUnit (s 1) (s 2)).map _
  unfold logDerivativeCoeff
  rw [rIC_smul, Dz_restrict z _ hW _ _ hWa]
  have hres : ∀ y : Γ(X, inter K.U s),
      sectionRes (f ≫ Spec.map (CommRingCat.ofHom π)) hW y = rO hW y := fun _ => rfl
  rw [hres, hres, map_ringInverse _ hu, Scheme.Modules.GlueOfCocycle.rO_rO]

private theorem Dz_cycle
    (z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1)
    (u : Fin 3 → K.ι) {W : X.Opens} (hW : W ≤ inter K.U u) (hWa : IsAffineOpen W)
    (x : Γ(X, W)) :
    Dz z ![u 1, u 2] W (hW.trans (inter_le_pair K.U u 1 2)) hWa x -
        Dz z ![u 0, u 2] W (hW.trans (inter_le_pair K.U u 0 2)) hWa x +
      Dz z ![u 0, u 1] W (hW.trans (inter_le_pair K.U u 0 1)) hWa x = 0 := by
  let P := AbelianDeformGluing.derivationPresheaf (f ≫ Spec.map (CommRingCat.ofHom π))
    (RingHom.ker π)
  let Cd := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) W
  have hd := iCycles_d_apply K.U P 1 z
  have h0 := congrArg (cechπ K.U P 2 u).hom hd
  rw [cech_d_apply, map_zero] at h0
  let ev : P.obj (op (inter K.U u)) →+ Γ(X, W) ⊗[R'] RingHom.ker π :=
    { toFun := fun D => D.val ⟨W, hW, hWa⟩ x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h1 := congrArg ev h0
  rw [map_sum, map_zero] at h1
  simp only [map_zsmul] at h1
  rw [sum_fin_three_signs] at h1
  have e0 : ev ((P.map (interMap K.U u (Fin.succAbove 0)).op).hom
      ((cechπ K.U P 1 (u ∘ Fin.succAbove 0)).hom ((Cd.iCycles 1).hom z))) =
      Dz z ![u 1, u 2] W (hW.trans (inter_le_pair K.U u 1 2)) hWa x :=
    congrArg (fun D => D x) (Dz_congr z (t := u ∘ Fin.succAbove 0)
      (by funext j; fin_cases j <;> rfl) W
      (hW.trans (interMap K.U u (Fin.succAbove 0)).le) _ hWa)
  have e1 : ev ((P.map (interMap K.U u (Fin.succAbove 1)).op).hom
      ((cechπ K.U P 1 (u ∘ Fin.succAbove 1)).hom ((Cd.iCycles 1).hom z))) =
      Dz z ![u 0, u 2] W (hW.trans (inter_le_pair K.U u 0 2)) hWa x :=
    congrArg (fun D => D x) (Dz_congr z (t := u ∘ Fin.succAbove 1)
      (by funext j; fin_cases j <;> rfl) W
      (hW.trans (interMap K.U u (Fin.succAbove 1)).le) _ hWa)
  have e2 : ev ((P.map (interMap K.U u (Fin.succAbove 2)).op).hom
      ((cechπ K.U P 1 (u ∘ Fin.succAbove 2)).hom ((Cd.iCycles 1).hom z))) =
      Dz z ![u 0, u 1] W (hW.trans (inter_le_pair K.U u 0 1)) hWa x :=
    congrArg (fun D => D x) (Dz_congr z (t := u ∘ Fin.succAbove 2)
      (by funext j; fin_cases j <;> rfl) W
      (hW.trans (interMap K.U u (Fin.succAbove 2)).le) _ hWa)
  rw [e0, e1, e2] at h1
  exact h1

/-- Step 2: the logarithmic derivatives of the line cocycle along the derivation cycle form a
two-cycle. -/
private theorem exists_logDerivative_cycle
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {e : A.Transitions}
    (z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1)
    (B : LiftCover A L) (hB : B.Realizes e) (g : Scheme.Modules.UnitCocycle K.U) :
    ∃ δ : (idealCech L.reduction B.cover).cycles 2,
      B.RepresentsLogDerivative (fun s => hAff s) g z δ := by
  let P := idealPresheaf L.reduction
  let C := idealCech L.reduction B.cover
  let coeffAt (s : Fin 3 → K.ι) :=
    (A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) (hAff s)).coeff
      (logDerivativeCoeff hAff z g s)
  let v : ∀ s : Fin 3 → K.ι, P.obj (op (inter B.U s)) := fun s =>
    ⟨(sectionsIso B s 0).inv.hom (coeffAt s), coeff_mem_ideal B hAff s _⟩
  have hv (s : Fin 3 → K.ι) : (B.sections s 0).hom (v s).val = coeffAt s :=
    ConcreteCategory.congr_hom (sectionsIso B s 0).inv_hom_id (coeffAt s)
  let x : ((cechComplexFunctor B.U).obj P).X 2 := cechElem B.U P v
  have hd : (C.d 2 3).hom x = 0 := by
    apply cech_ext B.U P
    intro s
    change (cechπ B.U P (2 + 1) s).hom ((((cechComplexFunctor B.U).obj P).d 2 (2 + 1)).hom x) =
      (cechπ B.U P 3 s).hom 0
    rw [cech_d_apply, map_zero]
    simp only [x, π_cechElem]
    apply Subtype.ext
    apply sections_injective B s 0
    let Ψ : P.obj (op (inter B.U s)) →+ A.ring (s 0) (leOfHom (interπ K.U s 0)) :=
      { toFun := fun y => (B.sections s 0).hom y.val
        map_zero' := map_zero _
        map_add' := fun y y' => map_add _ y.val y'.val }
    change Ψ _ = Ψ 0
    rw [map_sum, map_zero]
    simp only [map_zsmul]
    rw [sum_fin_four_signs]
    have hface (k : Fin 4) : Ψ ((P.map (interMap B.U s k.succAbove).op).hom (v (s ∘ k.succAbove))) =
        (A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) (hAff s)).coeff
          (AbelianDeformGluing.restrictIdealCoefficient (f ≫ Spec.map (CommRingCat.ofHom π))
            (RingHom.ker π) (interMap K.U s k.succAbove).le
            (logDerivativeCoeff hAff z g (s ∘ k.succAbove))) :=
      sections_restrict_coeff hAff B hB s k.succAbove (v (s ∘ k.succAbove)).val _
        (hv (s ∘ k.succAbove))
    rw [hface 0, hface 1, hface 2, hface 3, ← map_sub, ← map_add, ← map_sub]
    let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U s)
    rw [rIC_logDerivativeCoeff hAff z g _ _ (hAff s), rIC_logDerivativeCoeff hAff z g _ _ (hAff s),
      rIC_logDerivativeCoeff hAff z g _ _ (hAff s), rIC_logDerivativeCoeff hAff z g _ _ (hAff s)]
    have d0 : Dz z (fun a => (s ∘ Fin.succAbove 0) a.castSucc) (inter K.U s)
        ((interMap K.U s (Fin.succAbove 0)).le.trans (inter_le_tail K.U (s ∘ Fin.succAbove 0)))
        (hAff s) = Dz z ![s 1, s 2] (inter K.U s) (inter_le_pair K.U s 1 2) (hAff s) :=
      Dz_congr z (by funext j; fin_cases j <;> rfl) _ _ _ (hAff s)
    have d1 : Dz z (fun a => (s ∘ Fin.succAbove 1) a.castSucc) (inter K.U s)
        ((interMap K.U s (Fin.succAbove 1)).le.trans (inter_le_tail K.U (s ∘ Fin.succAbove 1)))
        (hAff s) = Dz z ![s 0, s 2] (inter K.U s) (inter_le_pair K.U s 0 2) (hAff s) :=
      Dz_congr z (by funext j; fin_cases j <;> rfl) _ _ _ (hAff s)
    have d2 : Dz z (fun a => (s ∘ Fin.succAbove 2) a.castSucc) (inter K.U s)
        ((interMap K.U s (Fin.succAbove 2)).le.trans (inter_le_tail K.U (s ∘ Fin.succAbove 2)))
        (hAff s) = Dz z ![s 0, s 1] (inter K.U s) (inter_le_pair K.U s 0 1) (hAff s) :=
      Dz_congr z (by funext j; fin_cases j <;> rfl) _ _ _ (hAff s)
    have d3 : Dz z (fun a => (s ∘ Fin.succAbove 3) a.castSucc) (inter K.U s)
        ((interMap K.U s (Fin.succAbove 3)).le.trans (inter_le_tail K.U (s ∘ Fin.succAbove 3)))
        (hAff s) = Dz z ![s 0, s 1] (inter K.U s) (inter_le_pair K.U s 0 1) (hAff s) :=
      Dz_congr z (by funext j; fin_cases j <;> rfl) _ _ _ (hAff s)
    rw [d0, d1, d2, d3]
    have hcyc := Dz_cycle z (fun a : Fin 3 => s a.castSucc) (W := inter K.U s) (by
        rw [inter_eq_iInf K.U (fun a : Fin 3 => s a.castSucc)]
        exact le_iInf fun a => leOfHom (interπ K.U s a.castSucc)) (hAff s)
    have hcoc := g.cocycle_le (s 1) (s 2) (s 3) (inter_le_inf K.U s 1 2)
      (inter_le_inf K.U s 2 3) (inter_le_inf K.U s 1 3)
    have key := logDeriv_cocycle (Dz z ![s 0, s 1] (inter K.U s) (inter_le_pair K.U s 0 1) (hAff s))
      (Dz z ![s 1, s 2] (inter K.U s) (inter_le_pair K.U s 1 2) (hAff s))
      (Dz z ![s 0, s 2] (inter K.U s) (inter_le_pair K.U s 0 2) (hAff s))
      hcyc ((g.isUnit (s 1) (s 2)).map _) ((g.isUnit (s 2) (s 3)).map _) hcoc
    refine (congrArg (A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0))
      (hAff s)).coeff ?_).trans (map_zero _)
    exact key
  have hnext : (ComplexShape.up ℕ).next 2 = 3 := CochainComplex.next ℕ 2
  let δ : C.cycles 2 := C.cyclesMk x 3 hnext hd
  have hδ : (C.iCycles 2).hom δ = x := C.i_cyclesMk x 3 hnext hd
  refine ⟨δ, fun s => ?_⟩
  change (B.sections s 0).hom ((cechπ B.U P 2 s).hom ((C.iCycles 2).hom δ)).val = coeffAt s
  rw [hδ, π_cechElem]
  exact hv s

/-! ### Step 3: the defect relation -/

/-- A cycle whose inclusion is a boundary has zero homology class. -/
private theorem homologyπ_eq_zero_of_d {S₀ : Type v} [Ring S₀] {ι : Type*} {c : ComplexShape ι}
    (C : HomologicalComplex (ModuleCat.{u} S₀) c) (i j : ι) {y : C.cycles j} {x : C.X i}
    (h : (C.iCycles j).hom y = (C.d i j).hom x) : (C.homologyπ j).hom y = 0 := by
  have hy : y = (C.toCycles i j).hom x := by
    apply (ModuleCat.mono_iff_injective (C.iCycles j)).mp inferInstance
    rw [h]
    exact (ConcreteCategory.congr_hom (C.toCycles_i i j) x).symm
  rw [hy]
  exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ i j) x

/-- A lifted transition unit, typed over the lifted opens of the cover. -/
private def liftedUnit (B : LiftCover A L) {g : Scheme.Modules.UnitCocycle K.U}
    (b : LiftedTransitions L.reduction B.cover (B.lineCocycle g)) (a c : K.ι) :
    Γ(L.Y, B.U a ⊓ B.U c)ˣ :=
  b.unit a c

private theorem cechπ_sub_sub {Y : Scheme.{u}} {ι : Type u} (U : ι → Y.Opens)
    {S₀ : Type v} [Ring S₀] (P : Y.Opensᵒᵖ ⥤ ModuleCat.{u} S₀) {n : ℕ} (t : Fin (n + 1) → ι)
    (x y z : ((cechComplexFunctor U).obj P).X n) :
    (cechπ U P n t).hom (x - y - z) =
      (cechπ U P n t).hom x - (cechπ U P n t).hom y - (cechπ U P n t).hom z := by
  rw [map_sub, map_sub]

private theorem rO_cast_cocycle {U V : K.ι → X.Opens} (hUV : U = V)
    (g : Scheme.Modules.UnitCocycle V) (a c : K.ι) {W : X.Opens} (h : W ≤ U a ⊓ U c)
    (h' : W ≤ V a ⊓ V c) :
    rO h (((congrArg (fun U : K.ι → X.Opens => Scheme.Modules.UnitCocycle U) hUV).mpr g).u a c) =
      rO h' (g.u a c) := by
  subst hUV
  rfl

/-- The chart reduction of a lifted transition unit is the prescribed line cocycle. -/
private theorem reduce_unit (B : LiftCover A L) {g : Scheme.Modules.UnitCocycle K.U}
    (b : LiftedTransitions L.reduction B.cover (B.lineCocycle g)) {n : ℕ} (s : Fin n → K.ι)
    (c i j : Fin n) :
    ((A.chart (s c)).reduce (leOfHom (interπ K.U s c))).hom
        ((B.sections s c).hom (rO (inter_le_inf B.U s i j) (liftedUnit B b (s i) (s j)).val)) =
      rO (inter_le_inf K.U s i j) (g.u (s i) (s j)) := by
  have hb : (L.reduction.app (B.U (s i) ⊓ B.U (s j))).hom (liftedUnit B b (s i) (s j)).val =
      (B.lineCocycle g).u (s i) (s j) := b.reduce (s i) (s j)
  rw [sections_reduce_apply, reduction_rO, hb]
  exact (Scheme.Modules.GlueOfCocycle.rO_rO _ _ _).trans
    (rO_cast_cocycle (funext B.preimage) g (s i) (s j) _ _)

private theorem sections_unit_mul_inv (B : LiftCover A L) {n : ℕ} (s : Fin n → K.ι) (c : Fin n)
    {V : L.Y.Opens} (h : inter B.U s ≤ V) (u : Γ(L.Y, V)ˣ) :
    (B.sections s c).hom (rO h ↑u) * (B.sections s c).hom (rO h ↑(u⁻¹)) = 1 := by
  rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]

private theorem reduce_unit_inv (B : LiftCover A L) {g : Scheme.Modules.UnitCocycle K.U}
    (b : LiftedTransitions L.reduction B.cover (B.lineCocycle g)) {n : ℕ} (s : Fin n → K.ι)
    (c i j : Fin n) :
    ((A.chart (s c)).reduce (leOfHom (interπ K.U s c))).hom
        ((B.sections s c).hom (rO (inter_le_inf B.U s i j) ((liftedUnit B b (s i) (s j))⁻¹).val)) =
      Ring.inverse (rO (inter_le_inf K.U s i j) (g.u (s i) (s j))) := by
  have hG : IsUnit (rO (inter_le_inf K.U s i j) (g.u (s i) (s j))) :=
    (g.isUnit (s i) (s j)).map _
  have hm : ((A.chart (s c)).reduce (leOfHom (interπ K.U s c))).hom
        ((B.sections s c).hom (rO (inter_le_inf B.U s i j) ((liftedUnit B b (s i) (s j))⁻¹).val)) *
      rO (inter_le_inf K.U s i j) (g.u (s i) (s j)) = 1 := by
    rw [← reduce_unit B b s c i j, ← map_mul, mul_comm, sections_unit_mul_inv, map_one]
  calc _ = ((A.chart (s c)).reduce (leOfHom (interπ K.U s c))).hom
          ((B.sections s c).hom
            (rO (inter_le_inf B.U s i j) ((liftedUnit B b (s i) (s j))⁻¹).val)) *
        (rO (inter_le_inf K.U s i j) (g.u (s i) (s j)) *
          Ring.inverse (rO (inter_le_inf K.U s i j) (g.u (s i) (s j)))) := by
        rw [Ring.mul_inverse_cancel _ hG, mul_one]
    _ = _ := by rw [← mul_assoc, hm, one_mul]

private theorem reduce_unit_ratio (B : LiftCover A L) (B' : LiftCover A L')
    {g : Scheme.Modules.UnitCocycle K.U}
    (b : LiftedTransitions L.reduction B.cover (B.lineCocycle g))
    (b' : LiftedTransitions L'.reduction B'.cover (B'.lineCocycle g)) {n : ℕ}
    (s : Fin n → K.ι) (c i j : Fin n) :
    ((A.chart (s c)).reduce (leOfHom (interπ K.U s c))).hom
        ((B'.sections s c).hom (rO (inter_le_inf B'.U s i j) (liftedUnit B' b' (s i) (s j)).val) *
          (B.sections s c).hom
            (rO (inter_le_inf B.U s i j) ((liftedUnit B b (s i) (s j))⁻¹).val) - 1) =
      0 := by
  have hG : IsUnit (rO (inter_le_inf K.U s i j) (g.u (s i) (s j))) :=
    (g.isUnit (s i) (s j)).map _
  rw [map_sub, map_mul, map_one, reduce_unit B' b' s c i j, reduce_unit_inv B b s c i j,
    Ring.mul_inverse_cancel _ hG, sub_self]

/-- The value of the comparison cochain on a double intersection: the second lifted unit
against the transported first lifted unit, minus one. -/
private noncomputable def boundaryVal (B : LiftCover A L) (B' : LiftCover A L')
    {g : Scheme.Modules.UnitCocycle K.U}
    (b : LiftedTransitions L.reduction B.cover (B.lineCocycle g))
    (b' : LiftedTransitions L'.reduction B'.cover (B'.lineCocycle g)) (t : Fin 2 → K.ι) :
    Γ(L'.Y, inter B'.U t) :=
  rO (inter_le_inf B'.U t 0 1) (liftedUnit B' b' (t 0) (t 1)).val *
    (ringTransport B B' t).hom.hom
      (rO (inter_le_inf B.U t 0 1) ((liftedUnit B b (t 0) (t 1))⁻¹).val) - 1

private theorem boundaryVal_mem (B : LiftCover A L) (B' : LiftCover A L')
    {g : Scheme.Modules.UnitCocycle K.U}
    (b : LiftedTransitions L.reduction B.cover (B.lineCocycle g))
    (b' : LiftedTransitions L'.reduction B'.cover (B'.lineCocycle g)) (t : Fin 2 → K.ι) :
    boundaryVal B B' b b' t ∈ idealSections L'.reduction (inter B'.U t) := by
  rw [← reduce_sections_eq_zero_iff B' t 0, boundaryVal, map_sub (B'.sections t 0).hom,
    map_mul (B'.sections t 0).hom, map_one (B'.sections t 0).hom, sections_ringTransport]
  exact reduce_unit_ratio B B' b b' t 0 0 1

private theorem sections_restrict_ringTransport (B : LiftCover A L) (B' : LiftCover A L')
    {n m : ℕ} (s : Fin m → K.ι) (φ : Fin (n + 1) → Fin m) (x : Γ(L.Y, inter B.U (s ∘ φ))) :
    (B'.sections s (φ 0)).hom
        (rO (interMap B'.U s φ).le ((ringTransport B B' (s ∘ φ)).hom.hom x)) =
      (B.sections s (φ 0)).hom (rO (interMap B.U s φ).le x) := by
  rw [← sections_restrict_apply B' s φ 0, sections_ringTransport, sections_restrict_apply B s φ 0]

private theorem boundaryVal_restrict (B : LiftCover A L) (B' : LiftCover A L')
    {g : Scheme.Modules.UnitCocycle K.U}
    (b : LiftedTransitions L.reduction B.cover (B.lineCocycle g))
    (b' : LiftedTransitions L'.reduction B'.cover (B'.lineCocycle g)) (s : Fin 3 → K.ι)
    (φ : Fin 2 → Fin 3) :
    (B'.sections s (φ 0)).hom (rO (interMap B'.U s φ).le (boundaryVal B B' b b' (s ∘ φ))) =
      (B'.sections s (φ 0)).hom
          (rO (inter_le_inf B'.U s (φ 0) (φ 1)) (liftedUnit B' b' (s (φ 0)) (s (φ 1))).val) *
        (B.sections s (φ 0)).hom
          (rO (inter_le_inf B.U s (φ 0) (φ 1)) ((liftedUnit B b (s (φ 0)) (s
            (φ 1)))⁻¹).val) - 1 := by
  rw [boundaryVal, map_sub (rO (interMap B'.U s φ).le), map_mul (rO (interMap B'.U s φ).le),
    map_one (rO (interMap B'.U s φ).le), map_sub (B'.sections s (φ 0)).hom,
    map_mul (B'.sections s (φ 0)).hom, map_one (B'.sections s (φ 0)).hom,
    sections_restrict_ringTransport, Scheme.Modules.GlueOfCocycle.rO_rO,
    Scheme.Modules.GlueOfCocycle.rO_rO]
  rfl

/-- The transition change of a twist on one element of the second chart. -/
private theorem transition_twist_apply {e e' : A.Transitions}
    {z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1}
    (htwist : e.ChangesBy e' z)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    (s : Fin 3 → K.ι) (x : A.ring (s 1) (leOfHom (interπ K.U s 1))) :
    letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U s)
    (e.app (s 0) (s 1) (inter K.U s) (leOfHom (interπ K.U s 0))
        (leOfHom (interπ K.U s 1))).hom.hom x =
      (e'.app (s 0) (s 1) (inter K.U s) (leOfHom (interπ K.U s 0))
          (leOfHom (interπ K.U s 1))).hom.hom x -
        (A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) (hAff s)).coeff
          (Dz z (fun a => s a.castSucc) (inter K.U s) (inter_le_tail K.U s) (hAff s)
            (((A.chart (s 1)).reduce (leOfHom (interπ K.U s 1))).hom x)) := by
  have H := htwist (fun a => s a.castSucc) (inter K.U s) (inter_le_tail K.U s) (hAff s)
    (leOfHom (interπ K.U s 0)) (leOfHom (interπ K.U s 1)) x
  dsimp only at H
  exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp H).symm

/-- The face of the comparison cochain that changes chart picks up the derivation term. -/
private theorem twist_face
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {e e' : A.Transitions}
    {z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1}
    (htwist : e.ChangesBy e' z) (B : LiftCover A L) (B' : LiftCover A L')
    (hB : B.Realizes e) (hB' : B'.Realizes e') {g : Scheme.Modules.UnitCocycle K.U}
    (b : LiftedTransitions L.reduction B.cover (B.lineCocycle g))
    (b' : LiftedTransitions L'.reduction B'.cover (B'.lineCocycle g)) (s : Fin 3 → K.ι)
    (y : Γ(L'.Y, inter B'.U s)) (hy : y ∈ idealSections L'.reduction (inter B'.U s))
    (hy1 : (B'.sections s 1).hom y =
      (B'.sections s 1).hom (rO (inter_le_inf B'.U s 1 2) (liftedUnit B' b' (s 1) (s 2)).val) *
        (B.sections s 1).hom
          (rO (inter_le_inf B.U s 1 2) ((liftedUnit B b (s 1) (s 2))⁻¹).val) - 1) :
    letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U s)
    (B'.sections s 0).hom y =
      ((B'.sections s 0).hom (rO (inter_le_inf B'.U s 1 2) (liftedUnit B' b' (s 1) (s 2)).val) -
        (A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) (hAff s)).coeff
          (Dz z (fun a => s a.castSucc) (inter K.U s) (inter_le_tail K.U s) (hAff s)
            (rO (inter_le_inf K.U s 1 2) (g.u (s 1) (s 2))))) *
        (B.sections s 0).hom
          (rO (inter_le_inf B.U s 1 2) ((liftedUnit B b (s 1) (s 2))⁻¹).val) - 1 := by
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U s)
  have h1 : (e'.app (s 0) (s 1) (inter K.U s) (leOfHom (interπ K.U s 0))
      (leOfHom (interπ K.U s 1))).hom.hom ((B'.sections s 1).hom y) = (B'.sections s 0).hom y :=
    ConcreteCategory.congr_hom (hB' s 0 1) y
  have hred : ((A.chart (s 1)).reduce (leOfHom (interπ K.U s 1))).hom
      ((B'.sections s 1).hom y) = 0 :=
    (reduce_sections_eq_zero_iff B' s 1 y).mpr hy
  have h2 : (e'.app (s 0) (s 1) (inter K.U s) (leOfHom (interπ K.U s 0))
      (leOfHom (interπ K.U s 1))).hom.hom ((B'.sections s 1).hom y) =
      (e.app (s 0) (s 1) (inter K.U s) (leOfHom (interπ K.U s 0))
        (leOfHom (interπ K.U s 1))).hom.hom ((B'.sections s 1).hom y) :=
    transition_agree htwist ![s 0, s 1] (inter K.U s) (inter_le_pair K.U s 0 1) (hAff s)
      (leOfHom (interπ K.U s 0)) (leOfHom (interπ K.U s 1)) _ hred
  have h3 : (e.app (s 0) (s 1) (inter K.U s) (leOfHom (interπ K.U s 0))
      (leOfHom (interπ K.U s 1))).hom.hom
        ((B.sections s 1).hom (rO (inter_le_inf B.U s 1 2) ((liftedUnit B b (s 1) (s 2))⁻¹).val)) =
      (B.sections s 0).hom (rO (inter_le_inf B.U s 1 2) ((liftedUnit B b (s 1) (s 2))⁻¹).val) :=
    ConcreteCategory.congr_hom (hB s 0 1) _
  have h4 := transition_twist_apply htwist hAff s
    ((B'.sections s 1).hom (rO (inter_le_inf B'.U s 1 2) (liftedUnit B' b' (s 1) (s 2)).val))
  have h5 : (e'.app (s 0) (s 1) (inter K.U s) (leOfHom (interπ K.U s 0))
      (leOfHom (interπ K.U s 1))).hom.hom
        ((B'.sections s 1).hom (rO (inter_le_inf B'.U s 1 2) (liftedUnit B' b' (s 1) (s 2)).val)) =
      (B'.sections s 0).hom (rO (inter_le_inf B'.U s 1 2) (liftedUnit B' b' (s 1) (s 2)).val) :=
    ConcreteCategory.congr_hom (hB' s 0 1) _
  rw [← h1, h2, hy1,
    map_sub (e.app (s 0) (s 1) (inter K.U s) (leOfHom (interπ K.U s 0))
      (leOfHom (interπ K.U s 1))).hom.hom,
    map_mul (e.app (s 0) (s 1) (inter K.U s) (leOfHom (interπ K.U s 0))
      (leOfHom (interπ K.U s 1))).hom.hom,
    map_one (e.app (s 0) (s 1) (inter K.U s) (leOfHom (interπ K.U s 0))
      (leOfHom (interπ K.U s 1))).hom.hom,
    h3, h4, h5, reduce_unit B' b' s 1 1 2]

private theorem coeff_reduce_smul {U W : X.Opens} {C : AbelianDeformGluing.ChartLift f π U}
    {hW : W ≤ U} (a : AbelianDeformGluing.IdealSections C hW)
    (t : Γ(C.lift.Y, C.liftOpen ⟨W, hW⟩)) :
    letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) W
    ∀ v : Γ(X, W) ⊗[R'] RingHom.ker π, a.coeff ((C.reduce hW).hom t • v) = t * a.coeff v := by
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) W
  let := sectionAlg C.lift.g (C.liftOpen ⟨W, hW⟩)
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul x i =>
    obtain ⟨y, rfl⟩ := a.surj x
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← map_mul, a.coeff_tmul, a.coeff_tmul,
      mul_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, mul_add, hx, hy]

/-- Two chart sections that reduce to zero multiply to zero. -/
private theorem mul_eq_zero_of_reduce {U W : X.Opens} {C : AbelianDeformGluing.ChartLift f π U}
    {hW : W ≤ U} (a : AbelianDeformGluing.IdealSections C hW)
    {x y : Γ(C.lift.Y, C.liftOpen ⟨W, hW⟩)} (hx : (C.reduce hW).hom x = 0)
    (hy : (C.reduce hW).hom y = 0) : x * y = 0 := by
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) W
  have hm : y ∈ Set.range a.coeff := by
    rw [a.range_eq_ker]
    exact RingHom.mem_ker.mpr hy
  obtain ⟨v, rfl⟩ := hm
  rw [← coeff_reduce_smul a x v, hx, zero_smul, map_zero]

private theorem coeff_logDerivativeCoeff
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    (z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1)
    (B : LiftCover A L) {g : Scheme.Modules.UnitCocycle K.U}
    (b : LiftedTransitions L.reduction B.cover (B.lineCocycle g)) (s : Fin 3 → K.ι) :
    letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U s)
    (A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) (hAff s)).coeff
        (logDerivativeCoeff hAff z g s) =
      (B.sections s 0).hom (rO (inter_le_inf B.U s 1 2) ((liftedUnit B b (s 1) (s 2))⁻¹).val) *
        (A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) (hAff s)).coeff
          (Dz z (fun a => s a.castSucc) (inter K.U s) (inter_le_tail K.U s) (hAff s)
            (rO (inter_le_inf K.U s 1 2) (g.u (s 1) (s 2)))) := by
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U s)
  unfold logDerivativeCoeff
  rw [← reduce_unit_inv B b s 0 1 2, coeff_reduce_smul]

/-- The defect of the lifted units read in the chart of the first index. -/
private theorem sections_defect (B : LiftCover A L) {g : Scheme.Modules.UnitCocycle K.U}
    {b : LiftedTransitions L.reduction B.cover (B.lineCocycle g)}
    {w : (idealCech L.reduction B.cover).cycles 2} (hw : b.RepresentsDefect w)
    (s : Fin 3 → K.ι) :
    (B.sections s 0).hom ((cechπ B.U (idealPresheaf L.reduction) 2 s).hom
        (((idealCech L.reduction B.cover).iCycles 2).hom w)).val =
      (B.sections s 0).hom (rO (inter_le_inf B.U s 0 1) (liftedUnit B b (s 0) (s 1)).val) *
          (B.sections s 0).hom (rO (inter_le_inf B.U s 1 2) (liftedUnit B b (s 1) (s 2)).val) *
        (B.sections s 0).hom
          (rO (inter_le_inf B.U s 0 2) ((liftedUnit B b (s 0) (s 2))⁻¹).val) - 1 := by
  have h : ((cechπ B.U (idealPresheaf L.reduction) 2 s).hom
      (((idealCech L.reduction B.cover).iCycles 2).hom w)).val =
      AbelianDeformLine.unitDefect
        (Units.map (rO (inter_le_inf B.U s 0 1)).toMonoidHom (liftedUnit B b (s 0) (s 1)))
        (Units.map (rO (inter_le_inf B.U s 1 2)).toMonoidHom (liftedUnit B b (s 1) (s 2)))
        (Units.map (rO (inter_le_inf B.U s 0 2)).toMonoidHom (liftedUnit B b (s 0) (s 2))) := hw s
  rw [h, AbelianDeformLine.unitDefect, map_sub (B.sections s 0).hom,
    map_one (B.sections s 0).hom, Units.val_mul, Units.val_mul, map_mul (B.sections s 0).hom,
    map_mul (B.sections s 0).hom]
  rfl

/-- The defect relation in a chart ring whose reduction kernel squares to zero. -/
private theorem defect_change {S T : Type*} [CommRing S] [CommRing T] (ρ : S →+* T)
    (hsq : ∀ x y : S, ρ x = 0 → ρ y = 0 → x * y = 0)
    (a a' b b' c' v₁ v₂ v₃ v₃' k : S) (ha : a * a' = 1) (hb : b * b' = 1) (hv : v₃ * v₃' = 1)
    (r₁ : ρ (v₁ * a' - 1) = 0) (r₂ : ρ (v₂ * b' - 1) = 0) (r₃ : ρ (v₃ * c' - 1) = 0)
    (r₀ : ρ (a * b * c' - 1) = 0) :
    v₁ * v₂ * v₃' - 1 - (a * b * c' - 1) - b' * k =
      (v₂ - k) * b' - 1 - (v₃ * c' - 1) + (v₁ * a' - 1) := by
  have h12 := hsq _ _ r₁ r₂
  have h13 := hsq _ _ r₁ r₃
  have h23 := hsq _ _ r₂ r₃
  have h33 := hsq _ _ r₃ r₃
  have h1w := hsq _ _ r₁ r₀
  have h2w := hsq _ _ r₂ r₀
  have h3w := hsq _ _ r₃ r₀
  generalize he₁ : v₁ * a' - 1 = e₁ at h12 h13 h1w ⊢
  generalize he₂ : v₂ * b' - 1 = e₂ at h12 h23 h2w
  generalize he₃ : v₃ * c' - 1 = e₃ at h13 h23 h33 h3w ⊢
  generalize hw : a * b * c' - 1 = w at h1w h2w h3w ⊢
  have hv₁ : v₁ = (1 + e₁) * a := by linear_combination (-v₁) * ha + a * he₁
  have hv₂ : v₂ = (1 + e₂) * b := by linear_combination (-v₂) * hb + b * he₂
  have hv₃' : v₃' = c' * (1 - e₃) := by
    linear_combination v₃' * h33 - v₃' * (1 - e₃) * he₃ + c' * (1 - e₃) * hv
  rw [hv₁, hv₂, hv₃']
  linear_combination (1 + e₁) * (1 + e₂) * (1 - e₃) * hw - (1 + e₂) * hb +
    (1 - e₃) * (1 + w) * h12 - (1 + w) * h13 - (1 + w) * h23 + h1w + h2w - h3w

/-- Step 3: for a comparison preserving the ideal sections and a logarithmic-derivative cycle,
the two defect classes differ by the class of that cycle. -/
private theorem line_defect_twist_homology_of_iso
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {e e' : A.Transitions}
    {z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1}
    (htwist : e.ChangesBy e' z) {B : LiftCover A L} {B' : LiftCover A L'}
    (hB : B.Realizes e) (hB' : B'.Realizes e') {g : Scheme.Modules.UnitCocycle K.U}
    {b : LiftedTransitions L.reduction B.cover (B.lineCocycle g)}
    {b' : LiftedTransitions L'.reduction B'.cover (B'.lineCocycle g)}
    {w : (idealCech L.reduction B.cover).cycles 2}
    {w' : (idealCech L'.reduction B'.cover).cycles 2}
    (hw : b.RepresentsDefect w) (hw' : b'.RepresentsDefect w')
    (F : idealCech L.reduction B.cover ≅ idealCech L'.reduction B'.cover)
    (hF : B.PreservesIdealSections B' F.hom)
    (δ : (idealCech L'.reduction B'.cover).cycles 2)
    (hδ : B'.RepresentsLogDerivative (fun s => hAff s) g z δ) :
    let C := idealCech L.reduction B.cover
    let C' := idealCech L'.reduction B'.cover
    (C'.homologyπ 2).hom w' =
      (HomologicalComplex.homologyMap (K := C) (L := C') F.hom 2).hom ((C.homologyπ 2).hom w) +
        (C'.homologyπ 2).hom δ := by
  intro C C'
  let P := idealPresheaf L.reduction
  let P' := idealPresheaf L'.reduction
  let cv : ∀ t : Fin 2 → K.ι, P'.obj (op (inter B'.U t)) := fun t =>
    ⟨boundaryVal B B' b b' t, boundaryVal_mem B B' b b' t⟩
  let c : C'.X 1 := cechElem B'.U P' cv
  have hFw : (C'.iCycles 2).hom ((HomologicalComplex.cyclesMap F.hom 2).hom w) =
      (F.hom.f 2).hom ((C.iCycles 2).hom w) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i F.hom 2) w
  have hbd : (C'.iCycles 2).hom (w' - (HomologicalComplex.cyclesMap F.hom 2).hom w - δ) =
      (C'.d 1 2).hom c := by
    rw [map_sub, map_sub, hFw]
    apply cech_ext B'.U P'
    intro s
    change (cechπ B'.U P' 2 s).hom ((C'.iCycles 2).hom w' -
        (F.hom.f 2).hom ((C.iCycles 2).hom w) - (C'.iCycles 2).hom δ) =
      (cechπ B'.U P' (1 + 1) s).hom ((((cechComplexFunctor B'.U).obj P').d 1 (1 + 1)).hom c)
    refine (cechπ_sub_sub B'.U P' s _ _ _).trans ?_
    rw [cech_d_apply]
    simp only [π_cechElem]
    apply Subtype.ext
    apply sections_injective B' s 0
    let Ψ : P'.obj (op (inter B'.U s)) →+ A.ring (s 0) (leOfHom (interπ K.U s 0)) :=
      { toFun := fun y => (B'.sections s 0).hom y.val
        map_zero' := map_zero _
        map_add' := fun y y' => map_add _ y.val y'.val }
    change Ψ _ = Ψ _
    rw [map_sum, map_sub, map_sub]
    simp only [map_zsmul]
    rw [sum_fin_three_signs]
    have hw's := sections_defect B' hw' s
    have hFs := (hF 2 s ((C.iCycles 2).hom w)).trans (sections_defect B hw s)
    have hδs := (hδ s).trans (coeff_logDerivativeCoeff hAff z B b s)
    have hf0 := twist_face hAff htwist B B' hB hB' b b' s _
      ((P'.map (interMap B'.U s (Fin.succAbove 0)).op).hom (cv (s ∘ Fin.succAbove 0))).property
      (boundaryVal_restrict B B' b b' s (Fin.succAbove 0))
    have hf1 : (B'.sections s 0).hom (rO (interMap B'.U s (Fin.succAbove 1)).le
        (boundaryVal B B' b b' (s ∘ Fin.succAbove 1))) =
        (B'.sections s 0).hom (rO (inter_le_inf B'.U s 0 2) (liftedUnit B' b' (s 0) (s 2)).val) *
          (B.sections s 0).hom
            (rO (inter_le_inf B.U s 0 2) ((liftedUnit B b (s 0) (s 2))⁻¹).val) - 1 :=
      boundaryVal_restrict B B' b b' s (Fin.succAbove 1)
    have hf2 : (B'.sections s 0).hom (rO (interMap B'.U s (Fin.succAbove 2)).le
        (boundaryVal B B' b b' (s ∘ Fin.succAbove 2))) =
        (B'.sections s 0).hom (rO (inter_le_inf B'.U s 0 1) (liftedUnit B' b' (s 0) (s 1)).val) *
          (B.sections s 0).hom
            (rO (inter_le_inf B.U s 0 1) ((liftedUnit B b (s 0) (s 1))⁻¹).val) - 1 :=
      boundaryVal_restrict B B' b b' s (Fin.succAbove 2)
    change (B'.sections s 0).hom ((cechπ B'.U P' 2 s).hom ((C'.iCycles 2).hom w')).val -
        (B'.sections s 0).hom
          ((cechπ B'.U P' 2 s).hom ((F.hom.f 2).hom ((C.iCycles 2).hom w))).val -
        (B'.sections s 0).hom ((cechπ B'.U P' 2 s).hom ((C'.iCycles 2).hom δ)).val =
      (B'.sections s 0).hom ((P'.map (interMap B'.U s (Fin.succAbove 0)).op).hom
          (cv (s ∘ Fin.succAbove 0))).val -
        (B'.sections s 0).hom
          (rO (interMap B'.U s (Fin.succAbove 1)).le
            (boundaryVal B B' b b' (s ∘ Fin.succAbove 1))) +
        (B'.sections s 0).hom
          (rO (interMap B'.U s (Fin.succAbove 2)).le
            (boundaryVal B B' b b' (s ∘ Fin.succAbove 2)))
    rw [hw's, hFs, hδs, hf0, hf1, hf2]
    have hsq : ∀ x y : A.ring (s 0) (leOfHom (interπ K.U s 0)),
        ((A.chart (s 0)).reduce (leOfHom (interπ K.U s 0))).hom x = 0 →
        ((A.chart (s 0)).reduce (leOfHom (interπ K.U s 0))).hom y = 0 → x * y = 0 :=
      fun _ _ hx hy => mul_eq_zero_of_reduce
        (A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) (hAff s)) hx hy
    have r₀ := (reduce_sections_eq_zero_iff B s 0 _).mpr
      ((cechπ B.U P 2 s).hom ((C.iCycles 2).hom w)).property
    rw [sections_defect B hw s] at r₀
    exact defect_change _ hsq _ _ _ _ _ _ _ _ _ _
      (sections_unit_mul_inv B s 0 (inter_le_inf B.U s 0 1) (liftedUnit B b (s 0) (s 1)))
      (sections_unit_mul_inv B s 0 (inter_le_inf B.U s 1 2) (liftedUnit B b (s 1) (s 2)))
      (sections_unit_mul_inv B' s 0 (inter_le_inf B'.U s 0 2) (liftedUnit B' b' (s 0) (s 2)))
      (reduce_unit_ratio B B' b b' s 0 0 1) (reduce_unit_ratio B B' b b' s 0 1 2)
      (reduce_unit_ratio B B' b b' s 0 0 2) r₀
  have hzero := homologyπ_eq_zero_of_d C' 1 2 hbd
  have hnat : (HomologicalComplex.homologyMap F.hom 2).hom ((C.homologyπ 2).hom w) =
      (C'.homologyπ 2).hom ((HomologicalComplex.cyclesMap F.hom 2).hom w) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality F.hom 2) w
  rw [hnat]
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at hzero
  exact hzero

end Transport

theorem line_lift_obstruction_twist_aux
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    {K : X.OrderedAffineCover} (A : LiftAtlas π f K)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    (e e' : A.Transitions)
    (z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1)
    (htwist : e.ChangesBy e' z)
    {L L' : MarkedSmoothLift f π} (B : LiftCover A L) (B' : LiftCover A L')
    (hB : B.Realizes e) (hB' : B'.Realizes e')
    (g : Scheme.Modules.UnitCocycle K.U)
    (b : LiftedTransitions L.reduction B.cover (B.lineCocycle g))
    (b' : LiftedTransitions L'.reduction B'.cover (B'.lineCocycle g))
    (w : (idealCech L.reduction B.cover).cycles 2)
    (w' : (idealCech L'.reduction B'.cover).cycles 2)
    (hw : b.RepresentsDefect w) (hw' : b'.RepresentsDefect w') :
    let C := idealCech L.reduction B.cover
    let C' := idealCech L'.reduction B'.cover
    ∃ (F : C ≅ C') (δ : C'.cycles 2),
      B.PreservesIdealSections B' F.hom ∧
      B'.RepresentsLogDerivative (fun s => hAff s) g z δ ∧
      (C'.homologyπ 2).hom w' =
        (HomologicalComplex.homologyMap (K := C) (L := C') F.hom 2).hom ((C.homologyπ 2).hom w) +
          (C'.homologyπ 2).hom δ := by
  intro C C'
  obtain ⟨F, hF⟩ := idealCech_iso_of_changesBy hAff htwist B B' hB hB'
  obtain ⟨δ, hδ⟩ := exists_logDerivative_cycle hAff z B' hB' g
  exact ⟨F, δ, hF, hδ,
    line_defect_twist_homology_of_iso hAff htwist hB hB' hw hw' F hF δ hδ⟩

#print axioms line_lift_obstruction_twist_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformLineTwist
