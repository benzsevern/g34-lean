module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyRefinementSteps
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyRefinement
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Sum.Order
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCupProofs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.Cech.VanishingAboveCardinality
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination

/-! Proof targets for affine refinement and the abelian Čech coordinates. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.CartesianMonoidalCategory (fst snd lift toUnit)
open Stacks.CategoryTheory.CechComplex (π)
open scoped MonoidalCategory CategoryTheory.MonObj DirectSum TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "H[" A ";" K ";" n "]" =>
  HomologicalComplex.homology (C := ModuleCat k) (structureCech A K) n

theorem structureCech_affineRefinement_bijective_aux (X : Over B) [IsSeparated X.hom]
    {K L : X.left.OrderedAffineCover} (R : CechPullback (𝟙 X) K L) (n : ℕ) (hn : 0 < n) :
    Function.Bijective (R.onH n) := by
  let M : X.left.OrderedAffineCover :=
    { «ι» := K.ι ⊕ L.ι
      instLinearOrder := inferInstanceAs (LinearOrder (K.ι ⊕ₗ L.ι))
      U := Sum.elim K.U L.U
      isAffineOpen := Sum.rec K.isAffineOpen L.isAffineOpen
      iSup_eq_top := by
        apply top_unique
        rw [← K.iSup_eq_top]
        exact iSup_le fun i => le_iSup (Sum.elim K.U L.U) (Sum.inl i) }
  let inclK : CechPullback (𝟙 X) M K :=
    cechPullbackOfCharts (𝟙 X) M K Sum.inl fun i => by
      change K.U i ≤ (𝟙 X.left) ⁻¹ᵁ K.U i
      rw [Scheme.Hom.id_preimage]
  let inclL : CechPullback (𝟙 X) M L :=
    cechPullbackOfCharts (𝟙 X) M L Sum.inr fun i => by
      change L.U i ≤ (𝟙 X.left) ⁻¹ᵁ L.U i
      rw [Scheme.Hom.id_preimage]
  let retract : CechPullback (𝟙 X) K M :=
    cechPullbackOfCharts (𝟙 X) K M (Sum.elim id R.chart) fun i => by
      cases i with
      | inl i =>
        change K.U i ≤ (𝟙 X.left) ⁻¹ᵁ K.U i
        rw [Scheme.Hom.id_preimage]
      | inr i => exact R.mapsTo i
  let identity : CechPullback (𝟙 X) K K :=
    { chart := id
      mapsTo := fun i => by
        change K.U i ≤ (𝟙 X.left) ⁻¹ᵁ K.U i
        rw [Scheme.Hom.id_preimage]
      tupleMapsTo := fun m s => by
        change _ ≤ (𝟙 X.left) ⁻¹ᵁ _
        rw [Scheme.Hom.id_preimage]
        exact le_rfl
      cochain := 𝟙 _
      component_apply := fun m s z => by
        have hid : ∀ (V : X.left.Opens) (e : V ≤ (𝟙 X.left) ⁻¹ᵁ V) (a : Γ(X.left, V)),
            (Scheme.Hom.appLE (𝟙 X.left) V V e).hom a = a := by
          intro V e a
          have h1 : (homOfLE e).op = 𝟙 (Opposite.op V) := Subsingleton.elim _ _
          change (X.left.presheaf.map (homOfLE e).op).hom a = a
          rw [h1]
          erw [CategoryTheory.Functor.map_id]
          rfl
        rw [HomologicalComplex.id_f]
        exact (hid _ _ _).symm }
  have idComp : identity.cochain = retract.cochain ≫ inclK.cochain :=
    cechPullback_comp_of_chart retract inclK identity (Category.id_comp _).symm rfl
  have refineComp : R.cochain = retract.cochain ≫ inclL.cochain :=
    cechPullback_comp_of_chart retract inclL R (Category.id_comp _).symm rfl
  have inclK_bij := structureCech_affineSubcover_bijective X inclK Sum.inl_injective
    (fun _ => rfl) n hn
  have inclL_bij := structureCech_affineSubcover_bijective X inclL Sum.inr_injective
    (fun _ => rfl) n hn
  have retract_bij : Function.Bijective (retract.onH n) := by
    apply Function.Bijective.of_comp_left (f := inclK.onH n) _ inclK_bij.1
    have h := congrArg (fun f => HomologicalComplex.homologyMap f n) idComp
    rw [HomologicalComplex.homologyMap_comp, show identity.cochain = 𝟙 _ from rfl,
      HomologicalComplex.homologyMap_id] at h
    have he : (inclK.onH n : H[X; M; n] → H[X; K; n]) ∘ retract.onH n = id :=
      funext fun x => (ConcreteCategory.congr_hom h x).symm
    rw [he]
    exact Function.bijective_id
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n) refineComp
  rw [HomologicalComplex.homologyMap_comp] at h
  have he : (R.onH n : H[X; K; n] → H[X; L; n]) = inclL.onH n ∘ retract.onH n :=
    funext fun x => ConcreteCategory.congr_hom h x
  rw [he]
  exact inclL_bij.comp retract_bij

theorem structureCech_pullback_chartIndependent_aux {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) (n : ℕ) : F.onH n = G.onH n := by
  have h : Homotopy F.cochain G.cochain :=
    { hom := structureCech_chartPrism F G
      zero := fun i j hij => by
        rw [structureCech_chartPrism, dite_eq_right (show ¬(j + 1 = i) from hij)]
      comm := structureCech_chartPrism_comm F G }
  exact congrArg ModuleCat.Hom.hom (h.homologyMap_eq n)

/-- Čech pullbacks compose on cohomology: any chart pullback along a composite acts as
the composite of the two pullback maps.
Source: The Stacks Project (2026), §20.15, Lemma 20.15.1, Tag 01FD (checked against
source; Čech pullback and the refinement discussion). -/
theorem cechPullback_onH_comp {X Y Z : Over B} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    {M : Z.left.OrderedAffineCover}
    (F : CechPullback f K L) (G : CechPullback g L M) (T : CechPullback h K M)
    (hh : h = g ≫ f) (n : ℕ) (x : H[X; K; n]) :
    T.onH n x = G.onH n (F.onH n x) := by
  subst h
  let H := cechPullback_comp F G
  rw [structureCech_pullback_chartIndependent_aux T H n]
  exact cechPullback_onH_comp_of_chart F G H rfl n x

#print axioms cechPullback_onH_comp

private theorem cup_degreeOne_unit (A : Over B) {K : A.left.OrderedAffineCover}
    (C : CechCup A K) (x : H[A; K; 1]) :
    C.cup 0 1 ((AbelianDeformCohomologyCupProofs.structureZeroClass A K).hom (1 : Γ(A.left, ⊤))) x = x ∧
      C.cup 1 0 x ((AbelianDeformCohomologyCupProofs.structureZeroClass A K).hom (1 : Γ(A.left, ⊤))) = x := by
  let S := structureCech A K
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (S.homologyπ 1)).mp inferInstance x
  let e := (structureZeroCycles A K).hom (1 : Γ(A.left, ⊤))
  have hunit {s : Fin 2 → K.ι} (r : Fin 1 → Fin 2) :
      restrictedValue (X := A) (K := K) s r ((S.iCycles 0).hom e) = 1 := by
    change restrictTuple (X := A) (K := K) s r
      ((π K.U (structureSections A) 0 (s ∘ r)).hom ((S.iCycles 0).hom e)) = 1
    have he := structureZeroCycles_π A K (1 : Γ(A.left, ⊤)) (s ∘ r)
    exact (congrArg (restrictTuple (X := A) (K := K) s r) he).trans
      ((congrArg (restrictTuple (X := A) (K := K) s r) (map_one _)).trans (map_one _))
  change C.cup 0 1 ((S.homologyπ 0).hom e) ((S.homologyπ 1).hom z) =
      (S.homologyπ 1).hom z ∧
    C.cup 1 0 ((S.homologyπ 1).hom z) ((S.homologyπ 0).hom e) = (S.homologyπ 1).hom z
  constructor
  · rw [cup_on_representatives]
    apply congrArg (S.homologyπ 1).hom
    apply (ModuleCat.mono_iff_injective (S.iCycles 1)).mp inferInstance
    change (S.iCycles 1).hom (cycleCup (X := A) (K := K) e z) = (S.iCycles 1).hom z
    refine (cycleCup_val (X := A) (K := K) e z).trans ?_
    apply cochain_ext (X := A) (K := K)
    intro s
    refine (cochainCup_apply (X := A) (K := K) (a := 0) (b := 1) _ _ s).trans ?_
    rw [hunit, one_mul]
    change restrictedValue (X := A) (K := K) s (fun i : Fin 2 => Fin.natAdd 0 i)
      ((S.iCycles 1).hom z) = _
    rw [show (fun i : Fin 2 => Fin.natAdd 0 i) = id by decide, restrictedValue_id]
  · rw [cup_on_representatives]
    apply congrArg (S.homologyπ 1).hom
    apply (ModuleCat.mono_iff_injective (S.iCycles 1)).mp inferInstance
    change (S.iCycles 1).hom (cycleCup (X := A) (K := K) z e) = (S.iCycles 1).hom z
    refine (cycleCup_val (X := A) (K := K) z e).trans ?_
    apply cochain_ext (X := A) (K := K)
    intro s
    refine (cochainCup_apply (X := A) (K := K) (a := 1) (b := 0) _ _ s).trans ?_
    rw [hunit, mul_one]
    change restrictedValue (X := A) (K := K) s
      (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right 1 0))) ((S.iCycles 1).hom z) = _
    rw [show Fin.castLE (Nat.succ_le_succ (Nat.le_add_right 1 0)) = (id : Fin 2 → Fin 2)
      by decide, restrictedValue_id]

private theorem structureZeroClass_scalar_surjective (A : Over B) [Smooth A.hom]
    [IsProper A.hom] [GeometricallyIntegral A.hom] (K : A.left.OrderedAffineCover) :
    Function.Surjective (fun t : k =>
      t • (AbelianDeformCohomologyCupProofs.structureZeroClass A K).hom (1 : Γ(A.left, ⊤))) := by
  letI : GeometricallyConnected A.hom := by
    constructor
    intro F _ y W f g h
    letI : IrreducibleSpace W :=
      GeometricallyIrreducible.geometrically_irreducibleSpace (f := A.hom) y f g h
    infer_instance
  have htop := bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
    A.hom ⊤
  intro z
  obtain ⟨w, rfl⟩ := (structureZeroClass_bijective A K).surjective z
  obtain ⟨v, hv⟩ := htop.surjective w
  let e := Scheme.ΓSpecIso (CommRingCat.of k)
  have he : e.inv.hom (e.hom.hom v) = v := by
    change (e.hom ≫ e.inv).hom v = v
    rw [Iso.hom_inv_id, CommRingCat.id_apply]
  refine ⟨e.hom.hom v, ((AbelianDeformCohomologyCupProofs.structureZeroClass A K).hom.map_smul
    (e.hom.hom v) (1 : Γ(A.left, ⊤))).symm.trans ?_⟩
  apply congrArg (AbelianDeformCohomologyCupProofs.structureZeroClass A K).hom
  letI := Scheme.TwoAffineOpenCover.algebraOfHom A.hom (⊤ : A.left.Opens)
  change e.hom.hom v • (1 : Γ(A.left, ⊤)) = w
  rw [Algebra.smul_def, mul_one, Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom, he]
  have hApp : A.hom.appLE ⊤ ⊤ le_top = A.hom.appTop :=
    Scheme.Hom.appLE_eq_app A.hom (U := ⊤)
  exact (congrArg (fun f : Γ(B, ⊤) ⟶ Γ(A.left, ⊤) => f.hom v) hApp).trans hv

private theorem cechPullback_unitSection_zero {A : Over B} [GrpObj A]
    {K L : A.left.OrderedAffineCover}
    (F : CechPullback (toUnit A ≫ η[A]) K L) (n : ℕ) (x : H[A; K; n + 1]) :
    F.onH (n + 1) x = 0 := by
  let U : Over B := 𝟙_ (Over B)
  haveI : IsAffine U.left := inferInstanceAs (IsAffine B)
  haveI : IsSeparated U.hom := inferInstanceAs (IsSeparated (𝟙 B))
  let J := Scheme.OrderedAffineCover.ofAffine U.left
  let b : B := Classical.choice inferInstance
  obtain ⟨i, hi⟩ := orderedAffineCover_chart_at K (η[A].left b)
  let E : CechPullback η[A] K J := cechPullbackOfCharts η[A] K J (fun _ => i) fun _ z _ => by
    change η[A].left z ∈ K.U i
    rw [show z = b from Subsingleton.elim (α := B) z b]
    exact hi
  let G : CechPullback (toUnit A) J L :=
    cechPullbackOfCharts (toUnit A) J L (fun _ => PUnit.unit) fun _ => by
      rw [Scheme.OrderedAffineCover.ofAffine_U]
      exact le_top
  have hzero : IsZero (H[U; J; n + 1]) :=
    ((structureCech U J).exactAt_iff_isZero_homology (n + 1)).mp
      (structureCech_affine_exactAt U J.toCoverOf (isAffineOpen_top U.left) n)
  have hE : HomologicalComplex.homologyMap E.cochain (n + 1) = 0 := hzero.eq_of_tgt _ _
  have hx : E.onH (n + 1) x = 0 := by
    change (HomologicalComplex.homologyMap E.cochain (n + 1)).hom x = 0
    rw [hE]
    rfl
  rw [cechPullback_onH_comp E G F rfl, hx, map_zero]

set_option maxHeartbeats 400000 in
theorem abelian_Cech_addition_degreeOne_aux
    [CharZero k] (A : Over B) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P) :
    ∀ x : H[A; K; 1], m.onH 1 x = D.first.onH 1 x + D.second.onH 1 x := by
  classical
  have hscalar := structureZeroClass_scalar_surjective A K
  have hl (y : H[A; K; 1]) :
      D.equiv 1 (DirectSum.lof k _ _ ⟨(1, 0), rfl⟩
        (y ⊗ₜ[k] (AbelianDeformCohomologyCupProofs.structureZeroClass A K).hom (1 : Γ(A.left, ⊤)))) = D.first.onH 1 y := by
    rw [D.on_tensor]
    change D.productCup.cup 1 0 (D.first.onH 1 y)
      (D.second.onH 0 ((AbelianDeformCohomologyCupProofs.structureZeroClass A K).hom (1 : Γ(A.left, ⊤)))) = _
    rw [structureZeroClass_pullback, map_one]
    exact (cup_degreeOne_unit (A ⊗ A) D.productCup (D.first.onH 1 y)).2
  have hr (y : H[A; K; 1]) :
      D.equiv 1 (DirectSum.lof k _ _ ⟨(0, 1), rfl⟩
        ((AbelianDeformCohomologyCupProofs.structureZeroClass A K).hom (1 : Γ(A.left, ⊤)) ⊗ₜ[k] y)) = D.second.onH 1 y := by
    rw [D.on_tensor]
    change D.productCup.cup 0 1 (D.first.onH 0 ((AbelianDeformCohomologyCupProofs.structureZeroClass A K).hom (1 : Γ(A.left, ⊤))))
      (D.second.onH 1 y) = _
    rw [structureZeroClass_pullback, map_one]
    exact (cup_degreeOne_unit (A ⊗ A) D.productCup (D.second.onH 1 y)).1
  intro x
  obtain ⟨w, hw⟩ := (D.equiv 1).surjective (m.onH 1 x)
  have hadd (u v : H[A ⊗ A; P; 1])
      (hu : ∃ y z : H[A; K; 1], u = D.first.onH 1 y + D.second.onH 1 z)
      (hv : ∃ y z : H[A; K; 1], v = D.first.onH 1 y + D.second.onH 1 z) :
      ∃ y z : H[A; K; 1], u + v = D.first.onH 1 y + D.second.onH 1 z := by
    obtain ⟨y, z, rfl⟩ := hu
    obtain ⟨y', z', rfl⟩ := hv
    exact ⟨y + y', z + z', by rw [map_add, map_add, add_add_add_comm]⟩
  obtain ⟨y, z, hyz⟩ : ∃ y z : H[A; K; 1],
      D.equiv 1 w = D.first.onH 1 y + D.second.onH 1 z := by
    refine DirectSum.induction_on w ⟨0, 0, by rw [map_zero, map_zero, map_zero, zero_add]⟩ ?_ ?_
    · intro ij t
      change ∃ y z : H[A; K; 1],
        D.equiv 1 (DirectSum.lof k _ _ ij t) = D.first.onH 1 y + D.second.onH 1 z
      refine TensorProduct.inductionOn t ?_ ?_
      · rcases ij with ⟨⟨a, b⟩, h⟩
        change a + b = 1 at h
        intro u v
        have hb : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
        rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨c, rfl⟩ := hscalar v
          refine ⟨c • u, 0, ?_⟩
          rw [TensorProduct.tmul_smul, map_smul, map_smul, hl, map_smul, map_zero, add_zero]
        · obtain ⟨c, rfl⟩ := hscalar u
          refine ⟨0, c • v, ?_⟩
          let e : H[A; K; 0] := (AbelianDeformCohomologyCupProofs.structureZeroClass A K).hom (1 : Γ(A.left, ⊤))
          let V (ij : {p : ℕ × ℕ // p.1 + p.2 = 1}) :=
            H[A; K; ij.val.1] ⊗[k] H[A; K; ij.val.2]
          let L : H[A; K; 0] ⊗[k] H[A; K; 1] →ₗ[k] H[A ⊗ A; P; 1] :=
            (D.equiv 1).toLinearMap.comp (DirectSum.lof k _ V ⟨(0, 1), rfl⟩)
          change L ((c • e) ⊗ₜ[k] v) = _
          calc
            L ((c • e) ⊗ₜ[k] v) = L (e ⊗ₜ[k] (c • v)) :=
              congrArg L (TensorProduct.smul_tmul c e v)
            _ = D.second.onH 1 (c • v) := hr (c • v)
            _ = _ := by rw [map_zero, zero_add]
      · intro t₁ t₂ h₁ h₂
        rw [map_add, map_add]
        exact hadd _ _ h₁ h₂
    · intro w₁ w₂ h₁ h₂
      rw [map_add]
      exact hadd _ _ h₁ h₂
  rw [hw] at hyz
  have haxis (s : A ⟶ A ⊗ A) {p q : A ⊗ A ⟶ A}
      (F : CechPullback p K P) (G : CechPullback q K P)
      (hs : s ≫ μ[A] = 𝟙 A) (hp : s ≫ p = 𝟙 A) (hq : s ≫ q = toUnit A ≫ η[A])
      (a b : H[A; K; 1]) (hab : m.onH 1 x = F.onH 1 a + G.onH 1 b) : x = a := by
    let W (ij : K.ι × P.ι) := K.U ij.1 ⊓ s.left ⁻¹ᵁ P.U ij.2
    have hW (v : A.left) : ∃ ij, v ∈ W ij := by
      obtain ⟨i, hi⟩ := orderedAffineCover_chart_at K v
      obtain ⟨j, hj⟩ := orderedAffineCover_chart_at P (s.left v)
      exact ⟨(i, j), hi, hj⟩
    obtain ⟨L, hL⟩ := exists_orderedAffineCover_subordinate K W hW
    choose chart hchart using hL
    let R := cechPullbackOfCharts (𝟙 A) K L (fun i => (chart i).1) fun i => by
      rw [Over.id_left]
      exact (hchart i).trans inf_le_left
    let Q := cechPullbackOfCharts s P L (fun i => (chart i).2)
      (fun i => (hchart i).trans inf_le_right)
    let T := cechPullback_comp G Q
    have hconstant {f : A ⟶ A} (hq' : f = toUnit A ≫ η[A])
        (E : CechPullback f K L) : E.onH 1 b = 0 := by
      subst f
      exact cechPullback_unitSection_zero E 0 b
    have hT := hconstant hq T
    apply (structureCech_affineRefinement_bijective_aux A R 1 Nat.one_pos).injective
    rw [cechPullback_onH_comp m Q R hs.symm, cechPullback_onH_comp F Q R hp.symm,
      hab, map_add, ← cechPullback_onH_comp G Q T rfl, hT, add_zero]
  have h₁ := haxis (lift (𝟙 A) (toUnit A ≫ η[A])) D.first D.second
    (MonObj.lift_comp_one_right _ _) (CartesianMonoidalCategory.lift_fst _ _)
    (CartesianMonoidalCategory.lift_snd _ _) y z hyz
  have h₂ := haxis (lift (toUnit A ≫ η[A]) (𝟙 A)) D.second D.first
    (MonObj.lift_comp_one_left _ _) (CartesianMonoidalCategory.lift_snd _ _)
    (CartesianMonoidalCategory.lift_fst _ _) z y (hyz.trans (add_comm _ _))
  exact hyz.trans (congrArg₂ (fun a b => D.first.onH 1 a + D.second.onH 1 b) h₁.symm h₂.symm)

private theorem abelian_Cech_cup_coproduct
    (A : Over B) [GrpObj A]
    {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P)
    (hm : ∀ x : H[A; K; 1], m.onH 1 x = D.first.onH 1 x + D.second.onH 1 x)
    (x y : H[A; K; 1]) :
    m.onH 2 (D.baseCup.cup 1 1 x y) -
        D.first.onH 2 (D.baseCup.cup 1 1 x y) -
        D.second.onH 2 (D.baseCup.cup 1 1 x y) =
      D.equiv 2 (DirectSum.lof k _ _ ⟨(1, 1), rfl⟩ (alternatingTensor x y)) := by
  have hcross (u v : H[A; K; 1]) :
      D.equiv 2 (DirectSum.lof k _ _ ⟨(1, 1), rfl⟩ (u ⊗ₜ[k] v)) =
        D.productCup.cup 1 1 (D.first.onH 1 u) (D.second.onH 1 v) :=
    D.on_tensor 2 ⟨(1, 1), rfl⟩ u v
  rw [AbelianDeformCohomologyCupProofs.cup_pullback m D.baseCup D.productCup 1 1 x y,
    AbelianDeformCohomologyCupProofs.cup_pullback D.first D.baseCup D.productCup 1 1 x y,
    AbelianDeformCohomologyCupProofs.cup_pullback D.second D.baseCup D.productCup 1 1 x y, hm x, hm y, alternatingTensor,
    map_sub, map_sub, hcross x y, hcross y x]
  simp only [map_add, LinearMap.add_apply,
    cup_degreeOne_swap D.productCup (D.second.onH 1 x) (D.first.onH 1 y)]
  abel

private def alternatingPairOfBilinear
    {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (b : V →ₗ[k] V →ₗ[k] W) (hb : ∀ x, b x x = 0) : V [⋀^Fin 2]→ₗ[k] W where
  toFun v := b (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i
    · simp [Function.update, map_add]
    · simp [Function.update, map_add]
  map_update_smul' v i c x := by
    fin_cases i
    · simp [Function.update, map_smul]
    · simp [Function.update, map_smul]
  map_eq_zero_of_eq' v i j hij hne := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact (congrArg (b (v 0)) hij.symm).trans (hb (v 0))
    · exact (congrArg (fun x => b x (v 1)) hij.symm).trans (hb (v 1))
    · exact (hne rfl).elim

private def exteriorSquareTensorProjection
    (V : Type u) [AddCommGroup V] [Module k V] :
    V ⊗[k] V →ₗ[k] ⋀[k]^2 V := by
  have h₀ (x y z : V) : Function.update ![x, y] 0 z = ![z, y] := by
    funext i
    fin_cases i <;> rfl
  have h₁ (x y z : V) : Function.update ![x, y] 1 z = ![x, z] := by
    funext i
    fin_cases i <;> rfl
  exact TensorProduct.lift (LinearMap.mk₂ k
    (fun x y => exteriorPower.ιMulti k 2 ![x, y])
    (fun x x' y => by
      simpa only [h₀] using
        (exteriorPower.ιMulti k (M := V) 2).map_update_add ![x, y] 0 x x')
    (fun c x y => by
      simpa only [h₀] using
        (exteriorPower.ιMulti k (M := V) 2).map_update_smul ![x, y] 0 c x)
    (fun x y y' => by
      simpa only [h₁] using
        (exteriorPower.ιMulti k (M := V) 2).map_update_add ![x, y] 1 y y')
    (fun c x y => by
      simpa only [h₁] using
        (exteriorPower.ιMulti k (M := V) 2).map_update_smul ![x, y] 1 c y))

private theorem exteriorSquareTensorProjection_alternatingTensor
    {V : Type u} [AddCommGroup V] [Module k V] (x y : V) :
    exteriorSquareTensorProjection (k := k) V (alternatingTensor x y) =
      (2 : k) • exteriorPower.ιMulti k 2 ![x, y] := by
  rw [alternatingTensor, map_sub]
  change exteriorPower.ιMulti k 2 ![x, y] - exteriorPower.ιMulti k 2 ![y, x] = _
  have hswap : (![y, x] : Fin 2 → V) = ![x, y] ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> rfl
  rw [hswap, AlternatingMap.map_swap _ _ Fin.zero_ne_one, sub_neg_eq_add, two_smul]

private noncomputable def abelianMixedCoproduct
    {A : Over B} [GrpObj A]
    {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P) :
    H[A; K; 2] →ₗ[k] (H[A; K; 1] ⊗[k] H[A; K; 1]) :=
  (DirectSum.component k _ _ ⟨(1, 1), rfl⟩).comp
    ((D.equiv 2).symm.toLinearMap.comp (m.onH 2 - D.first.onH 2 - D.second.onH 2))

private theorem abelianMixedCoproduct_cup
    {A : Over B} [GrpObj A]
    {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P)
    (hm : ∀ x : H[A; K; 1], m.onH 1 x = D.first.onH 1 x + D.second.onH 1 x)
    (x y : H[A; K; 1]) :
    abelianMixedCoproduct D m (D.baseCup.cup 1 1 x y) = alternatingTensor x y := by
  simp only [abelianMixedCoproduct, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply,
    abelian_Cech_cup_coproduct A D m hm, LinearEquiv.symm_apply_apply, DirectSum.component.lof_self]

private theorem abelian_Cech_exteriorSquare_split_injective
    [CharZero k] {A : Over B} [GrpObj A]
    {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P)
    (hm : ∀ x : H[A; K; 1], m.onH 1 x = D.first.onH 1 x + D.second.onH 1 x) :
    ∃ cup : (⋀[k]^2 H[A; K; 1]) →ₗ[k] H[A; K; 2],
      (∀ x y : H[A; K; 1], cup (exteriorPower.ιMulti k 2 ![x, y]) = D.baseCup.cup 1 1 x y) ∧
      ((2 : k)⁻¹ • (exteriorSquareTensorProjection H[A; K; 1]).comp
        (abelianMixedCoproduct D m)).comp cup = LinearMap.id := by
  have halt (x : H[A; K; 1]) : D.baseCup.cup 1 1 x x = 0 := by
    have h := eq_neg_iff_add_eq_zero.mp (cup_degreeOne_swap D.baseCup x x)
    exact (smul_eq_zero.mp (show (2 : k) • D.baseCup.cup 1 1 x x = 0 by
      rwa [two_smul])).resolve_left (by norm_num)
  let cup := exteriorPower.alternatingMapLinearEquiv
    (alternatingPairOfBilinear (D.baseCup.cup 1 1) halt)
  have hcup (x y : H[A; K; 1]) :
      cup (exteriorPower.ιMulti k 2 ![x, y]) = D.baseCup.cup 1 1 x y :=
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _
  refine ⟨cup, hcup, ?_⟩
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  obtain ⟨x, y, rfl⟩ : ∃ x y, v = ![x, y] :=
    ⟨v 0, v 1, by funext i; fin_cases i <;> rfl⟩
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, hcup, abelianMixedCoproduct_cup D m hm,
    exteriorSquareTensorProjection_alternatingTensor, smul_smul,
    inv_mul_cancel₀ (show (2 : k) ≠ 0 by norm_num), one_smul]

private theorem abelian_Cech_exteriorSquare_of_mixed
    [CharZero k] {A : Over B} [GrpObj A]
    {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P)
    (hm : ∀ x : H[A; K; 1], m.onH 1 x = D.first.onH 1 x + D.second.onH 1 x)
    (hskew : ∀ z, TensorProduct.comm k _ _ (abelianMixedCoproduct D m z) =
      -abelianMixedCoproduct D m z)
    (hker : ∀ z, abelianMixedCoproduct D m z = 0 → z = 0) :
    ∃ e : (⋀[k]^2 H[A; K; 1]) ≃ₗ[k] H[A; K; 2],
      ∀ x y : H[A; K; 1], e (exteriorPower.ιMulti k 2 ![x, y]) = D.baseCup.cup 1 1 x y := by
  obtain ⟨cup, hcup, hinv⟩ := abelian_Cech_exteriorSquare_split_injective D m hm
  have hinj : Function.Injective cup := by
    intro x y h
    let inv := (2 : k)⁻¹ • (exteriorSquareTensorProjection H[A; K; 1]).comp
      (abelianMixedCoproduct D m)
    have hx : inv (cup x) = x := LinearMap.congr_fun hinv x
    have hy : inv (cup y) = y := LinearMap.congr_fun hinv y
    exact hx.symm.trans ((congrArg inv h).trans hy)
  let T := abelianMixedCoproduct D m
  let q := exteriorSquareTensorProjection (k := k) H[A; K; 1]
  let s := TensorProduct.comm k H[A; K; 1] H[A; K; 1]
  have ht : T.comp (cup.comp q) = LinearMap.id - s.toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    have hq : q (x ⊗ₜ[k] y) = exteriorPower.ιMulti k 2 ![x, y] := rfl
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
      hq, hcup, T, abelianMixedCoproduct_cup D m hm, alternatingTensor, s, TensorProduct.comm_tmul]
  have hsurj : Function.Surjective cup := by
    intro z
    let w := (2 : k)⁻¹ • q (T z)
    refine ⟨w, ?_⟩
    have he : T (cup (q (T z))) = (2 : k) • T z := by
      have h := LinearMap.congr_fun ht (T z)
      change T (cup (q (T z))) = T z - s (T z) at h
      rw [h, hskew z, sub_neg_eq_add, two_smul]
    have hzero : T (cup w - z) = 0 := by
      simp only [w, map_sub, map_smul, he, smul_smul,
        inv_mul_cancel₀ (show (2 : k) ≠ 0 by norm_num), one_smul, sub_self]
    exact sub_eq_zero.mp (hker _ hzero)
  exact ⟨LinearEquiv.ofBijective cup ⟨hinj, hsurj⟩, hcup⟩

-- At twice the highest nonzero exponent only the middle binomial term contributes.
private theorem primitive_eq_zero_of_nilpotent
    [CharZero k] {R S : Type u} [Semiring R] [Semiring S]
    [Module k S]
    (f g δ : R →+* S) (z : R) (hnil : ∃ n, z ^ n = 0)
    (hδ : δ z = f z + g z) (hcomm : Commute (f z) (g z))
    (hc : ∀ r : ℕ, z ^ r ≠ 0 → f (z ^ r) * g (z ^ r) ≠ 0) : z = 0 := by
  classical
  by_contra hz
  have hn : 1 < Nat.find hnil := by
    by_contra! h
    have hp := pow_eq_zero_of_le h (Nat.find_spec hnil)
    exact hz (by simpa only [pow_one] using hp)
  let r := Nat.find hnil - 1
  have hr : r + 1 = Nat.find hnil := by omega
  have hrp : z ^ r ≠ 0 := Nat.find_min hnil (by omega)
  have hrz : z ^ (r + 1) = 0 := hr.symm ▸ Nat.find_spec hnil
  have hzero : (f z + g z) ^ (r + r) = 0 := by
    rw [← hδ, ← map_pow, pow_eq_zero_of_le (show r + 1 ≤ r + r by omega) hrz, map_zero]
  rw [hcomm.add_pow] at hzero
  let term (j : ℕ) := f z ^ j * g z ^ (r + r - j) * ((r + r).choose j : S)
  change ∑ j ∈ Finset.range (r + r + 1), term j = 0 at hzero
  have hsingle : ∑ j ∈ Finset.range (r + r + 1), term j = term r := by
    refine Finset.sum_eq_single r (fun j hj hne => ?_) (fun h => (h (Finset.mem_range.mpr (by omega))).elim)
    dsimp only [term]
    by_cases hjr : j < r
    · have hjz : g z ^ (r + r - j) = 0 := by
        rw [← map_pow, pow_eq_zero_of_le (show r + 1 ≤ r + r - j by omega) hrz, map_zero]
      rw [hjz, mul_zero, zero_mul]
    · have hjz : f z ^ j = 0 := by
        rw [← map_pow, pow_eq_zero_of_le (show r + 1 ≤ j by omega) hrz, map_zero]
      rw [hjz, zero_mul, zero_mul]
  have hterm := hsingle.symm.trans hzero
  change (f z ^ r * g z ^ (r + r - r)) * ((r + r).choose r : S) = 0 at hterm
  rw [Nat.add_sub_cancel_left, ← map_pow, ← map_pow, ← Nat.cast_comm, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul k] at hterm
  exact hc r hrp ((smul_eq_zero.mp hterm).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'))

-- The degree-(2,2) cup-one cochain uses the two length-three intervals.
private theorem cochainCup_degreeTwo_comm_boundary
    {X : Over B} {K : X.left.OrderedAffineCover}
    (x y : (structureCech X K).cycles 2) :
    let C := structureCech X K
    let u := (C.iCycles 2).hom x
    let v := (C.iCycles 2).hom y
    ∃ w : C.X 3, cochainCup 2 2 v u - cochainCup 2 2 u v = (C.d 3 4).hom w := by
  let C := structureCech X K
  let u := (C.iCycles 2).hom x
  let v := (C.iCycles 2).hom y
  let W (t : Fin 4 → K.ι) : Γ(X.left, Stacks.CategoryTheory.CechComplex.inter K.U t) :=
    restrictedValue t ![0, 2, 3] u * restrictedValue t ![0, 1, 2] v -
    restrictedValue t ![0, 1, 3] u * restrictedValue t ![1, 2, 3] v
  let w := cochainOf (X := X) (K := K) W
  refine ⟨w, ?_⟩
  apply cochain_ext (X := X) (K := K)
  intro s
  let value (z : C.X 2) (i j l : Fin 5) := restrictedValue s ![i, j, l] z
  have hvec {n : ℕ} (r : Fin n → Fin 5) (i j l : Fin n) :
      r ∘ ![i, j, l] = ![r i, r j, r l] := by
    funext a
    fin_cases a <;> rfl
  have hw (r : Fin 4 → Fin 5) :
      restrictedValue s r w =
        value u (r 0) (r 2) (r 3) * value v (r 0) (r 1) (r 2) -
        value u (r 0) (r 1) (r 3) * value v (r 1) (r 2) (r 3) := by
    change restrictTuple (X := X) (K := K) s r
      ((π K.U (structureSections X) 3 (s ∘ r)).hom w) = _
    rw [cochainOf_apply (X := X) (K := K)]
    have hr (t : Fin 3 → Fin 4) (z : C.X 2) :
        restrictTuple (X := X) (K := K) s r (restrictedValue (s ∘ r) t z) =
          restrictedValue s (r ∘ t) z :=
      restrictTuple_comp (X := X) (K := K) s r t
        ((π K.U (structureSections X) 2 ((s ∘ r) ∘ t)).hom z)
    simp only [W, value, map_sub, map_mul, hr, hvec]
  have hc (z : C.cycles 2) (i j l m : Fin 5) :
      value ((C.iCycles 2).hom z) j l m =
        value ((C.iCycles 2).hom z) i l m -
          value ((C.iCycles 2).hom z) i j m + value ((C.iCycles 2).hom z) i j l := by
    let r : Fin 4 → Fin 5 := ![i, j, l, m]
    let z' := (C.iCycles 2).hom z
    have hface (a : Fin 4) :
        r ∘ a.succAbove = ![r (a.succAbove 0), r (a.succAbove 1), r (a.succAbove 2)] := by
      funext b
      fin_cases b <;> rfl
    have hd := differential_restrictedValue s r z'
    have hz : (C.d 2 3).hom z' = 0 := cycle_d (X := X) (K := K) z
    rw [hz] at hd
    have hzero : restrictedValue s r (0 : C.X 3) = 0 := by
      change restrictTuple (X := X) (K := K) s r
        ((π K.U (structureSections X) 3 (s ∘ r)).hom 0) = 0
      rw [map_zero]
      exact (restrictTuple (X := X) (K := K) s r).map_zero
    rw [hzero] at hd
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hface] at hd
    change 0 = (-1 : ℤ) ^ 0 • value z' j l m +
      ((-1 : ℤ) ^ 1 • value z' i l m +
        ((-1 : ℤ) ^ 2 • value z' i j m + (-1 : ℤ) ^ 3 • value z' i j l)) at hd
    simp only [pow_zero, pow_one, show (-1 : ℤ) ^ 2 = 1 by decide,
      show (-1 : ℤ) ^ 3 = -1 by decide, one_zsmul, neg_one_zsmul] at hd
    change value z' j l m = value z' i l m - value z' i j m + value z' i j l
    linear_combination -hd
  have hfront : (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right 2 2)) : Fin 3 → Fin 5) =
      ![0, 1, 2] := by decide
  have hback : (fun i : Fin 3 => Fin.natAdd 2 i) = ![2, 3, 4] := by decide
  rw [map_sub, cochainCup_apply (a := 2) (b := 2), cochainCup_apply (a := 2) (b := 2),
    ← restrictedValue_id (X := X) (K := K) s ((C.d 3 4).hom w), differential_restrictedValue,
    hfront, hback]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Function.id_comp, hw]
  change value v 0 1 2 * value u 2 3 4 - value u 0 1 2 * value v 2 3 4 =
    (-1 : ℤ) ^ 0 • (value u 1 3 4 * value v 1 2 3 - value u 1 2 4 * value v 2 3 4) +
    ((-1 : ℤ) ^ 1 • (value u 0 3 4 * value v 0 2 3 - value u 0 2 4 * value v 2 3 4) +
    ((-1 : ℤ) ^ 2 • (value u 0 3 4 * value v 0 1 3 - value u 0 1 4 * value v 1 3 4) +
    ((-1 : ℤ) ^ 3 • (value u 0 2 4 * value v 0 1 2 - value u 0 1 4 * value v 1 2 4) +
     (-1 : ℤ) ^ 4 • (value u 0 2 3 * value v 0 1 2 - value u 0 1 3 * value v 1 2 3))))
  simp only [pow_zero, pow_one, show (-1 : ℤ) ^ 2 = 1 by decide,
    show (-1 : ℤ) ^ 3 = -1 by decide, show (-1 : ℤ) ^ 4 = 1 by decide, one_zsmul, neg_one_zsmul]
  rw [hc x 0 1 3 4, hc x 0 1 2 4, hc x 0 2 3 4,
    hc y 0 1 2 3, hc y 0 1 2 4, hc y 0 1 3 4, hc y 0 2 3 4]
  ring

private theorem cup_degreeTwo_comm
    {X : Over B} {K : X.left.OrderedAffineCover} (D : CechCup X K)
    (x y : H[X; K; 2]) : D.cup 2 2 x y = D.cup 2 2 y x := by
  let C := structureCech X K
  obtain ⟨u, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ 2)).mp inferInstance x
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ 2)).mp inferInstance y
  change D.cup 2 2 ((C.homologyπ 2).hom u) ((C.homologyπ 2).hom v) =
    D.cup 2 2 ((C.homologyπ 2).hom v) ((C.homologyπ 2).hom u)
  rw [cup_on_representatives D, cup_on_representatives D]
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  obtain ⟨w, hw⟩ := cochainCup_degreeTwo_comm_boundary u v
  have h : cycleCup v u - cycleCup u v = (C.toCycles 3 4).hom w := by
    apply (ModuleCat.mono_iff_injective (C.iCycles 4)).mp inferInstance
    change (C.iCycles 4).hom (cycleCup v u - cycleCup u v) =
      (C.iCycles 4).hom ((C.toCycles 3 4).hom w)
    rw [map_sub, cycleCup_val (X := X) (K := K) v u, cycleCup_val (X := X) (K := K) u v,
      toCycles_val (X := X) (K := K) w]
    exact hw
  rw [h]
  exact toCycles_class (X := X) (K := K) w

private abbrev CechCohomologyFamily
    (X : Over B) (K : X.left.OrderedAffineCover) (n : ℕ) : Type u := H[X; K; n]

private noncomputable def cechGradedSemiring
    {X : Over B} {K : X.left.OrderedAffineCover} (E : CechCup X K) :
    DirectSum.GSemiring (CechCohomologyFamily X K) := by
  letI hMul : GradedMonoid.GMul (CechCohomologyFamily X K) :=
    ⟨fun {i j} a b => E.cup i j a b⟩
  letI hOne : GradedMonoid.GOne (CechCohomologyFamily X K) :=
    ⟨(AbelianDeformCohomologyCupProofs.structureZeroClass X K).hom (1 : Γ(X.left, ⊤))⟩
  exact
    { mul := hMul.mul
      one := hOne.one
      gnpow := GradedMonoid.GMonoid.gnpowRec
      gnpow_zero' := GradedMonoid.GMonoid.gnpowRec_zero
      gnpow_succ' := GradedMonoid.GMonoid.gnpowRec_succ
      mul_zero a := map_zero _
      zero_mul b := LinearMap.congr_fun (map_zero (E.cup _ _)) b
      mul_add a b c := map_add _ _ _
      add_mul a b c := LinearMap.congr_fun (map_add (E.cup _ _) a b) c
      one_mul := by
        rintro ⟨i, a⟩
        exact Sigma.ext (Nat.zero_add i) ((eqRec_heq (φ := CechCohomologyFamily X K) (Nat.zero_add i)
          (E.cup 0 i ((AbelianDeformCohomologyCupProofs.structureZeroClass X K).hom (1 : Γ(X.left, ⊤))) a)).symm.trans
            (heq_of_eq (AbelianDeformCohomologyCupProofs.cup_units E i a).1))
      mul_one := by
        rintro ⟨i, a⟩
        exact Sigma.ext (Nat.add_zero i) ((eqRec_heq (φ := CechCohomologyFamily X K) (Nat.add_zero i)
          (E.cup i 0 a ((AbelianDeformCohomologyCupProofs.structureZeroClass X K).hom (1 : Γ(X.left, ⊤))))).symm.trans
            (heq_of_eq (AbelianDeformCohomologyCupProofs.cup_units E i a).2))
      mul_assoc := by
        rintro ⟨i, a⟩ ⟨j, b⟩ ⟨l, c⟩
        exact Sigma.ext (Nat.add_assoc i j l) ((eqRec_heq (φ := CechCohomologyFamily X K) (Nat.add_assoc i j l)
          (E.cup (i + j) l (E.cup i j a b) c)).symm.trans (heq_of_eq (AbelianDeformCohomologyCupProofs.cup_associative E a b c)))
      natCast n := n • (AbelianDeformCohomologyCupProofs.structureZeroClass X K).hom (1 : Γ(X.left, ⊤))
      natCast_zero := zero_nsmul _
      natCast_succ n := succ_nsmul _ _ }

private noncomputable def cechGradedPullback
    {X Y : Over B} {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    {f : Y ⟶ X} (F : CechPullback f K L) (C : CechCup X K) (E : CechCup Y L) :
    letI := cechGradedSemiring C
    letI := cechGradedSemiring E
    (⨁ n : ℕ, CechCohomologyFamily X K n) →+* (⨁ n : ℕ, CechCohomologyFamily Y L n) := by
  letI := cechGradedSemiring C
  letI := cechGradedSemiring E
  refine DirectSum.toSemiring
    (fun n => (DirectSum.of _ n).comp (F.onH n).toAddMonoidHom) ?_ ?_
  · change DirectSum.of (CechCohomologyFamily Y L) 0
        (F.onH 0 ((AbelianDeformCohomologyCupProofs.structureZeroClass X K).hom (1 : Γ(X.left, ⊤)))) =
      DirectSum.of (CechCohomologyFamily Y L) 0 ((AbelianDeformCohomologyCupProofs.structureZeroClass Y L).hom (1 : Γ(Y.left, ⊤)))
    rw [structureZeroClass_pullback, map_one]
  · intro i j a b
    change DirectSum.of (CechCohomologyFamily Y L) (i + j) (F.onH (i + j) (C.cup i j a b)) =
      DirectSum.of (CechCohomologyFamily Y L) i (F.onH i a) *
        DirectSum.of (CechCohomologyFamily Y L) j (F.onH j b)
    rw [DirectSum.of_mul_of]
    exact congrArg (DirectSum.of _ (i + j)) (AbelianDeformCohomologyCupProofs.cup_pullback F C E i j a b)

private theorem cechGradedPullback_of
    {X Y : Over B} {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    {f : Y ⟶ X} (F : CechPullback f K L) (C : CechCup X K) (E : CechCup Y L)
    (n : ℕ) (x : H[X; K; n]) :
    cechGradedPullback F C E (DirectSum.of _ n x) = DirectSum.of _ n (F.onH n x) := by
  letI := cechGradedSemiring C
  letI := cechGradedSemiring E
  apply DirectSum.toSemiring_of

private theorem structureCech_above_cardinality
    {X : Over B} (K : X.left.OrderedAffineCover) {n : ℕ} (hn : Fintype.card K.ι ≤ n)
    (x : H[X; K; n]) : x = 0 := by
  let S := structureSections X ⋙ forgetModuleScalars k
  have hAb : ((cechComplexFunctor K.U).obj S).ExactAt n :=
    (((cechComplexFunctor K.U).obj S).exactAt_iff_isZero_homology n).mpr
      (Stacks.Cech.isZero_homology_cechComplexFunctor K.U S hn)
  have hForget := (exactAt_iff_of_quasiIsoAt (cechForgetIso K.U (structureSections X)).hom n).mpr hAb
  rw [HomologicalComplex.exactAt_iff, ShortComplex.ab_exact_iff] at hForget
  have hExact : (structureCech X K).ExactAt n := by
    rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff]
    exact hForget
  have hz := ((structureCech X K).exactAt_iff_isZero_homology n).mp hExact
  have h : 𝟙 H[X; K; n] = (0 : H[X; K; n] ⟶ H[X; K; n]) := hz.eq_of_src _ _
  exact congrArg (fun g : H[X; K; n] ⟶ H[X; K; n] => g.hom x) h

private theorem abelian_Cech_primitive_degreeTwo_eq_zero
    [CharZero k] {A : Over B} [GrpObj A]
    {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P)
    (z : H[A; K; 2]) (hz : m.onH 2 z = D.first.onH 2 z + D.second.onH 2 z) :
    z = 0 := by
  letI := cechGradedSemiring D.baseCup
  letI := cechGradedSemiring D.productCup
  let V := CechCohomologyFamily A K
  let W := CechCohomologyFamily (A ⊗ A) P
  let Z := DirectSum.of V 2 z
  let F := cechGradedPullback D.first D.baseCup D.productCup
  let G := cechGradedPullback D.second D.baseCup D.productCup
  let M := cechGradedPullback m D.baseCup D.productCup
  have hF (n : ℕ) (x : V n) : F (DirectSum.of V n x) = DirectSum.of W n (D.first.onH n x) :=
    cechGradedPullback_of D.first D.baseCup D.productCup n x
  have hG (n : ℕ) (x : V n) : G (DirectSum.of V n x) = DirectSum.of W n (D.second.onH n x) :=
    cechGradedPullback_of D.second D.baseCup D.productCup n x
  have hM : M (DirectSum.of V 2 z) = DirectSum.of W 2 (m.onH 2 z) :=
    cechGradedPullback_of m D.baseCup D.productCup 2 z
  have hnil : ∃ n, Z ^ n = 0 := by
    have hbound : Fintype.card K.ι ≤ Fintype.card K.ι • (2 : ℕ) := by
      rw [Nat.nsmul_eq_mul]
      omega
    refine ⟨Fintype.card K.ι, ?_⟩
    dsimp only [Z]
    rw [DirectSum.ofPow, structureCech_above_cardinality K hbound
      (GradedMonoid.GMonoid.gnpow (A := V) (Fintype.card K.ι) z), map_zero]
  have hadd : M Z = F Z + G Z := by
    change M (DirectSum.of V 2 z) = F (DirectSum.of V 2 z) + G (DirectSum.of V 2 z)
    rw [hM, hF, hG, hz, map_add]
  have hcomm : Commute (F Z) (G Z) := by
    change F (DirectSum.of V 2 z) * G (DirectSum.of V 2 z) =
      G (DirectSum.of V 2 z) * F (DirectSum.of V 2 z)
    rw [hF, hG, DirectSum.of_mul_of, DirectSum.of_mul_of]
    exact congrArg (DirectSum.of W 4)
      (cup_degreeTwo_comm D.productCup (D.first.onH 2 z) (D.second.onH 2 z))
  have hnonzero (r : ℕ) (hr : Z ^ r ≠ 0) : F (Z ^ r) * G (Z ^ r) ≠ 0 := by
    let w := GradedMonoid.GMonoid.gnpow (A := V) r z
    let n := r • (2 : ℕ)
    have hpower : Z ^ r = DirectSum.of V n w := DirectSum.ofPow V z r
    have hw : w ≠ 0 := by
      intro h
      exact hr (by rw [hpower, h, map_zero])
    rw [hpower, hF, hG, DirectSum.of_mul_of]
    have hprod : D.productCup.cup n n (D.first.onH n w) (D.second.onH n w) ≠ 0 := by
      intro h
      have hsum := (D.equiv (n + n)).injective
        ((D.on_tensor (n + n) ⟨(n, n), rfl⟩ w w).trans (h.trans ((D.equiv (n + n)).map_zero.symm)))
      have ht : w ⊗ₜ[k] w = 0 := by
        have h := congrArg (DirectSum.component k _ _ ⟨(n, n), rfl⟩) hsum
        simpa only [DirectSum.component.lof_self, map_zero] using h
      obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one k hw
      have h := congrArg (TensorProduct.lift
        (LinearMap.mk₂ k (fun a b => ℓ a * ℓ b)
          (by intros; rw [map_add, add_mul]) (by intros; rw [map_smul, smul_mul_assoc])
          (by intros; rw [map_add, mul_add]) (by intros; rw [map_smul, mul_smul_comm]))) ht
      simpa only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, hℓ, one_mul, map_zero,
        one_ne_zero] using h
    intro h
    change DirectSum.of W (n + n)
      (D.productCup.cup n n (D.first.onH n w) (D.second.onH n w)) = 0 at h
    exact hprod (DirectSum.of_injective (β := W) (n + n)
      (h.trans (map_zero (DirectSum.of W (n + n))).symm))
  have h0 := primitive_eq_zero_of_nilpotent (k := k) F G M Z hnil hadd hcomm hnonzero
  exact DirectSum.of_injective (β := V) 2 (h0.trans (map_zero (DirectSum.of V 2)).symm)

#print axioms abelian_Cech_exteriorSquare_of_mixed
#print axioms abelian_Cech_primitive_degreeTwo_eq_zero

theorem abelian_Cech_exteriorSquare_of_orderedKunneth_aux
    [CharZero k] (A : Over B) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P)
    (hm : ∀ x : H[A; K; 1], m.onH 1 x = D.first.onH 1 x + D.second.onH 1 x) :
    ∃ e : (⋀[k]^2 H[A; K; 1]) ≃ₗ[k] H[A; K; 2],
      ∀ x y : H[A; K; 1], e (exteriorPower.ιMulti k 2 ![x, y]) = D.baseCup.cup 1 1 x y := by
  classical
  let T := H[A; K; 1] ⊗[k] H[A; K; 1]
  let V (ij : {p : ℕ × ℕ // p.1 + p.2 = 2}) := H[A; K; ij.val.1] ⊗[k] H[A; K; ij.val.2]
  let J : T →ₗ[k] H[A ⊗ A; P; 2] :=
    (D.equiv 2).toLinearMap.comp (DirectSum.lof k _ V ⟨(1, 1), rfl⟩)
  have hJ (x y : H[A; K; 1]) : J (x ⊗ₜ[k] y) =
      D.productCup.cup 1 1 (D.first.onH 1 x) (D.second.onH 1 y) :=
    D.on_tensor 2 ⟨(1, 1), rfl⟩ x y
  have hinj : Function.Injective J := by
    intro x y h
    have h' := (D.equiv 2).injective h
    have h'' := congrArg (DirectSum.component k _ V ⟨(1, 1), rfl⟩) h'
    simpa only [DirectSum.component.lof_self] using h''
  let e : H[A; K; 0] := (AbelianDeformCohomologyCupProofs.structureZeroClass A K).hom (1 : Γ(A.left, ⊤))
  have hscalar : Function.Surjective (fun c : k => c • e) := structureZeroClass_scalar_surjective A K
  let L₁ := (D.equiv 2).toLinearMap.comp (DirectSum.lof k _ V ⟨(2, 0), rfl⟩)
  let L₂ := (D.equiv 2).toLinearMap.comp (DirectSum.lof k _ V ⟨(0, 2), rfl⟩)
  have h₁ (x : H[A; K; 2]) : L₁ (x ⊗ₜ[k] e) = D.first.onH 2 x := by
    change D.equiv 2 (DirectSum.lof k _ V ⟨(2, 0), rfl⟩ (x ⊗ₜ[k] e)) = _
    rw [D.on_tensor]
    change D.productCup.cup 2 0 (D.first.onH 2 x) (D.second.onH 0
      ((AbelianDeformCohomologyCupProofs.structureZeroClass A K).hom (1 : Γ(A.left, ⊤)))) = _
    rw [structureZeroClass_pullback, map_one]
    exact (AbelianDeformCohomologyCupProofs.cup_units D.productCup 2 (D.first.onH 2 x)).2
  have h₂ (x : H[A; K; 2]) : L₂ (e ⊗ₜ[k] x) = D.second.onH 2 x := by
    change D.equiv 2 (DirectSum.lof k _ V ⟨(0, 2), rfl⟩ (e ⊗ₜ[k] x)) = _
    rw [D.on_tensor]
    change D.productCup.cup 0 2 (D.first.onH 0
      ((AbelianDeformCohomologyCupProofs.structureZeroClass A K).hom (1 : Γ(A.left, ⊤)))) (D.second.onH 2 x) = _
    rw [structureZeroClass_pullback, map_one]
    exact (AbelianDeformCohomologyCupProofs.cup_units D.productCup 2 (D.second.onH 2 x)).1
  have hdecompose (z : H[A; K; 2]) : ∃ a b t,
      m.onH 2 z = D.first.onH 2 a + D.second.onH 2 b + J t := by
    obtain ⟨w, hw⟩ := (D.equiv 2).surjective (m.onH 2 z)
    rw [← hw]
    have hzero : ∃ a b t, (0 : H[A ⊗ A; P; 2]) = D.first.onH 2 a + D.second.onH 2 b + J t :=
      ⟨0, 0, 0, by simp only [map_zero, zero_add]⟩
    have hadd (u v : H[A ⊗ A; P; 2])
        (hu : ∃ a b t, u = D.first.onH 2 a + D.second.onH 2 b + J t)
        (hv : ∃ a b t, v = D.first.onH 2 a + D.second.onH 2 b + J t) :
        ∃ a b t, u + v = D.first.onH 2 a + D.second.onH 2 b + J t := by
      obtain ⟨a, b, t, rfl⟩ := hu
      obtain ⟨a', b', t', rfl⟩ := hv
      refine ⟨a + a', b + b', t + t', ?_⟩
      simp only [map_add]
      abel
    refine DirectSum.induction_on w (by simpa only [map_zero] using hzero) ?_ ?_
    · intro ij t
      change ∃ a b t', D.equiv 2 (DirectSum.lof k _ V ij t) =
        D.first.onH 2 a + D.second.onH 2 b + J t'
      refine TensorProduct.inductionOn t ?_ ?_
      · rcases ij with ⟨⟨i, j⟩, hij⟩
        change i + j = 2 at hij
        intro x y
        have h : (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) := by omega
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨c, rfl⟩ := hscalar y
          refine ⟨c • x, 0, 0, ?_⟩
          change L₁ (x ⊗ₜ[k] (c • e)) = _
          rw [← TensorProduct.smul_tmul, h₁]
          simp only [map_zero, add_zero]
        · obtain ⟨c, rfl⟩ := hscalar x
          refine ⟨0, c • y, 0, ?_⟩
          change L₂ ((c • e) ⊗ₜ[k] y) = _
          rw [TensorProduct.smul_tmul, h₂]
          simp only [map_zero, zero_add, add_zero]
        · exact ⟨0, 0, x ⊗ₜ[k] y, by simp only [map_zero, zero_add, J, LinearMap.comp_apply,
            LinearEquiv.coe_coe]⟩
      · intro t₁ t₂ ht₁ ht₂
        rw [map_add, map_add]
        exact hadd _ _ ht₁ ht₂
    · intro u v hu hv
      rw [map_add]
      exact hadd _ _ hu hv
  have haxis (z a b : H[A; K; 2]) (t : T) (s : A ⟶ A ⊗ A) {p q : A ⊗ A ⟶ A}
      (F : CechPullback p K P) (G : CechPullback q K P)
      (hs : s ≫ μ[A] = 𝟙 A) (hp : s ≫ p = 𝟙 A) (hq : s ≫ q = toUnit A ≫ η[A])
      (hc : s ≫ fst A A = toUnit A ≫ η[A] ∨ s ≫ snd A A = toUnit A ≫ η[A])
      (h : m.onH 2 z = F.onH 2 a + G.onH 2 b + J t) : z = a := by
    let W (ij : K.ι × P.ι) := K.U ij.1 ⊓ s.left ⁻¹ᵁ P.U ij.2
    have hW (v : A.left) : ∃ ij, v ∈ W ij := by
      obtain ⟨i, hi⟩ := orderedAffineCover_chart_at K v
      obtain ⟨j, hj⟩ := orderedAffineCover_chart_at P (s.left v)
      exact ⟨(i, j), hi, hj⟩
    obtain ⟨L, hL⟩ := exists_orderedAffineCover_subordinate K W hW
    choose chart hchart using hL
    let R := cechPullbackOfCharts (𝟙 A) K L (fun i => (chart i).1) fun i => by
      rw [Over.id_left]
      exact (hchart i).trans inf_le_left
    let Q := cechPullbackOfCharts s P L (fun i => (chart i).2) (fun i => (hchart i).trans inf_le_right)
    let C := structureCech_frontBackCup_descends (X := A) (K := L)
    have hconstant {f : A ⊗ A ⟶ A} (E : CechPullback f K P)
        (hf : s ≫ f = toUnit A ≫ η[A]) (n : ℕ) (x : H[A; K; n + 1]) :
        Q.onH (n + 1) (E.onH (n + 1) x) = 0 := by
      let U := cechPullback_comp E Q
      have hzero {g : A ⟶ A} (M : CechPullback g K L) (hg : g = toUnit A ≫ η[A]) :
          M.onH (n + 1) x = 0 := by
        subst g
        exact cechPullback_unitSection_zero M n x
      exact (cechPullback_onH_comp E Q U rfl (n + 1) x).symm.trans (hzero U hf)
    have hmixed : (Q.onH 2).comp J = 0 := by
      apply TensorProduct.ext'
      intro x y
      change Q.onH 2 (J (x ⊗ₜ[k] y)) = 0
      rw [hJ, AbelianDeformCohomologyCupProofs.cup_pullback Q D.productCup C 1 1]
      rcases hc with hc | hc
      · rw [hconstant D.first hc 0 x, map_zero, LinearMap.zero_apply]
      · rw [hconstant D.second hc 0 y, map_zero]
    apply (structureCech_affineRefinement_bijective_aux A R 2 (by decide)).injective
    rw [cechPullback_onH_comp m Q R hs.symm, cechPullback_onH_comp F Q R hp.symm, h, map_add,
      map_add, hconstant G hq 1 b, show Q.onH 2 (J t) = 0 from LinearMap.congr_fun hmixed t,
      add_zero, add_zero]
  have hresidual (z : H[A; K; 2]) :
      m.onH 2 z - D.first.onH 2 z - D.second.onH 2 z = J (abelianMixedCoproduct D m z) := by
    obtain ⟨a, b, t, h⟩ := hdecompose z
    let s := lift (𝟙 A) (toUnit A ≫ η[A])
    let s' := lift (toUnit A ≫ η[A]) (𝟙 A)
    have hs := CartesianMonoidalCategory.lift_snd (𝟙 A) (toUnit A ≫ η[A])
    have hs' := CartesianMonoidalCategory.lift_fst (toUnit A ≫ η[A]) (𝟙 A)
    have ha := haxis z a b t s D.first D.second (MonObj.lift_comp_one_right _ _)
      (CartesianMonoidalCategory.lift_fst _ _) hs (Or.inr hs) h
    have hb := haxis z b a t s' D.second D.first (MonObj.lift_comp_one_left _ _)
      (CartesianMonoidalCategory.lift_snd _ _) hs' (Or.inl hs')
      (h.trans (congrArg (fun u => u + J t) (add_comm _ _)))
    have ht : m.onH 2 z - D.first.onH 2 z - D.second.onH 2 z = J t := by
      rw [h, ← ha, ← hb]
      abel
    have he : abelianMixedCoproduct D m z = t := by
      change DirectSum.component k _ V ⟨(1, 1), rfl⟩
        ((D.equiv 2).symm (m.onH 2 z - D.first.onH 2 z - D.second.onH 2 z)) = t
      rw [ht]
      change DirectSum.component k _ V ⟨(1, 1), rfl⟩
        ((D.equiv 2).symm (D.equiv 2 (DirectSum.lof k _ V ⟨(1, 1), rfl⟩ t))) = t
      rw [LinearEquiv.symm_apply_apply, DirectSum.component.lof_self]
    rw [he, ht]
  apply abelian_Cech_exteriorSquare_of_mixed D m hm
  · let X := A ⊗ A
    haveI : IsSeparated X.hom := by
      change IsSeparated (pullback.fst A.hom A.hom ≫ A.hom)
      infer_instance
    let τ : X ⟶ X := (β_ A A).hom
    let W (ij : P.ι × P.ι) := P.U ij.1 ⊓ τ.left ⁻¹ᵁ P.U ij.2
    have hW (v : X.left) : ∃ ij, v ∈ W ij := by
      obtain ⟨i, hi⟩ := orderedAffineCover_chart_at P v
      obtain ⟨j, hj⟩ := orderedAffineCover_chart_at P (τ.left v)
      exact ⟨(i, j), hi, hj⟩
    obtain ⟨L, hL⟩ := exists_orderedAffineCover_subordinate P W hW
    choose chart hchart using hL
    let R := cechPullbackOfCharts (𝟙 X) P L (fun i => (chart i).1) fun i => by
      rw [Over.id_left]
      exact (hchart i).trans inf_le_left
    let Q := cechPullbackOfCharts τ P L (fun i => (chart i).2) (fun i => (hchart i).trans inf_le_right)
    let C := structureCech_frontBackCup_descends (X := X) (K := L)
    have hflip {p q : X ⟶ A} (F : CechPullback p K P) (G : CechPullback q K P)
        (h : τ ≫ p = q) (n : ℕ) (x : H[A; K; n]) : Q.onH n (F.onH n x) = R.onH n (G.onH n x) := by
      let U := cechPullback_comp F Q
      exact (cechPullback_onH_comp F Q U rfl n x).symm.trans
        (cechPullback_onH_comp G R U (h.trans (Category.id_comp _).symm) n x)
    have hf := hflip D.first D.second (CartesianMonoidalCategory.braiding_hom_fst A A)
    have hg := hflip D.second D.first (CartesianMonoidalCategory.braiding_hom_snd A A)
    have hc := hflip m m (IsCommMonObj.mul_comm A)
    let σ := TensorProduct.comm k H[A; K; 1] H[A; K; 1]
    have hswap : (Q.onH 2).comp J = -((R.onH 2).comp (J.comp σ.toLinearMap)) := by
      apply TensorProduct.ext'
      intro x y
      change Q.onH 2 (J (x ⊗ₜ[k] y)) = -R.onH 2 (J (σ (x ⊗ₜ[k] y)))
      rw [show σ (x ⊗ₜ[k] y) = y ⊗ₜ[k] x from TensorProduct.comm_tmul k H[A; K; 1] H[A; K; 1] x y,
        hJ x y, hJ y x,
        AbelianDeformCohomologyCupProofs.cup_pullback Q D.productCup C 1 1, AbelianDeformCohomologyCupProofs.cup_pullback R D.productCup C 1 1, hf, hg]
      exact cup_degreeOne_swap C _ _
    intro z
    let t := abelianMixedCoproduct D m z
    have he : Q.onH 2 (J t) = R.onH 2 (J t) := by
      change Q.onH 2 (J (abelianMixedCoproduct D m z)) = R.onH 2 (J (abelianMixedCoproduct D m z))
      rw [← hresidual z]
      simp only [map_sub, hc, hf, hg]
      abel
    have hs : Q.onH 2 (J t) = -R.onH 2 (J (σ t)) := LinearMap.congr_fun hswap t
    change σ t = -t
    apply hinj
    apply (structureCech_affineRefinement_bijective_aux X R 2 (by decide)).injective
    rw [map_neg, map_neg, ← he, hs, neg_neg]
  · intro z hz
    have h := hresidual z
    rw [hz, map_zero, sub_eq_zero] at h
    exact abelian_Cech_primitive_degreeTwo_eq_zero D m z ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))

#print axioms abelian_Cech_exteriorSquare_of_orderedKunneth_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
