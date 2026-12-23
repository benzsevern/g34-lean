module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluing
public import HodgeLean.Foundations.Library.Families.AbelianDeformMorphism
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
import all HodgeLean.Foundations.Library.Families.AbelianDeformMorphismProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorLocalComposition
public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Proofs for the quadratic generator obstruction statements. -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "CD[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F

open AbelianDeformCohomology (CechPullback structureCech)
open AbelianDeformPolarisation (Lie tangentPoint)

local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])

private theorem tensor_left_quadratic
    {k W V : Type u} [Field k] [AddCommGroup W] [Module k W]
    [AddCommGroup V] [Module k V] (U : W →ₗ[k] W) (a b : k)
    (hU : ∀ x, U (U x) = b • U x + a • x) :
    let P : W ⊗[k] V →ₗ[k] W ⊗[k] V := TensorProduct.map U LinearMap.id
    ∀ x, P (P x) = b • P x + a • x := by
  dsimp only
  let P : W ⊗[k] V →ₗ[k] W ⊗[k] V := TensorProduct.map U LinearMap.id
  have hP : P.comp P = b • P + a • LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    simp only [P, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, hU, TensorProduct.add_tmul,
      TensorProduct.smul_tmul']
  exact fun x => LinearMap.congr_fun hP x

private theorem tensor_right_quadratic
    {k W V : Type u} [Field k] [AddCommGroup W] [Module k W]
    [AddCommGroup V] [Module k V] (D : V →ₗ[k] V) (a b : k)
    (hD : ∀ x, D (D x) = b • D x + a • x) :
    let P : W ⊗[k] V →ₗ[k] W ⊗[k] V := TensorProduct.map LinearMap.id D
    ∀ x, P (P x) = b • P x + a • x := by
  dsimp only
  let P : W ⊗[k] V →ₗ[k] W ⊗[k] V := TensorProduct.map LinearMap.id D
  have hP : P.comp P = b • P + a • LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    simp only [P, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, hD, TensorProduct.tmul_add,
      TensorProduct.tmul_smul]
  exact fun x => LinearMap.congr_fun hP x

private theorem quadratic_difference_correction
    {k E : Type u} [Field k] [AddCommGroup E] [Module k E]
    (U D : E →ₗ[k] E) (a b r s : k) (hne : r ≠ s) (htrace : r + s = b)
    (hnorm : r * s = -a)
    (hU : ∀ x, U (U x) = b • U x + a • x)
    (hD : ∀ x, D (D x) = b • D x + a • x)
    (o : E) (ho : U o + D o = b • o) :
    ∃ c, o + (U c - D c) = 0 := by
  have hUD : U (D o) = -(a • o) := by
    have h := congrArg U ho
    rw [map_add, map_smul, hU, add_assoc] at h
    exact eq_neg_of_add_eq_zero_right (add_left_cancel (h.trans (add_zero _).symm))
  have hDU : D (U o) = -(a • o) := by
    have h := congrArg D ((add_comm (D o) (U o)).trans ho)
    rw [map_add, map_smul, hD, add_assoc] at h
    exact eq_neg_of_add_eq_zero_right (add_left_cancel (h.trans (add_zero _).symm))
  have hsquare : U (U o - D o) - D (U o - D o) = (r - s)^2 • o := by
    calc
      U (U o - D o) - D (U o - D o) = b • (U o + D o) + (a + a + a + a) • o := by
        simp only [map_sub, hU, hD, hUD, hDU, smul_add, add_smul]
        abel
      _ = (r - s)^2 • o := by
        rw [ho, smul_smul, ← add_smul, ← htrace]
        congr 1
        linear_combination 4 * hnorm
  refine ⟨-((r - s)^2)⁻¹ • (U o - D o), ?_⟩
  rw [map_smul, map_smul, ← smul_sub, hsquare, smul_smul, neg_mul,
    inv_mul_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hne)), neg_smul, one_smul, add_neg_cancel]

private theorem correction_pulls_back
    {C M E : Type u} [AddCommGroup C] [AddCommGroup M] [AddCommGroup E]
    (eC : C ≃+ E) (eM : M ≃+ E) (target source : C → M) (U D : E → E)
    (hcompare : ∀ x, eM (target x) = U (eC x) ∧ eM (source x) = D (eC x))
    (o : M) (c : E) (hc : eM o + (U c - D c) = 0) :
    o + (target (eC.symm c) - source (eC.symm c)) = 0 := by
  apply eM.injective
  have hcomp := hcompare (eC.symm c)
  rw [eC.apply_symm_apply] at hcomp
  rw [map_add, map_sub, map_zero, hcomp.1, hcomp.2]
  exact hc

private theorem orderedAffineCover_of_compact (Y : Scheme.{u}) [CompactSpace Y] :
    Nonempty Y.OrderedAffineCover := by
  classical
  have hx (x : Y) : ∃ U : Y.Opens, IsAffineOpen U ∧ x ∈ U := by
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    exact ⟨U, hU, hx⟩
  choose U hU hmem using hx
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : Y => (U x : Set Y))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hmem x⟩)
  refine ⟨{ «ι» := ↥s
            instLinearOrder := LinearOrder.lift' (Fintype.equivFin ↥s)
              (Fintype.equivFin ↥s).injective
            U := fun i => U i
            isAffineOpen := fun i => hU i
            iSup_eq_top := eq_top_iff.mpr fun x _ => ?_ }⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨his, hxi⟩ := Set.mem_iUnion.mp hi
  exact Opens.mem_iSup.mpr ⟨⟨i, his⟩, hxi⟩

private theorem proper_of_squareZero_marked
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (L : MarkedSmoothLift f π) : IsProper L.g := by
  haveI : IsClosedImmersion σ[π] := IsClosedImmersion.spec_of_surjective _ hπ
  haveI : Surjective σ[π] := by
    have hd : DenseRange (PrimeSpectrum.comap π) :=
      (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical π).2 fun x hx => by
        refine mem_nilradical.mpr ⟨2, ?_⟩
        rw [pow_two]
        have hxx := Ideal.mul_mem_mul hx hx
        rw [hI] at hxx
        exact hxx
    have hc := (PrimeSpectrum.isClosedEmbedding_comap_of_surjective R π hπ).isClosed_range
    have hr := denseRange_iff_closure_range.mp hd
    rw [hc.closure_eq] at hr
    exact ⟨Set.range_eq_univ.mp hr⟩
  obtain ⟨_, _, _, _, proper⟩ :=
    isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective σ[π] L.pullback
  exact proper inferInstance inferInstance

theorem quadratic_generator_cech_degreeOne_operators_aux
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (j : X ⟶ X) [IsMonHom j] {K : X.left.OrderedAffineCover}
    (F : MorphismCover j.left K K) (K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (hj : j.left ≫ (X.hom ≫ σ[(π : R' →+* R)]) = X.hom ≫ σ[(π : R' →+* R)])
    (T : ComparisonMaps j.left hj (RingHom.ker (π : R' →+* R)) F) :
    let X₀ := BC[ρ].obj X
    let j₀ := BC[ρ].map j
    let G₀ := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    let W := (structureCech X₀ K₀).homology 1
    let V := Lie X₀ G₀
    let I := RingHom.ker (π : R' →+* R)
    let E := (W ⊗[k] V) ⊗[k] I
    let C := CD[X.hom; (π : R' →+* R); K]
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    ∃ (eC : C.homology 1 ≃+ E) (eM : M.homology 1 ≃+ E)
      (U : W →ₗ[k] W) (D : V →ₗ[k] V),
      (∀ x : C.homology 1,
        eM ((HomologicalComplex.homologyMap T.target 1).hom x) =
          TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id (eC x) ∧
        eM ((HomologicalComplex.homologyMap T.source 1).hom x) =
          TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id (eC x)) ∧
      (∀ {J₀ : X₀.left.OrderedAffineCover} (P : CechPullback j₀ K₀ J₀)
        (Q : CechPullback (𝟙 X₀) K₀ J₀) (w : W), P.onH 1 w = Q.onH 1 (U w)) ∧
      (∀ v : V, (tangentPoint X₀ G₀ (D v)).val = (tangentPoint X₀ G₀ v).val ≫ j₀.left) ∧
      (∀ a b : ℤ, j ≫ j = j ^ b * (𝟙 X) ^ a →
        (∀ w : W, U (U w) = (b : k) • U w + (a : k) • w) ∧
        (∀ v : V, D (D v) = (b : k) • D v + (a : k) • v)) := by
  classical
  obtain ⟨ops⟩ := degreeOne_endomorphism_operators ρ X K₀
  obtain ⟨eC, coord, hcompare⟩ := invariant_degreeOne_cech_transport π ρ hπ hsmall X K K₀ ops
  have hquadOps : ∀ a b : ℤ, j ≫ j = j ^ b * (𝟙 X) ^ a →
      (∀ w, ops.coherent j (ops.coherent j w) = (b : k) • ops.coherent j w + (a : k) • w) ∧
      (∀ v, ops.lie j (ops.lie j v) = (b : k) • ops.lie j v + (a : k) • v) := by
    intro a b hquad
    have hU := congrArg ops.coherent hquad
    have hD := congrArg ops.lie hquad
    rw [ops.coherent_comp, ops.coherent_mul, ops.coherent_zpow, ops.coherent_zpow,
      ops.coherent_id] at hU
    rw [ops.lie_comp, ops.lie_mul, ops.lie_zpow, ops.lie_zpow, ops.lie_id] at hD
    exact ⟨fun w => by
      simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, Int.cast_smul_eq_zsmul] using LinearMap.congr_fun hU w,
      fun v => by
        simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.id_apply, Int.cast_smul_eq_zsmul] using LinearMap.congr_fun hD v⟩
  exact ⟨eC, coord.equiv j F K₀, ops.coherent j, ops.lie j, hcompare j F hj T,
    ops.coherent_pullback j, ops.lie_tangentPoint j, hquadOps⟩

set_option maxHeartbeats 400000 in
theorem quadratic_generator_cech_defect_relation_aux
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [IsLocalRing R'] [IsArtinianRing R'] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (j : X ⟶ X) [IsMonHom j] (a b : ℤ)
    (hquad : j ≫ j = j ^ b * (𝟙 X) ^ a)
    {K : X.left.OrderedAffineCover} (F : MorphismCover j.left K K)
    (A : LiftAtlas (π : R' →+* R) X.hom K) (e : A.Transitions) (he : e.IsCocycle)
    (L : MarkedSmoothLift X.hom (π : R' →+* R)) (hL : e.Realizes L)
    (K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (hj : j.left ≫ (X.hom ≫ σ[(π : R' →+* R)]) = X.hom ≫ σ[(π : R' →+* R)])
    (T : ComparisonMaps j.left hj (RingHom.ker (π : R' →+* R)) F) :
    let X₀ := BC[ρ].obj X
    let j₀ := BC[ρ].map j
    let G₀ := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    let W := (structureCech X₀ K₀).homology 1
    let V := Lie X₀ G₀
    let I := RingHom.ker (π : R' →+* R)
    let E := (W ⊗[k] V) ⊗[k] I
    let C := CD[X.hom; (π : R' →+* R); K]
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    ∃ (eC : C.homology 1 ≃+ E) (eM : M.homology 1 ≃+ E)
      (U : W →ₗ[k] W) (D : V →ₗ[k] V),
      (∀ x : C.homology 1,
        eM ((HomologicalComplex.homologyMap T.target 1).hom x) =
          TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id (eC x) ∧
        eM ((HomologicalComplex.homologyMap T.source 1).hom x) =
          TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id (eC x)) ∧
      (∀ {J₀ : X₀.left.OrderedAffineCover} (P : CechPullback j₀ K₀ J₀)
        (Q : CechPullback (𝟙 X₀) K₀ J₀) (w : W), P.onH 1 w = Q.onH 1 (U w)) ∧
      (∀ v : V, (tangentPoint X₀ G₀ (D v)).val = (tangentPoint X₀ G₀ v).val ≫ j₀.left) ∧
      (∀ a b : ℤ, j ≫ j = j ^ b * (𝟙 X) ^ a →
        (∀ w : W, U (U w) = (b : k) • U w + (a : k) • w) ∧
        (∀ v : V, D (D v) = (b : k) • D v + (a : k) • v)) ∧
      (∀ (m : LocalMaps j.left F A A) (z : M.cycles 1),
        m.RepresentsDefect e e ((M.iCycles 1).hom z) →
          let o := eM ((M.homologyπ 1).hom z)
          TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id o +
            TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id o = (b : k) • o) := by
  classical
  obtain ⟨ops⟩ := degreeOne_endomorphism_operators ρ X K₀
  obtain ⟨eC, coord, hcompare⟩ := invariant_degreeOne_cech_transport π ρ hπ hsmall X K K₀ ops
  have hquadOps : ∀ a b : ℤ, j ≫ j = j ^ b * (𝟙 X) ^ a →
      (∀ w, ops.coherent j (ops.coherent j w) = (b : k) • ops.coherent j w + (a : k) • w) ∧
      (∀ v, ops.lie j (ops.lie j v) = (b : k) • ops.lie j v + (a : k) • v) := by
    intro a b hquad
    have hU := congrArg ops.coherent hquad
    have hD := congrArg ops.lie hquad
    rw [ops.coherent_comp, ops.coherent_mul, ops.coherent_zpow, ops.coherent_zpow,
      ops.coherent_id] at hU
    rw [ops.lie_comp, ops.lie_mul, ops.lie_zpow, ops.lie_zpow, ops.lie_id] at hD
    exact ⟨fun w => by
      simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, Int.cast_smul_eq_zsmul] using LinearMap.congr_fun hU w,
      fun v => by
        simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.id_apply, Int.cast_smul_eq_zsmul] using LinearMap.congr_fun hD v⟩
  refine ⟨eC, coord.equiv j F K₀, ops.coherent j, ops.lie j, hcompare j F hj T,
    ops.coherent_pullback j, ops.lie_tangentPoint j, hquadOps, ?_⟩
  intro m z hz
  let q : R' →+* R := π
  have hker : RingHom.ker q ≤ RingHom.ker (ρ.comp π : R' →+* k) := by
    intro x hx
    change ρ (π x) = 0
    rw [show π x = 0 from hx, map_zero]
  have hI : RingHom.ker q * RingHom.ker q = ⊥ :=
    le_bot_iff.mp ((Ideal.mul_mono le_rfl hker).trans_eq hsmall)
  have hcover := nonempty_morphismCover j.left F.cover F.cover
  obtain ⟨H⟩ := hcover
  let J : MorphismCover (j ≫ j).left K K := compositeMorphismCover F F H
  let m' : LocalMaps (j ≫ j).left J A A := compositeLocalMaps H e m
  have hex := exists_compositeDefect (π := q) (f := X.hom) (j := j.left) (F := F) (A := A)
    hπ hI (Over.w j) H e he L hL m
  obtain ⟨z', hz'⟩ := hex
  have hc := invariant_degreeOne_composite_defect π ρ hπ hsmall X K₀ ops j F H coord
    A e he L hL m z hz m' z' hz'
  have hadd := invariant_degreeOne_defect_additive π ρ hπ hsmall X K₀ coord A e he L hL
  obtain ⟨o, ho_id, ho⟩ := hadd
  have hquadratic : o (Additive.ofMul (j ≫ j)) = (b : k) • o (Additive.ofMul j) := by
    calc
      _ = o (Additive.ofMul (j ^ b * (𝟙 X) ^ a)) :=
        congrArg (fun f : X ⟶ X => o (Additive.ofMul f)) hquad
      _ = _ := by
        let x : Additive (X ⟶ X) := Additive.ofMul j
        let idMap : Additive (X ⟶ X) := Additive.ofMul (𝟙 X)
        change o (b • x + a • idMap) = (b : k) • o x
        have hzero : a • o idMap = 0 := (congrArg (a • ·) ho_id).trans (smul_zero a)
        calc
          _ = o (b • x) + o (a • idMap) := map_add o (b • x) (a • idMap)
          _ = b • o x + 0 :=
            congrArg₂ (· + ·) (map_zsmul o b x) ((map_zsmul o a idMap).trans hzero)
          _ = (b : k) • o x := (add_zero (b • o x)).trans (Int.cast_smul_eq_zsmul k b (o x)).symm
  have h₁ := ho j F m z hz
  have h₂ := ho (j ≫ j) J m' z' hz'
  exact hc.symm.trans (h₂.symm.trans (hquadratic.trans (congrArg (fun y => (b : k) • y) h₁)))

set_option maxHeartbeats 400000 in
theorem quadratic_generator_obstruction_eq_zero_after_twist_aux
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [IsLocalRing R'] [IsArtinianRing R'] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (j : X ⟶ X) [IsMonHom j] (a b : ℤ)
    (hquad : j ≫ j = j ^ b * (𝟙 X) ^ a)
    (leftRoot rightRoot : k) (hne : leftRoot ≠ rightRoot) (htrace : leftRoot + rightRoot = (b : k))
    (hnorm : leftRoot * rightRoot = -(a : k))
    {K : X.left.OrderedAffineCover} (F : MorphismCover j.left K K)
    (A : LiftAtlas (π : R' →+* R) X.hom K) (e : A.Transitions) (he : e.IsCocycle)
    (L : MarkedSmoothLift X.hom (π : R' →+* R)) (hL : e.Realizes L) :
    let C := CD[X.hom; (π : R' →+* R); K]
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    ∃ (ξ : C.cycles 1) (e' : A.Transitions) (L' : MarkedSmoothLift X.hom (π : R' →+* R)),
      e.ChangesBy e' ξ ∧ e'.IsCocycle ∧ e'.Realizes L' ∧ IsProper L'.g ∧
      (∃ (m : LocalMaps j.left F A A) (z : M.cycles 1),
        m.RepresentsDefect e' e' ((M.iCycles 1).hom z) ∧ (M.homologyπ 1).hom z = 0) ∧
      Nonempty (MarkedMorphism j.left L' L') := by
  classical
  let q : R' →+* R := π
  have hker : RingHom.ker q ≤ RingHom.ker (ρ.comp π : R' →+* k) := by
    intro x hx
    change ρ (π x) = 0
    rw [show π x = 0 from hx, map_zero]
  have hI : RingHom.ker q * RingHom.ker q = ⊥ :=
    le_bot_iff.mp ((Ideal.mul_mono le_rfl hker).trans_eq hsmall)
  have hj : j.left ≫ X.hom = X.hom := Over.w j
  let hbase : j.left ≫ (X.hom ≫ σ[q]) = X.hom ≫ σ[q] :=
    (Category.assoc j.left X.hom σ[q]).symm.trans (congrArg (· ≫ σ[q]) hj)
  obtain ⟨ze, hze, _, _⟩ := smooth_lift_obstruction_eq_zero_iff q hπ hI X.hom A e
  obtain ⟨T, m, _, _, _, _⟩ :=
    scheme_obstruction_natural_for_morphism q hπ hI X.hom X.hom j.left hj F A A e e ze ze hze hze
  obtain ⟨_, _, hclass, _⟩ :=
    morphism_lift_obstruction_eq_zero_iff q hπ hI X.hom X.hom j.left hj F A A e e he he L L hL hL
  obtain ⟨z, hz⟩ := (hclass m).1
  let X₀ := BC[ρ].obj X
  haveI : CompactSpace X₀.left := by
    change CompactSpace ↑(Limits.pullback X.hom σ[AlgHom.toRingHom ρ] : Scheme.{u})
    infer_instance
  obtain ⟨K₀⟩ := orderedAffineCover_of_compact X₀.left
  obtain ⟨eC, eM, U, D, hcompare, _, _, hquadratic, hdefect⟩ :=
    quadratic_generator_cech_defect_relation_aux π ρ hπ hsmall X j a b hquad F A e he L hL K₀ hbase T
  obtain ⟨hU, hD⟩ := hquadratic a b hquad
  let G₀ := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
    (Functor.grpObjObj (F := BC[ρ]) (G := X))
  let W := (structureCech X₀ K₀).homology 1
  let V := Lie X₀ G₀
  let E := (W ⊗[k] V) ⊗[k] RingHom.ker q
  let U₀ : W ⊗[k] V →ₗ[k] W ⊗[k] V := TensorProduct.map U LinearMap.id
  let D₀ : W ⊗[k] V →ₗ[k] W ⊗[k] V := TensorProduct.map LinearMap.id D
  let U₁ : E →ₗ[k] E := TensorProduct.map U₀ LinearMap.id
  let D₁ : E →ₗ[k] E := TensorProduct.map D₀ LinearMap.id
  have hU₁ : ∀ x, U₁ (U₁ x) = (b : k) • U₁ x + (a : k) • x :=
    tensor_left_quadratic U₀ _ _ (tensor_left_quadratic U _ _ hU)
  have hD₁ : ∀ x, D₁ (D₁ x) = (b : k) • D₁ x + (a : k) • x :=
    tensor_left_quadratic D₀ _ _ (tensor_right_quadratic D _ _ hD)
  let C := CD[X.hom; q; K]
  let M := CM[X.hom; q; j.left; F]
  let target : C.homology 1 → M.homology 1 := (HomologicalComplex.homologyMap T.target 1).hom
  let source : C.homology 1 → M.homology 1 := (HomologicalComplex.homologyMap T.source 1).hom
  let o := eM ((M.homologyπ 1).hom z)
  have ho : U₁ o + D₁ o = (b : k) • o := hdefect m z hz
  obtain ⟨c, hc⟩ :=
    quadratic_difference_correction U₁ D₁ (a : k) (b : k) leftRoot rightRoot
      hne htrace hnorm hU₁ hD₁ o ho
  have hcancel : (M.homologyπ 1).hom z + (target (eC.symm c) - source (eC.symm c)) = 0 :=
    correction_pulls_back eC eM target source U₁ D₁ hcompare _ c hc
  obtain ⟨ξ, e', L', hξ, hchange, he', hL'⟩ :=
    smooth_lift_twist_by_H1 q hπ hI X.hom A e he (eC.symm c)
  obtain ⟨z', hz', _, hz'class⟩ :=
    morphism_lift_obstruction_twist q hπ hI X.hom X.hom j.left hj F A A he he m
      ξ ξ hchange hchange z hz T
  have hz'₀ : (M.homologyπ 1).hom z' = 0 := by
    calc
      (M.homologyπ 1).hom z' =
          (M.homologyπ 1).hom z + (target ((C.homologyπ 1).hom ξ) -
            source ((C.homologyπ 1).hom ξ)) := hz'class
      _ = (M.homologyπ 1).hom z + (target (eC.symm c) - source (eC.symm c)) :=
        congrArg (fun x : C.homology 1 => (M.homologyπ 1).hom z + (target x - source x)) hξ
      _ = 0 := hcancel
  obtain ⟨_, o', hclass', lifts⟩ :=
    morphism_lift_obstruction_eq_zero_iff q hπ hI X.hom X.hom j.left hj F A A e' e' he' he'
      L' L' hL' hL'
  have ho' : o' = 0 := (((hclass' m).2 z' hz').symm.trans hz'₀)
  exact ⟨ξ, e', L', hchange, he', hL', proper_of_squareZero_marked q hπ hI X.hom L',
    ⟨m, z', hz', hz'₀⟩, lifts.mp ho'⟩

#print axioms quadratic_generator_cech_degreeOne_operators_aux
#print axioms quadratic_generator_cech_defect_relation_aux
#print axioms quadratic_generator_obstruction_eq_zero_after_twist_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
