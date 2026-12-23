module

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodCubeOverlapDefs
public import HodgeLean.Foundations.Library.Families.ThetaAmpleModel
public import HodgeLean.Foundations.Library.Families.ThetaCubeProjective
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceComparison

import all HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorusDefs
import HodgeLean.Foundations.Program.PrymVariationFramesTransport
import HodgeLean.Foundations.Program.TorusAlgebraizationB56Assembly
import HodgeLean.Foundations.Program.SchoenPolynomialProjectivePermutations
import HodgeLean.Foundations.AbelianQuotient.IntegralInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The marked cover with its cubic basis and the pointwise comparison of projective maps. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers
open HodgeLean.Foundations.AbelianQuotient HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Program.G34Native.G34GraphMarkedThetaModel

local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)
local notation "Λ₀" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "E₀" => weil_period_E (weil_period_diag 3 1)
local notation "Cover" => ((Fin 4 ⊕ Fin 4) → ℂ)
local notation "graphPoint" => fun m v ↦
  theta m (QuotientAddGroup.mk (Submodule.mkQ (filtration m) (graphQuotientLift v)))

private def graphCoordinatesEquiv (m : wtr_Domain 4) :
    Cover ≃ₗ[ℂ] b5_V Λ₀ (filtration m) := by
  let F : Submodule ℂ (ℂ ⊗[ℤ] Λ₀) := filtration m
  have hsurj : Function.Surjective (graphThetaCoordinates m) := by
    intro w
    let coord := b2_coord ((ℂ ⊗[ℤ] Λ₀) ⧸ F)
    obtain ⟨a, ha⟩ := F.mkQ_surjective (coord.symm w)
    let v := graphQuotientCoordinates m a
    have hv : F.mkQ a = F.mkQ (graphQuotientLift v) :=
      (Submodule.Quotient.eq F).mpr (graphQuotientCoordinates_remainder_mem m a)
    exact ⟨v, (congrArg coord (hv.symm.trans ha)).trans (coord.apply_symm_apply w)⟩
  have hd : Module.finrank ℂ ((ℂ ⊗[ℤ] Λ₀) ⧸ F) = 8 := by
    have hr : 2 * Module.finrank ℂ ((ℂ ⊗[ℤ] Λ₀) ⧸ F) = Module.finrank ℤ Λ₀ :=
      b2_two_mul_finrank F (graphPolarization_weightOne m)
    have hΛ : Module.finrank ℤ Λ₀ = 16 := by
      simp only [weil_period_lattice_rank, Fintype.card_sum, Fintype.card_fin]
    omega
  have heq : Module.finrank ℂ Cover = Module.finrank ℂ (b5_V Λ₀ F) := by
    change Module.finrank ℂ Cover =
      Module.finrank ℂ (Fin (Module.finrank ℂ ((ℂ ⊗[ℤ] Λ₀) ⧸ F)) → ℂ)
    rw [hd, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_sum, Fintype.card_fin]
  exact LinearEquiv.ofBijective (graphThetaCoordinates m)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsurj, hsurj⟩

private def markedQuotientCoordinates {r : ℕ} (ν : Λ₀ ≃ₗ[ℤ] (Fin r → ℤ))
    (F₀ : Submodule ℂ (ℂ ⊗[ℤ] Λ₀)) :
    let F := F₀.comap (ν.symm.toLinearMap.baseChange ℂ)
    b5_V (Fin r → ℤ) F ≃ₗ[ℂ] b5_V Λ₀ F₀ := by
  let B := ν.symm.baseChange ℤ ℂ
  let F := F₀.comap B.toLinearMap
  let f := F.mapQ F₀ B.toLinearMap le_rfl
  have hq : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨v, rfl⟩ := F.mkQ_surjective x
      obtain ⟨w, rfl⟩ := F.mkQ_surjective y
      change F₀.mkQ (B v) = F₀.mkQ (B w) at h
      apply (Submodule.Quotient.eq F).mpr
      change B (v - w) ∈ F₀
      rw [map_sub]
      exact (Submodule.Quotient.eq F₀).mp h
    · intro w
      obtain ⟨v, rfl⟩ := F₀.mkQ_surjective w
      obtain ⟨x, rfl⟩ := B.surjective v
      exact ⟨F.mkQ x, rfl⟩
  exact (b2_coord _).symm.trans ((LinearEquiv.ofBijective f hq).trans (b2_coord _))

private theorem markedQuotientCoordinates_mkQ {r : ℕ}
    (ν : Λ₀ ≃ₗ[ℤ] (Fin r → ℤ)) (F₀ : Submodule ℂ (ℂ ⊗[ℤ] Λ₀))
    (v : ℂ ⊗[ℤ] (Fin r → ℤ)) :
    let F := F₀.comap (ν.symm.toLinearMap.baseChange ℂ)
    markedQuotientCoordinates ν F₀ (b2_coord _ (F.mkQ v)) =
      b2_coord _ (F₀.mkQ ((ν.symm.baseChange ℤ ℂ) v)) := by
  let B := ν.symm.baseChange ℤ ℂ
  let F := F₀.comap B.toLinearMap
  change b2_coord _ (F.mapQ F₀ B.toLinearMap le_rfl
    ((b2_coord _).symm ((b2_coord _) (F.mkQ v)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private theorem markedQuotientCoordinates_lattice {r : ℕ}
    (ν : Λ₀ ≃ₗ[ℤ] (Fin r → ℤ)) (F₀ : Submodule ℂ (ℂ ⊗[ℤ] Λ₀)) (l : Fin r → ℤ) :
    let F := F₀.comap (ν.symm.toLinearMap.baseChange ℂ)
    markedQuotientCoordinates ν F₀ (b5_lattice (Fin r → ℤ) F l) =
      b5_lattice Λ₀ F₀ (ν.symm l) := by
  let F := F₀.comap (ν.symm.toLinearMap.baseChange ℂ)
  change markedQuotientCoordinates ν F₀ (b2_coord _ (F.mkQ (1 ⊗ₜ[ℤ] l))) =
    b2_coord _ (F₀.mkQ (1 ⊗ₜ[ℤ] ν.symm l))
  rw [markedQuotientCoordinates_mkQ]
  rfl

private theorem marking_preserves_chi {r : ℕ}
    (hr : Module.finrank ℤ Λ₀ = Module.finrank ℤ (Fin r → ℤ)) :
    let ν := (Module.finBasis ℤ Λ₀).equiv (Module.finBasis ℤ (Fin r → ℤ)) (finCongr hr)
    let Q := (E₀).compl₁₂ ν.symm.toLinearMap ν.symm.toLinearMap
    ∀ l, b5_chi (Fin r → ℤ) Q (ν l) = b5_chi Λ₀ E₀ l := by
  let B := Module.finBasis ℤ Λ₀
  let B' := Module.finBasis ℤ (Fin r → ℤ)
  let E := finCongr hr
  let ν := B.equiv B' E
  let Q := (E₀).compl₁₂ ν.symm.toLinearMap ν.symm.toLinearMap
  change ∀ l : Λ₀, b5_chi (Fin r → ℤ) Q (ν l) = b5_chi Λ₀ E₀ l
  intro l
  have hrepr (i : Fin (Module.finrank ℤ Λ₀)) : B'.repr (ν l) (E i) = B.repr l i := by
    have h : (B'.reindex E.symm).repr (ν l) = B.repr l :=
      (B'.reindex E.symm).repr.apply_symm_apply _
    have hi := congrArg (fun a ↦ a i) h
    simpa only [Module.Basis.repr_reindex_apply, Equiv.symm_symm] using hi
  have hQ (i j : Fin (Module.finrank ℤ Λ₀)) : Q (B' (E i)) (B' (E j)) = E₀ (B i) (B j) := by
    rw [← B.equiv_apply i B' E, ← B.equiv_apply j B' E]
    change E₀ (ν.symm (ν (B i))) (ν.symm (ν (B j))) = _
    rw [ν.symm_apply_apply, ν.symm_apply_apply]
  change Circle.exp (Real.pi * b5_refinement (Fin r → ℤ) Q (ν l)) =
    Circle.exp (Real.pi * b5_refinement Λ₀ E₀ l)
  apply congrArg (fun k : ℤ ↦ Circle.exp (Real.pi * k))
  unfold b5_refinement
  symm
  refine Fintype.sum_equiv E _ _ fun i ↦ ?_
  refine Fintype.sum_equiv E _ _ fun j ↦ ?_
  have hij : E i < E j ↔ i < j := Fin.cast_lt_cast hr
  change (if i < j then B.repr l i * B.repr l j * E₀ (B i) (B j) else 0) =
    (if E i < E j then B'.repr (ν l) (E i) * B'.repr (ν l) (E j) * Q (B' (E i)) (B' (E j))
      else 0)
  simp only [hij, hrepr i, hrepr j, hQ i j]

private theorem mkQ_lift_eq (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (W : b2_IsWeightOne Λ F) (z : b5_V Λ F) :
    F.mkQ (b5_lift Λ F W z) = (b2_coord _).symm z := by
  let e := F.quotientEquivOfIsCompl (b2_conjSubmodule Λ F) W
  change e.symm (e ((b2_coord _).symm z)) = _
  exact e.symm_apply_apply _

private theorem marked_lift_eq {r : ℕ}
    (ν : Λ₀ ≃ₗ[ℤ] (Fin r → ℤ)) (F₀ : Submodule ℂ (ℂ ⊗[ℤ] Λ₀))
    (W₀ : b2_IsWeightOne Λ₀ F₀) :
    let F := F₀.comap (ν.symm.toLinearMap.baseChange ℂ)
    ∀ (W : b2_IsWeightOne (Fin r → ℤ) F) (z : b5_V (Fin r → ℤ) F),
      (ν.symm.baseChange ℤ ℂ) (b5_lift (Fin r → ℤ) F W z) =
        b5_lift Λ₀ F₀ W₀ (markedQuotientCoordinates ν F₀ z) := by
  let B := ν.symm.baseChange ℤ ℂ
  let f := ν.symm.toLinearMap.baseChange ℂ
  let F := F₀.comap f
  let C := markedQuotientCoordinates ν F₀
  change ∀ (W : b2_IsWeightOne (Fin r → ℤ) F) (z : b5_V (Fin r → ℤ) F),
    B (b5_lift (Fin r → ℤ) F W z) =
      b5_lift Λ₀ F₀ W₀ (markedQuotientCoordinates ν F₀ z)
  intro W z
  let v := b5_lift (Fin r → ℤ) F W z
  let w := b5_lift Λ₀ F₀ W₀ (C z)
  have hv : B v ∈ b2_conjSubmodule Λ₀ F₀ := by
    have h := Submodule.mem_map_of_mem (f := f)
      (b5_lift_mem_conj (Fin r → ℤ) F W z)
    change B v ∈ (b2_conjSubmodule (Fin r → ℤ) F).map (ν.symm.toLinearMap.baseChange ℂ) at h
    rw [b63e_conjSubmodule_map] at h
    have hF : F.map (ν.symm.toLinearMap.baseChange ℂ) = F₀ :=
      Submodule.map_comap_eq_of_surjective (f := f) B.surjective F₀
    rw [hF] at h
    exact h
  have hw : w ∈ b2_conjSubmodule Λ₀ F₀ := b5_lift_mem_conj Λ₀ F₀ W₀ (C z)
  have hq : F₀.mkQ (B v) = F₀.mkQ w := by
    let coord := b2_coord ((ℂ ⊗[ℤ] (Fin r → ℤ)) ⧸ F)
    let coord₀ := b2_coord ((ℂ ⊗[ℤ] Λ₀) ⧸ F₀)
    have hvQ : coord (F.mkQ v) = z :=
      (congrArg coord (mkQ_lift_eq (Fin r → ℤ) F W z)).trans (coord.apply_symm_apply z)
    have hwQ : coord₀ (F₀.mkQ w) = C z :=
      (congrArg coord₀ (mkQ_lift_eq Λ₀ F₀ W₀ (C z))).trans (coord₀.apply_symm_apply (C z))
    apply coord₀.injective
    calc
      coord₀ (F₀.mkQ (B v)) = C (coord (F.mkQ v)) :=
        (markedQuotientCoordinates_mkQ ν F₀ v).symm
      _ = C z := congrArg C hvQ
      _ = coord₀ (F₀.mkQ w) := hwQ.symm
  have hmem : B v - w ∈ F₀ ⊓ b2_conjSubmodule Λ₀ F₀ :=
    ⟨(Submodule.Quotient.eq F₀).mp hq, sub_mem hv hw⟩
  rw [W₀.inf_eq_bot] at hmem
  exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp hmem)

private theorem marked_factor_eq {r : ℕ}
    (ν : Λ₀ ≃ₗ[ℤ] (Fin r → ℤ)) (F₀ : Submodule ℂ (ℂ ⊗[ℤ] Λ₀))
    (W₀ : b2_IsWeightOne Λ₀ F₀)
    (hχ : ∀ l, b5_chi (Fin r → ℤ) ((E₀).compl₁₂ ν.symm.toLinearMap ν.symm.toLinearMap) l =
      b5_chi Λ₀ E₀ (ν.symm l)) :
    let F := F₀.comap (ν.symm.toLinearMap.baseChange ℂ)
    ∀ (W : b2_IsWeightOne (Fin r → ℤ) F) (l : Fin r → ℤ) (z : b5_V (Fin r → ℤ) F),
      b5_factor (Fin r → ℤ) F W ((E₀).compl₁₂ ν.symm.toLinearMap ν.symm.toLinearMap) l z =
        b5_factor Λ₀ F₀ W₀ E₀ (ν.symm l) (markedQuotientCoordinates ν F₀ z) := by
  let B := ν.symm.baseChange ℤ ℂ
  let F := F₀.comap B.toLinearMap
  let Q := (E₀).compl₁₂ ν.symm.toLinearMap ν.symm.toLinearMap
  let C := markedQuotientCoordinates ν F₀
  change ∀ (W : b2_IsWeightOne (Fin r → ℤ) F) (l : Fin r → ℤ) (z : b5_V (Fin r → ℤ) F),
    b5_factor (Fin r → ℤ) F W Q l z = b5_factor Λ₀ F₀ W₀ E₀ (ν.symm l) (C z)
  intro W l z
  have hH (x y : b5_V (Fin r → ℤ) F) :
      b5_H (Fin r → ℤ) F W Q x y = b5_H Λ₀ F₀ W₀ E₀ (C x) (C y) := by
    have hb (a b : ℂ ⊗[ℤ] (Fin r → ℤ)) :
        LinearMap.BilinForm.baseChange ℂ Q a b =
          LinearMap.BilinForm.baseChange ℂ E₀ (B a) (B b) :=
      b2a_baseChange_compl E₀ ν.symm.toAddMonoidHom a b
    have hc (a : ℂ ⊗[ℤ] (Fin r → ℤ)) : B (b2_conj _ a) = b2_conj _ (B a) :=
      (b2a_conj_cplxMap ν.symm.toAddMonoidHom a).symm
    have hlift (w : b5_V (Fin r → ℤ) F) :
        B (b5_lift (Fin r → ℤ) F W w) = b5_lift Λ₀ F₀ W₀ (C w) :=
      marked_lift_eq ν F₀ W₀ W w
    unfold b5_H
    rw [hb, hc, hlift x, hlift y]
  have hchi : b5_chi (Fin r → ℤ) Q l = b5_chi Λ₀ E₀ (ν.symm l) := hχ l
  have hlattice : C (b5_lattice (Fin r → ℤ) F l) = b5_lattice Λ₀ F₀ (ν.symm l) :=
    markedQuotientCoordinates_lattice ν F₀ l
  simp only [b5_factor, hchi, hH, hlattice]

private def markedSectionsEquiv {r : ℕ} (F₀ : Submodule ℂ (ℂ ⊗[ℤ] Λ₀))
    (W₀ : b2_IsWeightOne Λ₀ F₀) (ν : Λ₀ ≃ₗ[ℤ] (Fin r → ℤ))
    (hχ : ∀ l, b5_chi (Fin r → ℤ) ((E₀).compl₁₂ ν.symm.toLinearMap ν.symm.toLinearMap) l =
      b5_chi Λ₀ E₀ (ν.symm l)) :
    let F := F₀.comap (ν.symm.toLinearMap.baseChange ℂ)
    let W := b63e_weightOne_comap ν.symm F₀ W₀
    b5_sections Λ₀ F₀ W₀ E₀ 3 ≃ₗ[ℂ]
      b5_sections (Fin r → ℤ) F W ((E₀).compl₁₂ ν.symm.toLinearMap ν.symm.toLinearMap) 3 := by
  let F := F₀.comap (ν.symm.toLinearMap.baseChange ℂ)
  let W := b63e_weightOne_comap ν.symm F₀ W₀
  let C := markedQuotientCoordinates ν F₀
  have hperiod (a : Λ₀) : C.symm (b5_lattice Λ₀ F₀ a) = b5_lattice (Fin r → ℤ) F (ν a) := by
    apply C.injective
    rw [C.apply_symm_apply]
    have h := markedQuotientCoordinates_lattice ν F₀ (ν a)
    rw [ν.symm_apply_apply] at h
    exact h.symm
  refine {
    toFun := fun s ↦ ⟨s.val ∘ C, s.property.1.comp C.toContinuousLinearEquiv.differentiable, ?_⟩
    invFun := fun s ↦ ⟨s.val ∘ C.symm, s.property.1.comp C.symm.toContinuousLinearEquiv.differentiable, ?_⟩
    left_inv := fun s ↦ Subtype.ext (funext fun z ↦ congrArg s.val (C.apply_symm_apply z))
    right_inv := fun s ↦ Subtype.ext (funext fun z ↦ congrArg s.val (C.symm_apply_apply z))
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  · intro l z
    change _ = b5_factor (Fin r → ℤ) F W _ l z ^ 3 * s.val (C z)
    change s.val (C (z + b5_lattice (Fin r → ℤ) F l)) = _
    rw [map_add, markedQuotientCoordinates_lattice ν F₀, s.property.2, marked_factor_eq ν F₀ W₀ hχ W]
  · intro l z
    change s.val (C.symm (z + b5_lattice Λ₀ F₀ l)) =
      b5_factor Λ₀ F₀ W₀ E₀ l z ^ 3 * s.val (C.symm z)
    rw [map_add, hperiod, s.property.2, marked_factor_eq ν F₀ W₀ hχ W,
      ν.symm_apply_apply, C.apply_symm_apply]

private def nativeThetaCover (m : wtr_Domain 4) :
    b5_V Λ₀ (filtration m) → ComplexPoint X[m] :=
  theta m ∘ b2_torusCover Λ₀ (filtration m)

private theorem nativeThetaCover_graph (m : wtr_Domain 4) (v : Cover) :
    nativeThetaCover m (graphThetaCoordinates m v) = graphPoint m v := by
  change theta m (QuotientAddGroup.mk
    ((b2_coord ((ℂ ⊗[ℤ] Λ₀) ⧸ filtration m)).symm
      ((b2_coord _) ((filtration m).mkQ (graphQuotientLift v))))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem holomorphicOn_cover_iff {P V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (q : V → P) (shift : Λ₀ → V) (hshift : ∀ l z, q z = q (z + shift l))
    (U : Set P) (s : U → ℂ) :
    (∃ g : V → ℂ, DifferentiableOn ℂ g (q ⁻¹' U) ∧
      (∀ l z, q z ∈ U → g (z + shift l) = g z) ∧
      ∀ z : q ⁻¹' U, g z = s ⟨q z, z.2⟩) ↔
      (fun z : q ⁻¹' U ↦ s ⟨q z, z.2⟩) ∈ holomorphicOn (q ⁻¹' U) := by
  constructor
  · rintro ⟨g, hg, _, hval⟩
    exact ⟨g, hg, fun z ↦ (hval z).symm⟩
  · rintro ⟨g, hg, hval⟩
    refine ⟨g, hg, ?_, fun z ↦ (hval z).symm⟩
    intro l z hz
    have hw : q (z + shift l) ∈ U := by
      rw [← hshift l z]
      exact hz
    have hp : (⟨q (z + shift l), hw⟩ : U) = ⟨q z, hz⟩ :=
      Subtype.ext (hshift l z).symm
    exact (hval ⟨z + shift l, hw⟩).symm.trans
      ((congrArg s hp).trans (hval ⟨z, hz⟩))

private theorem thetaModelCover_holomorphic (F : Submodule ℂ (ℂ ⊗[ℤ] Λ₀))
    (W : b2_IsWeightOne Λ₀ F) (R : b2_IsRiemannForm Λ₀ F E₀)
    (U : TopologicalSpace.Opens (ComplexPoint (b5_model Λ₀ F W E₀))) (s : U → ℂ) :
    letI : Smooth (b5_model Λ₀ F W E₀).hom := b5_smooth Λ₀ F W E₀ R
    letI : IsProjective (b5_model Λ₀ F W E₀).hom := b5_projective Λ₀ F W E₀ R
    let q := b5_thetaCover Λ₀ F W E₀ R
    (f4_analytification (b5_model Λ₀ F W E₀)).IsHolFun s ↔
      (fun z : q ⁻¹' (U : Set (ComplexPoint (b5_model Λ₀ F W E₀))) ↦
        s ⟨q z, z.2⟩) ∈ holomorphicOn (q ⁻¹' U) := by
  have h := (b5_theta_holomorphicFunctions Λ₀ F W E₀ R).2.2 U s
  have hdescend := holomorphicOn_cover_iff (b5_thetaCover Λ₀ F W E₀ R) (b5_lattice Λ₀ F)
    (b54_thetaCover_translate Λ₀ F W E₀ R) U.1 s
  exact h.trans hdescend

set_option maxHeartbeats 400000 in
private theorem nativeThetaCover_holomorphic (m : wtr_Domain 4) :
    ∀ (U : TopologicalSpace.Opens (ComplexPoint X[m])) (s : U → ℂ),
      (f4_analytification X[m]).IsHolFun s ↔
        (fun z : nativeThetaCover m ⁻¹' (U : Set (ComplexPoint X[m])) ↦
          s ⟨nativeThetaCover m z, z.2⟩) ∈ holomorphicOn (nativeThetaCover m ⁻¹' U) := by
  let F : Submodule ℂ (ℂ ⊗[ℤ] Λ₀) := filtration m
  let W := graphPolarization_weightOne m
  let R := graphPolarization_riemann m
  let thetaFor (fibres : wtr_Domain 4 → wtr_Variety 4)
      (h : fibres = weil_period_fibre 3 1 (by norm_num)) :
      b2_fiberTorus (B := wtr_Domain 4) latticeSystem filtration m ≃ₜ
        ComplexPoint (fibres m).X := by
    rw [h]
    exact b5_thetaEquiv Λ₀ F W E₀ R
  let coverFor (fibres : wtr_Domain 4 → wtr_Variety 4)
      (h : fibres = weil_period_fibre 3 1 (by norm_num)) :
      b5_V Λ₀ F → ComplexPoint (fibres m).X :=
    thetaFor fibres h ∘ b2_torusCover Λ₀ F
  suffices h : ∀ (fibres : wtr_Domain 4 → wtr_Variety 4)
      (hfibre : fibres = weil_period_fibre 3 1 (by norm_num))
      (U : TopologicalSpace.Opens (ComplexPoint (fibres m).X)) (s : U → ℂ),
      (f4_analytification (fibres m).X).IsHolFun s ↔
        (fun z : coverFor fibres hfibre ⁻¹' (U : Set (ComplexPoint (fibres m).X)) ↦
          s ⟨coverFor fibres hfibre z, z.2⟩) ∈ holomorphicOn (coverFor fibres hfibre ⁻¹' U) by
    exact h _ boundary_g34_universalFamily_fibres
  intro fibres hfibre
  subst fibres
  have hcover : coverFor _ rfl = b5_thetaCover Λ₀ F W E₀ R :=
    funext (b56_cover_of _ _ (b5_theta_descent Λ₀ F W E₀ R))
  rw [hcover]
  intro U s
  exact thetaModelCover_holomorphic F W R U s

private theorem holomorphicOn_cover_comp {P V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (q : V → P) (C : W ≃L[ℂ] V) (U : Set P) (s : U → ℂ) :
    (fun z : q ⁻¹' U ↦ s ⟨q z, z.2⟩) ∈ holomorphicOn (q ⁻¹' U) ↔
      (fun z : (q ∘ C) ⁻¹' U ↦ s ⟨(q ∘ C) z, z.2⟩) ∈ holomorphicOn ((q ∘ C) ⁻¹' U) := by
  constructor
  · rintro ⟨g, hg, hval⟩
    exact ⟨g ∘ C, hg.comp C.differentiable.differentiableOn
      (fun _ hz ↦ hz), fun z ↦ hval ⟨C z, z.2⟩⟩
  · rintro ⟨g, hg, hval⟩
    have hm (z : q ⁻¹' U) : C.symm z ∈ (q ∘ C) ⁻¹' U := by
      change q (C (C.symm z)) ∈ U
      rw [C.apply_symm_apply]
      exact z.2
    refine ⟨g ∘ C.symm, hg.comp C.symm.differentiable.differentiableOn
      (fun z hz ↦ hm ⟨z, hz⟩), fun z ↦ ?_⟩
    have hp : (⟨q z, z.2⟩ : U) = ⟨q (C (C.symm z)), hm z⟩ :=
      Subtype.ext (congrArg q (C.apply_symm_apply z).symm)
    exact (congrArg s hp).trans (hval ⟨C.symm z, hm z⟩)

private def nativeMarkedUniformization (m : wtr_Domain 4) {r : ℕ}
    (ν : Λ₀ ≃ₗ[ℤ] (Fin r → ℤ)) : MarkedUniformization X[m] := by
  let F₀ : Submodule ℂ (ℂ ⊗[ℤ] Λ₀) := filtration m
  let F := F₀.comap (ν.symm.toLinearMap.baseChange ℂ)
  let C := markedQuotientCoordinates ν F₀
  let torus : b5_V Λ₀ F₀ → b2_fiberTorus (B := wtr_Domain 4) latticeSystem filtration m :=
    b2_torusCover Λ₀ F₀
  let q := nativeThetaCover m
  let W₀ := graphPolarization_weightOne m
  have hperiod (l : Fin r → ℤ) : C (b5_lattice (Fin r → ℤ) F l) = b5_lattice Λ₀ F₀ (ν.symm l) :=
    markedQuotientCoordinates_lattice ν F₀ l
  have htorus : Continuous (b2_torusCover Λ₀ F₀) :=
    QuotientAddGroup.continuous_mk.comp (b2_coordHomeomorph Λ₀ F₀).symm.continuous
  refine ⟨r, F, b63e_weightOne_comap ν.symm F₀ W₀, q ∘ C,
    ((theta m).continuous.comp htorus).comp C.toContinuousLinearEquiv.continuous,
    ((theta m).surjective.comp b56_torusCover_surjective).comp C.surjective, ?_, ?_⟩
  · intro z w
    change theta m (torus (C z)) = theta m (torus (C w)) ↔ _
    constructor
    · intro h
      have hzw : b2_torusCover Λ₀ F₀ (C w) = b2_torusCover Λ₀ F₀ (C z) :=
        ((theta m).injective h).symm
      obtain ⟨l, hl⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hzw
      refine ⟨ν l, C.injective ?_⟩
      rw [map_add, hperiod, ν.symm_apply_apply]
      let coord := b2_coord ((ℂ ⊗[ℤ] Λ₀) ⧸ F₀)
      have hcoord := congrArg coord hl
      change b5_lattice Λ₀ F₀ l =
        coord (coord.symm (C w) - coord.symm (C z)) at hcoord
      rw [map_sub, coord.apply_symm_apply, coord.apply_symm_apply] at hcoord
      exact (sub_eq_iff_eq_add'.mp hcoord.symm)
    · rintro ⟨l, rfl⟩
      apply congrArg (theta m)
      change b2_torusCover Λ₀ F₀ (C z) = b2_torusCover Λ₀ F₀ (C (z + b5_lattice _ F l))
      rw [map_add, hperiod, b56_torusCover_add_lattice]
  · intro U s
    have hcomp := holomorphicOn_cover_comp q C.toContinuousLinearEquiv (U : Set (ComplexPoint X[m])) s
    exact (nativeThetaCover_holomorphic m U s).trans hcomp

private theorem polynomialComparison_inv (n : ℕ) :
    (s2_polynomialProjectiveSpaceIso ℂ (Fin (n + 1))).hom =
      (ProjSpace.projectiveSpaceIso ℂ n).inv := by
  change _ = ProjSpace.projectiveSpaceComparison ℂ n
  apply CategoryTheory.Limits.pullback.hom_ext
  · change _ ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ) =
      _ ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ)
    rw [s2_polynomialProjectiveSpaceIso_toBase, ProjSpace.projectiveSpaceComparison_toBase]
    unfold ProjSpace.π
    congr 1
  · letI := ProjSpace.integerCoefficientAlgebra ℂ
    have h : s2_polynomialIntegralCoordinates ℂ (Fin (n + 1)) =
        ProjSpace.mvMapGraded (ULift.{0} ℤ) ℂ n := by
      have hr : (s2_polynomialIntegralCoordinates ℂ (Fin (n + 1))).toRingHom =
          (ProjSpace.mvMapGraded (ULift.{0} ℤ) ℂ n).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
              MvPolynomial.X (MvPolynomial.C c) =
            MvPolynomial.map (algebraMap (ULift.{0} ℤ) ℂ) (MvPolynomial.C c)
          rw [MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
          exact (map_intCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (n + 1)) ℂ) c.down).symm
        · intro i
          change s2_polynomialIntegralCoordinates ℂ (Fin (n + 1)) (MvPolynomial.X i) =
            ProjSpace.mvMapGraded (ULift.{0} ℤ) ℂ n (MvPolynomial.X i)
          rw [s2_polynomialIntegralCoordinates_X, ProjSpace.mvMapGraded_X]
      exact GradedRingHom.ext fun f ↦ congrArg (fun g ↦ g f) hr
    have hMap :
        Proj.map (s2_polynomialIntegralCoordinates ℂ (Fin (n + 1)))
          (s2_polynomialIntegralCoordinates_irrelevant ℂ (Fin (n + 1))) =
            ProjSpace.map (ULift.{0} ℤ) ℂ n := by
      rw [ProjSpace.map_eq]
      congr 1
    exact (s2_polynomialProjectiveSpaceIso_snd ℂ (Fin (n + 1))).trans
      (hMap.trans (ProjSpace.projectiveSpaceComparison_snd ℂ n).symm)

private theorem thetaBasisMap_point (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (W : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (R : b2_IsRiemannForm Λ F Q) {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℂ (b5_sections Λ F W Q 3)) (z : b5_V Λ F) :
    let v := b54_sectionCoordinates Λ F W Q b z
    ∃ hv : v ≠ 0,
      (b5_thetaCover Λ F W Q R z).left ≫ thetaBasisMap Λ F W Q R b ≫
        (s2_polynomialProjectiveSpaceIso ℂ (Fin (n + 1))).hom =
      ComplexProjectiveSpace.vectorToProjectiveSpace v hv := by
  let I := Fin (n + 1)
  let G := b5_grade Λ F W Q
  let H := MvPolynomial.homogeneousSubmodule I ℂ
  let v := b54_sectionCoordinates Λ F W Q b z
  have hv : v ≠ 0 := b54_sectionCoordinates_ne_zero Λ F W Q b z (b5_Lcube_basepointFree Λ F W Q R z)
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  refine ⟨hv, ?_⟩
  let f := b54_gradedAeval G (b54_basisGenerator Λ F W Q b) (fun i ↦ ⟨b i, rfl⟩)
  let hrel := b54_irrelevant_le_map_of_surjective f (thetaBasis_aeval_surjective Λ F W Q R b)
  let g := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  have hEval : (b5_evalGlobal Λ F W Q z).comp f.toRingHom = g.comp (MvPolynomial.eval v) := by
    apply RingHom.ext
    intro p
    exact congrArg g (b54_eval_basis_polynomial Λ F W Q b p z)
  have hiEval : IsUnit (MvPolynomial.eval v (MvPolynomial.X i)) := by
    rw [MvPolynomial.eval_X]
    exact isUnit_iff_ne_zero.mpr hi
  have hPol : (HomogeneousIdeal.irrelevant H).toIdeal.map
      (g.comp (MvPolynomial.eval v)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _
      (Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem H zero_lt_one
        (MvPolynomial.isHomogeneous_X ℂ i))) (hiEval.map g)
  have hPol' : (HomogeneousIdeal.irrelevant H).toIdeal.map
      ((b5_evalGlobal Λ F W Q z).comp f.toRingHom) = ⊤ := hEval.symm ▸ hPol
  have hNatural := b54_fromOfGlobalSections_graded_natural f hrel
    (b5_evalGlobal Λ F W Q z) (b5_evaluation_irrelevant Λ F W Q R z) hPol'
  have hChart := b54_fromOfGlobalSections_eq_awayEvaluation (G := H) (MvPolynomial.eval v)
    (MvPolynomial.isHomogeneous_X ℂ i) zero_lt_one hiEval hPol
  change Proj.fromOfGlobalSections G (b5_evalGlobal Λ F W Q z)
    (b5_evaluation_irrelevant Λ F W Q R z) ≫ Proj.map f hrel ≫ _ = _
  rw [← Category.assoc, hNatural]
  have hPoint (s t : MvPolynomial I ℂ →+* Γ(Spec ↧ℂ, ⊤)) (h : s = t)
      (hs : (HomogeneousIdeal.irrelevant H).toIdeal.map s = ⊤)
      (ht : (HomogeneousIdeal.irrelevant H).toIdeal.map t = ⊤) :
      Proj.fromOfGlobalSections H s hs = Proj.fromOfGlobalSections H t ht := by
    subst t
    rfl
  rw [hPoint _ _ hEval hPol' hPol, hChart]
  simpa only [Category.assoc] using BoundaryPeriodPolarizationProofs.complexPolynomialAwayPoint v i hi

theorem exists_graphMarkedThetaCoverBasis_aux (m : wtr_Domain 4) :
    let c := graphCubeFrameAt m
    let p₀ : c.domain := ⟨m, c.center_mem⟩
    ∃ (u : MarkedUniformization X[m])
      (ν : Λ₀ ≃ₗ[ℤ] (Fin u.rank → ℤ))
      (t : Cover ≃ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration)
      (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
      (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
      (b : Module.Basis (Fin (c.n + 1)) ℂ
        (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
      (hrank : Module.finrank ℤ Λ₀ = Module.finrank ℤ (Fin u.rank → ℤ)),
      (∀ i, ν (Module.finBasis ℤ Λ₀ i) =
        Module.finBasis ℤ (Fin u.rank → ℤ) (Fin.cast hrank i)) ∧
      (∀ l l', Q (ν l) (ν l') = E₀ l l') ∧
      (∀ v l, t (v + graphPeriodShift m l) = t v + b5_lattice _ u.filtration (ν l)) ∧
      (∀ v, u.cover (t v) = graphPoint m v) ∧
      ∀ i v, (b i).val (t v) = (c.basis p₀ i).val (graphThetaCoordinates m v) := by
  let c := graphCubeFrameAt m
  let p : c.domain := ⟨m, c.center_mem⟩
  let r := Module.finrank ℤ Λ₀
  have hrank : Module.finrank ℤ Λ₀ = Module.finrank ℤ (Fin r → ℤ) :=
    (Module.finrank_fin_fun ℤ).symm
  let ν := (Module.finBasis ℤ Λ₀).equiv (Module.finBasis ℤ (Fin r → ℤ)) (finCongr hrank)
  let u := nativeMarkedUniformization m ν
  let F₀ : Submodule ℂ (ℂ ⊗[ℤ] Λ₀) := filtration m
  let W₀ := graphPolarization_weightOne m
  let F := F₀.comap (ν.symm.toLinearMap.baseChange ℂ)
  let C : b5_V (Fin r → ℤ) F ≃ₗ[ℂ] b5_V Λ₀ F₀ := markedQuotientCoordinates ν F₀
  let t : Cover ≃ₗ[ℂ] b5_V (Fin r → ℤ) F := (graphCoordinatesEquiv m).trans C.symm
  let Q := (E₀).compl₁₂ ν.symm.toLinearMap ν.symm.toLinearMap
  have hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q :=
    b63e_riemann_comap ν.symm F₀ E₀ (graphPolarization_riemann m)
  have hχ (l : Fin r → ℤ) : b5_chi (Fin r → ℤ) Q l = b5_chi Λ₀ E₀ (ν.symm l) := by
    have h := marking_preserves_chi hrank (ν.symm l)
    change b5_chi (Fin r → ℤ) Q (ν (ν.symm l)) = _ at h
    rwa [ν.apply_symm_apply] at h
  let b := (c.basis p).map (markedSectionsEquiv F₀ W₀ ν hχ)
  have ht (v : Cover) : C (t v) = graphThetaCoordinates m v :=
    C.apply_symm_apply (graphThetaCoordinates m v)
  have hlattice (l : Λ₀) : C (b5_lattice (Fin r → ℤ) F (ν l)) = b5_lattice Λ₀ F₀ l := by
    calc
      _ = b5_lattice Λ₀ F₀ (ν.symm (ν l)) := markedQuotientCoordinates_lattice ν F₀ (ν l)
      _ = _ := congrArg (b5_lattice Λ₀ F₀) (ν.symm_apply_apply l)
  have hperiod (v : Cover) (l : Λ₀) :
      t (v + graphPeriodShift m l) = t v + b5_lattice (Fin r → ℤ) F (ν l) := by
    apply C.injective
    calc
      _ = graphThetaCoordinates m (v + graphPeriodShift m l) := ht _
      _ = graphThetaCoordinates m v + b5_lattice Λ₀ F₀ l :=
        BoundaryPeriodPolarizationProofs.graphThetaCoordinates_add_shift m l v
      _ = _ := by rw [map_add, ht v, hlattice l]
  have hcover (v : Cover) : u.cover (t v) = graphPoint m v := by
    change nativeThetaCover m (C (t v)) = _
    exact (congrArg (nativeThetaCover m) (ht v)).trans (nativeThetaCover_graph m v)
  have hb (i : Fin (c.n + 1)) (v : Cover) :
      (b i).val (t v) = (c.basis p i).val (graphThetaCoordinates m v) := by
    change (c.basis p i).val (C (t v)) = _
    exact congrArg (c.basis p i).val (ht v)
  refine ⟨u, ν, t, Q, hQ, b, hrank, ?_, ?_, hperiod, hcover, hb⟩
  · intro i
    exact Module.Basis.equiv_apply (Module.finBasis ℤ Λ₀) i
      (Module.finBasis ℤ (Fin r → ℤ)) (finCongr hrank)
  · intro l l'
    change E₀ (ν.symm (ν l)) (ν.symm (ν l')) = E₀ l l'
    rw [ν.symm_apply_apply, ν.symm_apply_apply]

set_option maxHeartbeats 400000 in
theorem graphMarkedThetaModel_selectedMap_eq_aux (m : wtr_Domain 4) (u : MarkedUniformization X[m])
    (t : Cover ≃ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (e : X[m] ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
    (b : Module.Basis (Fin ((graphCubeFrameAt m).n + 1)) ℂ
      (b5_sections _ u.filtration u.weightOne Q 3))
    (hcover : ∀ v, u.cover (t v) = graphPoint m v)
    (he : ∀ z, Point.map e.hom (u.cover (z + 0)) =
      b5_thetaCover _ u.filtration u.weightOne Q hQ z)
    (hvalue : ∀ i v, (b i).val (t v) =
      ((graphCubeFrameAt m).basis ⟨m, (graphCubeFrameAt m).center_mem⟩ i).val
        (graphThetaCoordinates m v)) :
    let c := graphCubeFrameAt m
    let p₀ : c.domain := ⟨m, c.center_mem⟩
    (c.chart.2.2 p₀).choose ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom =
      e.hom.left ≫ thetaBasisMap _ u.filtration u.weightOne Q hQ b := by
  let c := graphCubeFrameAt m
  let p : c.domain := ⟨m, c.center_mem⟩
  let j := (c.chart.2.2 p).choose
  let h := (c.chart.2.2 p).choose_spec
  let T := thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ b
  let Y := Over.mk (ProjectiveSpace.toBase (Fin (c.n + 1)) (Spec ↧ℂ))
  let a := s2_polynomialProjectiveSpaceIso ℂ (Fin (c.n + 1))
  have ha : a.hom = (ProjSpace.projectiveSpaceIso ℂ c.n).inv := polynomialComparison_inv c.n
  have hbase : (e.hom.left ≫ T ≫ a.hom) ≫ Y.hom = X[m].hom := by
    change (e.hom.left ≫ T ≫ a.hom) ≫ ProjectiveSpace.toBase (Fin (c.n + 1)) (Spec ↧ℂ) = _
    rw [Category.assoc, Category.assoc, ha]
    change e.hom.left ≫ T ≫ ProjSpace.projectiveSpaceComparison ℂ c.n ≫
      ProjectiveSpace.toBase (Fin (c.n + 1)) (Spec ↧ℂ) = _
    rw [ProjSpace.projectiveSpaceComparison_toBase]
    change e.hom.left ≫ T ≫ ProjSpace.π ℂ c.n = X[m].hom
    rw [HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaReductions.thetaBasisMap_comp_π]
    exact Over.w e.hom
  haveI : IsProjective Y.hom := ⟨⟨⟨c.n, 𝟙 _, Category.id_comp _⟩⟩⟩
  let j₁ : X[m] ⟶ Y := Over.homMk j h.2.1
  let j₂ : X[m] ⟶ Y := Over.homMk (e.hom.left ≫ T ≫ a.hom) hbase
  have hj : Point.map j₁ = Point.map j₂ := by
    funext x
    obtain ⟨z, rfl⟩ := u.surjective_cover x
    obtain ⟨v, rfl⟩ := t.surjective z
    obtain ⟨hvec, hpoint⟩ := h.2.2 v
    obtain ⟨hb, hθ⟩ := thetaBasisMap_point (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ b (t v)
    let eval := b54_sectionCoordinates (Fin u.rank → ℤ) u.filtration u.weightOne Q b (t v)
    let y := b5_thetaCover (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ (t v)
    have hy : Point.map e.hom (u.cover (t v)) = y := by
      simpa only [add_zero] using he (t v)
    have hp : (u.cover (t v)).left ≫ e.hom.left = y.left :=
      congrArg (fun x : ComplexPoint (b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q) ↦
        x.left) hy
    let k := T ≫ a.hom
    have hcomp : y.left ≫ k = ((u.cover (t v)).left ≫ e.hom.left) ≫ k :=
      congrArg (fun f ↦ f ≫ k) hp.symm
    have hv : c.values (p, v) = graphPolarizationGauge m v ^ 3 • eval := by
      funext i
      exact (c.evaluation p v i).trans (congrArg (graphPolarizationGauge m v ^ 3 * ·) (hvalue i v).symm)
    have hg : graphPolarizationGauge m v ^ 3 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hscale (hn : c.values (p, v) ≠ 0) :
        ComplexProjectiveSpace.vectorToProjectiveSpace (c.values (p, v)) hn =
          ComplexProjectiveSpace.vectorToProjectiveSpace eval hb := by
      revert hn
      rw [hv]
      intro _
      exact ComplexProjectiveSpace.vectorToProjectiveSpace_smul eval hb _ hg
    apply Over.OverMorphism.ext
    change (u.cover (t v)).left ≫ j = (u.cover (t v)).left ≫ e.hom.left ≫ T ≫ a.hom
    calc
      _ = (graphPoint m v).left ≫ j := by rw [hcover v]
      _ = ComplexProjectiveSpace.vectorToProjectiveSpace (c.values (p, v)) hvec := hpoint
      _ = ComplexProjectiveSpace.vectorToProjectiveSpace eval hb := hscale hvec
      _ = y.left ≫ k := hθ.symm
      _ = ((u.cover (t v)).left ≫ e.hom.left) ≫ k := hcomp
      _ = _ := Category.assoc (u.cover (t v)).left e.hom.left k
  have hm : j = e.hom.left ≫ T ≫ a.hom :=
    congrArg (fun f : X[m] ⟶ Y ↦ f.left) (abq_over_hom_ext_of_point_map hj)
  change j ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom = e.hom.left ≫ T
  rw [hm, Category.assoc, Category.assoc, ha, Iso.inv_hom_id, Category.comp_id]

end HodgeLean.Foundations.Program.G34Native.G34GraphMarkedThetaModel

#print axioms HodgeLean.Foundations.Program.G34Native.G34GraphMarkedThetaModel.exists_graphMarkedThetaCoverBasis_aux
#print axioms HodgeLean.Foundations.Program.G34Native.G34GraphMarkedThetaModel.graphMarkedThetaModel_selectedMap_eq_aux
