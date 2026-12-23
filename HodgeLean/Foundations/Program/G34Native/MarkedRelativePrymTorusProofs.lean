module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrymData

import HodgeLean.Foundations.Program.RelativeTorusFamily

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped BigOperators CategoryTheory.MonObj UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor

set_option maxHeartbeats 400000 in
public theorem b2_polarizedFamily_of_scaledRetraction_aux
    {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B]
    (L H : b2_LatticeLocalSystem B)
    (i : ∀ b, H.fiber b →+ L.fiber b)
    (FL : ∀ b, Submodule ℂ (L.cFiber b))
    (QL : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (p : ∀ b, L.fiber b →+ H.fiber b)
    (n : B → ℕ)
    (hn : ∀ b, n b ≠ 0)
    (hsplit : ∀ b x, p b (i b x) = n b • x)
    (hi : ∀ {b c} (path : Path.Homotopic.Quotient b c) x,
      L.transport path (i b x) = i c (H.transport path x))
    (hp : ∀ {b c} (path : Path.Homotopic.Quotient b c) x,
      H.transport path (p b x) = p c (L.transport path x))
    (hL : b2_IsPolarizedTorusFamily E L FL QL)
    (hpres : ∀ b, FL b ≤ (FL b).comap (b2_cplxMap ((i b).comp (p b))))
    : b2_IsPolarizedTorusFamily E H
      (fun b ↦ (FL b).comap (b2_cplxMap (i b)))
      (fun b ↦ (QL b).compl₁₂ (i b).toIntLinearMap (i b).toIntLinearMap) := by
  let incl (b : B) := b2_cplxMap (i b)
  let retract (b : B) := b2_cplxMap (p b)
  let F (b : B) := (FL b).comap (incl b)
  have scalar_ne (b : B) : (n b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hn b)
  have split (b : B) (w : H.cFiber b) : retract b (incl b w) = (n b : ℂ) • w := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul c x =>
      change c ⊗ₜ[ℤ] p b (i b x) = (n b : ℂ) • (c ⊗ₜ[ℤ] x)
      rw [hsplit]
      change (TensorProduct.mk ℤ ℂ (H.fiber b) c) (n b • x) = _
      rw [map_nsmul]
      exact (Nat.cast_smul_eq_nsmul ℂ (n b) (c ⊗ₜ[ℤ] x)).symm
  have injective (b : B) : Function.Injective (incl b) := by
    intro x y hxy
    have heq := congrArg (retract b) hxy
    rw [split, split] at heq
    have heq' := congrArg (fun w : H.cFiber b ↦ (n b : ℂ)⁻¹ • w) heq
    simpa only [smul_smul, inv_mul_cancel₀ (scalar_ne b), one_smul] using heq'
  have image_mem (b : B) {w : L.cFiber b} (hw : w ∈ FL b) : retract b w ∈ F b := by
    change incl b (retract b w) ∈ FL b
    rw [show incl b (retract b w) = b2_cplxMap ((i b).comp (p b)) w from
      (b2a_cplxMap_comp_apply (i b) (p b) w).symm]
    exact hpres b hw
  have image_eq (b : B) : F b = (FL b).map (retract b) := by
    apply le_antisymm
    · intro w hw
      refine ⟨(n b : ℂ)⁻¹ • incl b w, (FL b).smul_mem _ hw, ?_⟩
      rw [map_smul, split, smul_smul, inv_mul_cancel₀ (scalar_ne b), one_smul]
    · rintro _ ⟨w, hw, rfl⟩
      exact image_mem b hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b₁
    obtain ⟨U, hU, hb₁, hUo, rank, sections, hhol, hspan⟩ := hL.holomorphic b₁
    let b₀ : U := ⟨b₁, hb₁⟩
    have transport (b : U) (w : L.cFiber b) :
        H.flatTransport U hU b b₀ (retract b w) =
          retract b₁ (L.flatTransport U hU b b₀ w) := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul c x =>
        change c ⊗ₜ[ℤ] H.transport (b2_LatticeLocalSystem.classIn U hU b b₀) (p b x) =
          c ⊗ₜ[ℤ] p b₁ (L.transport (b2_LatticeLocalSystem.classIn U hU b b₀) x)
        rw [hp]
    refine ⟨U, hU, hb₁, hUo, rank, fun j b ↦ retract b (sections j b), ?_, ?_⟩
    · intro j
      have hcoord : H.flatCoord U hU b₀ (fun b ↦ retract b (sections j b)) =
          retract b₁ ∘ L.flatCoord U hU b₀ (sections j) := by
        funext b
        simp only [b2_LatticeLocalSystem.flatCoord, Function.comp_apply]
        split_ifs with hb
        · exact transport ⟨b, hb⟩ (sections j b)
        · exact (map_zero _).symm
      let lin := (b2_coord (H.cFiber b₁)).toLinearMap ∘ₗ retract b₁ ∘ₗ
        (b2_coord (L.cFiber b₁)).symm.toLinearMap
      have hcomp : b2_coord (H.cFiber b₁) ∘
          H.flatCoord U hU b₀ (fun b ↦ retract b (sections j b)) =
          lin ∘ (b2_coord (L.cFiber b₁) ∘ L.flatCoord U hU b₀ (sections j)) := by
        rw [hcoord]
        funext b
        simp only [lin, Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply]
      unfold b2_LatticeLocalSystem.IsHolomorphicSectionOn b2_IsHolomorphicOn
      change (ContMDiffOn _ _ _ (b2_coord (H.cFiber b₁) ∘
        H.flatCoord U hU b₀ (fun b ↦ retract b (sections j b))) U)
      rw [hcomp]
      exact (LinearMap.toContinuousLinearMap lin).contDiff.contMDiff.comp_contMDiffOn (hhol j)
    · intro b hb
      change _ = F b
      rw [image_eq, ← hspan b hb, Submodule.map_span, ← Set.range_comp]
      rfl
  · intro b c path x y
    change QL c (i c (H.transport path x)) (i c (H.transport path y)) = QL b (i b x) (i b y)
    rw [← hi, ← hi]
    exact hL.flat b c path (i b x) (i b y)
  · intro b
    change b2_IsWeightOne (H.fiber b) (F b)
    constructor
    · rw [Submodule.disjoint_def]
      intro w hw hwconj
      obtain ⟨z, hz, rfl⟩ := b2a_mem_conjSubmodule.1 hwconj
      have hconj : incl b (b2_conj _ z) ∈ b2_conjSubmodule (L.fiber b) (FL b) := by
        change b2_cplxMap (i b) (b2_conj _ z) ∈ _
        rw [← b2a_conj_cplxMap]
        exact b2a_conj_mem_conjSubmodule hz
      exact (injective b) (((Submodule.mem_bot ℂ).1
        ((hL.hodge b).disjoint.le_bot (Submodule.mem_inf.2 ⟨hw, hconj⟩))).trans
          (map_zero _).symm)
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      have hw : incl b w ∈ FL b ⊔ b2_conjSubmodule (L.fiber b) (FL b) :=
        (codisjoint_iff_le_sup.1 (hL.hodge b).codisjoint) Submodule.mem_top
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hw
      obtain ⟨z, hz, rfl⟩ := b2a_mem_conjSubmodule.1 hv
      have hconj : retract b (b2_conj _ z) ∈ b2_conjSubmodule (H.fiber b) (F b) := by
        change b2_cplxMap (p b) (b2_conj _ z) ∈ _
        rw [← b2a_conj_cplxMap]
        exact b2a_conj_mem_conjSubmodule (image_mem b hz)
      have hsum := Submodule.add_mem_sup (image_mem b hu) hconj
      rw [← map_add, huv, split] at hsum
      have hw' := (F b ⊔ b2_conjSubmodule (H.fiber b) (F b)).smul_mem (n b : ℂ)⁻¹ hsum
      simpa only [smul_smul, inv_mul_cancel₀ (scalar_ne b), one_smul] using hw'
  · intro b
    have hQ := hL.polarized b
    refine ⟨fun x ↦ hQ.alt (i b x), ?_, ?_⟩
    · intro x hx y hy
      rw [b2a_baseChange_compl (QL b) (i b)]
      exact hQ.isotropic (incl b x) hx (incl b y) hy
    · intro x hx hne
      rw [b2a_baseChange_compl (QL b) (i b), ← b2a_conj_cplxMap]
      exact hQ.positive (incl b x) hx
        (fun hz ↦ hne ((injective b) (hz.trans (map_zero _).symm)))

private theorem filtration_pullback_square
    {H L P S : Type*} [AddCommGroup H] [AddCommGroup L] [AddCommGroup P] [AddCommGroup S]
    (i : H →+ L) (a : L →+ P) (j : S →+ P) (e : H →+ S)
    (square : ∀ x, a (i x) = j (e x))
    (FL : Submodule ℂ (ℂ ⊗[ℤ] L)) (FP : Submodule ℂ (ℂ ⊗[ℤ] P))
    (hFL : FL = FP.comap (b2_cplxMap a)) :
    FL.comap (b2_cplxMap i) = (FP.comap (b2_cplxMap j)).comap (b2_cplxMap e) := by
  have h : a.comp i = j.comp e := AddMonoidHom.ext square
  rw [hFL, ← Submodule.comap_comp, ← Submodule.comap_comp,
    ← b2a_cplxMap_comp, ← b2a_cplxMap_comp, h]

private theorem form_pullback_square
    {H L P S : Type*} [AddCommGroup H] [AddCommGroup L] [AddCommGroup P] [AddCommGroup S]
    (i : H →ₗ[ℤ] L) (a : L →ₗ[ℤ] P) (j : S →ₗ[ℤ] P) (e : H →ₗ[ℤ] S)
    (square : ∀ x, a (i x) = j (e x))
    (QL : LinearMap.BilinForm ℤ L) (QP : LinearMap.BilinForm ℤ P)
    (hQL : QL = QP.compl₁₂ a a) :
    QL.compl₁₂ i i = (QP.compl₁₂ j j).compl₁₂ e e := by
  rw [hQL]
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  change QP (a (i x)) (a (i y)) = QP (j (e x)) (j (e y))
  rw [square x, square y]

set_option maxHeartbeats 400000 in
public theorem marked_selectedFactor_filtration_pullback_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L H : b2_LatticeLocalSystem (boundary_punctured 17))
    (i : ∀ b, H.fiber b →+ L.fiber b)
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (Cover (s ⟨_, hmem b hb⟩)).C)
    (e : ∀ b hb, H.fiber b ≃+
      (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)))
    (hinclude : ∀ b hb x, ambient b hb (i b x) = (e b hb x : _))
    (FL : ∀ b, Submodule ℂ (L.cFiber b))
    (hFL : ∀ b hb, FL b =
      (b3_periodF ℂ (Cover (s ⟨_, hmem b hb⟩)).C).comap
        (b2_cplxMap (ambient b hb).toAddEquiv.toAddMonoidHom))
    : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      (FL b).comap (b2_cplxMap (i b)) =
        ((Factor k).filtration (Cover k)).comap (b2_cplxMap (e b hb).toAddMonoidHom) := by
  intro b hb
  let k := s ⟨_, hmem b hb⟩
  let selected := (Factor k).lattice (Cover k)
  exact filtration_pullback_square (i b) (ambient b hb).toAddEquiv.toAddMonoidHom
    selected.subtype.toAddMonoidHom (e b hb).toAddMonoidHom
    (hinclude b hb) (FL b) (b3_periodF ℂ (Cover k).C) (hFL b hb)

set_option maxHeartbeats 400000 in
public theorem marked_selectedFactor_form_pullback_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L H : b2_LatticeLocalSystem (boundary_punctured 17))
    (i : ∀ b, H.fiber b →+ L.fiber b)
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (Cover (s ⟨_, hmem b hb⟩)).C)
    (e : ∀ b hb, H.fiber b ≃+
      (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)))
    (hinclude : ∀ b hb x, ambient b hb (i b x) = (e b hb x : _))
    (QL : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hQL : ∀ b hb, QL b =
      ((Factor (s ⟨_, hmem b hb⟩)).intersection).compl₁₂
        (ambient b hb).toLinearMap (ambient b hb).toLinearMap)
    : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      (QL b).compl₁₂ (i b).toIntLinearMap (i b).toIntLinearMap =
        (projectorQ (b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient)
        (Factor k).denominator (Factor k).intersection).compl₁₂
          (e b hb).toIntLinearEquiv.toLinearMap (e b hb).toIntLinearEquiv.toLinearMap := by
  intro b hb
  let k := s ⟨_, hmem b hb⟩
  let selected := (Factor k).lattice (Cover k)
  exact form_pullback_square (i b).toIntLinearMap (ambient b hb).toLinearMap
    selected.subtype (e b hb).toIntLinearEquiv.toLinearMap
    (hinclude b hb) (QL b) (Factor k).intersection (hQL b hb)

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in [``b2_polarizedFamily_of_scaledRetraction_aux,
      ``marked_selectedFactor_filtration_pullback_aux, ``marked_selectedFactor_form_pullback_aux] do
    for dependency in ← collectAxioms theoremName do
      unless allowed.contains dependency do
        throwError "{theoremName}: forbidden dependency {dependency}"

end HodgeLean.Foundations.Program.G34Native
