module

public import Mathlib.Topology.Maps.Proper.Basic
public import HodgeLean.Foundations.Program.RelativeTorusKernel
import HodgeLean.Foundations.Program.VariationHodgePeriod

@[expose] public section

noncomputable section

open Manifold
open scoped TensorProduct ContDiff

namespace HodgeLean.Foundations.Program

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]

theorem b2_const_span_isHolomorphicSubbundle_aux
    (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {ι : Type*} [Fintype ι] (s : ι → B → ℂ ⊗[ℤ] Λ)
    (hs : ∀ i, b2_IsHolomorphicOn E (s i) Set.univ) :
    (b2_constLocalSystem B Λ).IsHolomorphicSubbundle E
      (fun b ↦ Submodule.span ℂ (Set.range fun i ↦ s i b)) := by
  intro b₀
  obtain ⟨U, hUo, hU, hb₀, -⟩ :=
    d1per_exists_simplyConnected_nhds E isOpen_univ (Set.mem_univ b₀)
  let e := Fintype.equivFin ι
  refine ⟨U, hU, hb₀, hUo, Fintype.card ι, fun i ↦ s (e.symm i), ?_, ?_⟩
  · intro i
    classical
    unfold b2_LatticeLocalSystem.IsHolomorphicSectionOn b2_IsHolomorphicOn
    refine ((hs (e.symm i)).mono (Set.subset_univ U)).congr fun b hb ↦ ?_
    simp only [Function.comp_apply, b2_LatticeLocalSystem.flatCoord, dite_eq_left hb]
    exact congrArg (b2_coord (ℂ ⊗[ℤ] Λ))
      (b2a_const_flatTransport Λ U hU ⟨b, hb⟩ ⟨b₀, hb₀⟩ (s (e.symm i) b))
  · intro b _
    congr 1
    exact e.symm.surjective.range_comp (fun i ↦ s i b)


private theorem projection_cube {ι : Type*} [Fintype ι] (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b))
    (U : Set B) (hU : IsSimplyConnected U) (b₀ : U)
    (basis : Module.Basis ι ℤ (L.fiber b₀)) (b : U) (t : b2_fiberTorus L F b) :
    ∃ a : ι → ℝ, a ∈ Set.pi Set.univ (fun _ ↦ Set.Icc 0 1) ∧
      b2_flatTriv L F U hU b₀ (b, ∑ i, (a i : ℂ) • b2_incl _ (basis i)) =
        b2_fiberIncl L F b t := by
  let e := L.transport (b2_LatticeLocalSystem.classIn U hU b b₀)
  let basis' := basis.map e.symm.toIntLinearEquiv
  obtain ⟨c, hc⟩ := b2_latticeMap_basis basis' (F b) (hw b)
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective t
  let x := c.equivFun v
  let a : ι → ℝ := fun i ↦ Int.fract (x i)
  refine ⟨a, fun i _ ↦ ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩, ?_⟩
  have htransport (i : ι) :
      (L.flatTransport U hU b b₀).symm (b2_incl _ (basis i)) =
        b2_incl _ (basis' i) := rfl
  have hrep : v = ∑ i, x i • c i := (c.sum_equivFun v).symm
  have hquot : (F b).mkQ ((L.flatTransport U hU b b₀).symm
      (∑ i, (a i : ℂ) • b2_incl _ (basis i))) = ∑ i, a i • c i := by
    simp only [map_sum, map_smul, htransport, hc]
    rfl
  apply congrArg (b2_fiberIncl L F b)
  change (QuotientAddGroup.mk ((F b).mkQ ((L.flatTransport U hU b b₀).symm
    (∑ i, (a i : ℂ) • b2_incl _ (basis i)))) : b2_fiberTorus L F b) = QuotientAddGroup.mk v
  rw [hquot]
  symm
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨∑ i, ⌊x i⌋ • basis' i, ?_⟩
  rw [map_sum, hrep, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, ← hc, ← Int.cast_smul_eq_zsmul ℝ, ← sub_smul]
  have hi : x i - a i = (⌊x i⌋ : ℝ) := sub_sub_cancel _ _
  rw [hi]

private theorem projection_cube_cover (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b))
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K)
      (q : U × K → b2_totalSpace L F), Continuous q ∧
        (∀ p, b2_proj L F (q p) = p.1) ∧
        ∀ (b : U) (t : b2_fiberTorus L F b), ∃ k, q (b, k) = b2_fiberIncl L F b t := by
  let basis := Module.Free.chooseBasis ℤ (L.fiber b₀)
  let K : Set (Module.Free.ChooseBasisIndex ℤ (L.fiber b₀) → ℝ) :=
    Set.pi Set.univ (fun _ ↦ Set.Icc 0 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let lift : K → L.cFiber b₀ := fun a ↦ ∑ i, ((a.1 i : ℝ) : ℂ) • b2_incl _ (basis i)
  have hlift : Continuous lift := by
    haveI := IsModuleTopology.toContinuousSMul (R := ℂ) (A := L.cFiber b₀)
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have hval : Continuous (fun a : K ↦ a.1 i) :=
      (continuous_apply i).comp continuous_subtype_val
    have hcoeff : Continuous (fun a : K ↦ ((a.1 i : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp hval
    exact hcoeff.smul (continuous_const (y := b2_incl _ (basis i)))
  let q := fun p : U × K ↦ b2_flatTriv L F U hU b₀ (p.1, lift p.2)
  refine ⟨K, inferInstance, inferInstance, q, (b2_flatTriv_continuous L F U hU hUo b₀).comp
    (continuous_fst.prodMk (hlift.comp continuous_snd)), fun _ ↦ rfl, ?_⟩
  intro b t
  obtain ⟨a, ha, he⟩ := projection_cube L F hw U hU b₀ basis b t
  exact ⟨⟨a, ha⟩, he⟩

include E in
theorem b2_proj_isProperMap_aux
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b)) :
    IsProperMap (b2_proj L F) := by
  have hc : Continuous (b2_proj L F) := by
    apply continuous_iff_le_induced.mpr
    change (⨆ (U : Set B) (hU : IsSimplyConnected U) (_ : IsOpen U) (b₀ : U),
      TopologicalSpace.coinduced (b2_flatTriv L F U hU b₀) inferInstance) ≤ _
    refine iSup_le fun U ↦ iSup_le fun hU ↦ iSup_le fun _ ↦ iSup_le fun b₀ ↦ ?_
    apply coinduced_le_iff_le_induced.mpr
    rw [induced_compose]
    exact continuous_iff_le_induced.mp
      (show Continuous (b2_proj L F ∘ b2_flatTriv L F U hU b₀) from
        continuous_subtype_val.comp continuous_fst)
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hc, ?_, ?_⟩
  · intro S hS
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    obtain ⟨U, hUo, hU, hbU, -⟩ :=
      d1per_exists_simplyConnected_nhds E isOpen_univ (Set.mem_univ b)
    obtain ⟨K, tK, cK, q, hq, hproj, hcover⟩ :=
      projection_cube_cover L F hw U hU hUo ⟨b, hbU⟩
    letI := tK
    letI := cK
    have he : Prod.fst '' (q ⁻¹' S) = Subtype.val ⁻¹' (b2_proj L F '' S) := by
      ext u
      constructor
      · rintro ⟨⟨v, k⟩, hk, rfl⟩
        exact ⟨q (v, k), hk, hproj (v, k)⟩
      · rintro ⟨⟨v, t⟩, ht, hv⟩
        change v = (u : B) at hv
        subst v
        obtain ⟨k, hk⟩ := hcover u t
        refine ⟨(u, k), ?_, rfl⟩
        change q (u, k) ∈ S
        rw [hk]
        exact ht
    have hopen : IsOpen ((Subtype.val : U → B) ⁻¹' (b2_proj L F '' S)ᶜ) := by
      rw [Set.preimage_compl, ← he]
      exact (isClosedMap_fst_of_compactSpace _ (hS.preimage hq)).isOpen_compl
    refine Filter.mem_of_superset
      ((hUo.isOpenMap_subtype_val _ hopen).mem_nhds ⟨⟨b, hbU⟩, hb, rfl⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hu
  · intro b
    obtain ⟨U, hUo, hU, hbU, -⟩ :=
      d1per_exists_simplyConnected_nhds E isOpen_univ (Set.mem_univ b)
    obtain ⟨K, tK, cK, q, hq, hproj, hcover⟩ :=
      projection_cube_cover L F hw U hU hUo ⟨b, hbU⟩
    letI := tK
    letI := cK
    have he : Set.range (fun k ↦ q (⟨b, hbU⟩, k)) = b2_proj L F ⁻¹' {b} := by
      ext p
      constructor
      · rintro ⟨k, rfl⟩
        exact hproj (⟨b, hbU⟩, k)
      · rcases p with ⟨v, t⟩
        intro hv
        change v = b at hv
        subst v
        exact hcover ⟨b, hbU⟩ t
    rw [← he]
    exact isCompact_range (hq.comp (Continuous.prodMk_right (⟨b, hbU⟩ : U)))

#print axioms b2_const_span_isHolomorphicSubbundle_aux
#print axioms b2_proj_isProperMap_aux

end HodgeLean.Foundations.Program
