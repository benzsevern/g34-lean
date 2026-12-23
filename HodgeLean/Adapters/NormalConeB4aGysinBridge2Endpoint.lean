module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2GenericSliceParameters
public import HodgeLean.Adapters.NormalConeB4aGysinOpenSupportNormal
public import HodgeLean.Adapters.NormalConeB4aGysinChartSupportRegion
public import HodgeLean.Adapters.NormalConeB4aGysinDiskDerivative
public import HodgeLean.Adapters.NormalConeB4aGysinCriticalValues
public import HodgeLean.Adapters.NormalConeB4aGysinSupport

@[expose] public section

/-! # Reformulated bridge of A3-B4a: generic endpoints off an exceptional set

Arbitrarily small parameters at which every intersection of the deformed normal disks with the
support of `[K]` is transverse, and every point of `K` over such an intersection avoids a closed
set containing no generic point, has local dimension `n`, and is cut out modulo nilpotents by the
shifted parameter functions. Source: Grauert–Remmert, *Coherent Analytic Sheaves*, §5.4 and §9.3;
Sard's theorem; Serre, *GAGA*, §2. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry IsLocalRing Topology TopologicalSpace

/-- The algebraic support of the cycle of a closed subscheme is its image. -/
theorem a3b4g_classAlgebraicSupport_imageCycle {Z K : Scheme.{0}} [IsNoetherian Z]
    (q : Z ⟶ Spec (CommRingCat.of ℂ)) [QuasiCompact q] (i : K ⟶ Z) [IsClosedImmersion i] :
    (a3b4a_classAlgebraicSupport q (a3b3_imageCycle i inferInstance) : Set Z) = Set.range i := by
  change (⋃ ξ ∈ (a3b3_imageCycle i inferInstance).support, closure {ξ}) = _
  rw [a3b3_imageCycle, a3b4a_gysin_idealCycle_supportClosure, Scheme.Hom.support_ker,
    (IsClosedImmersion.isClosedEmbedding i).isClosed_range.closure_eq]

set_option maxHeartbeats 400000 in
/-- Generic endpoints off an exceptional set. -/
theorem a3b4g_generic_endpoint_off_exceptional_core
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    {n : ℕ} (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin n → ℂ) × (Fin c → ℂ)))
    (hΦ : a3b4_IsHolChart q Φ) (U : Z.Opens) (g : Fin n → Γ(Z, U))
    (hΦU : Φ.source ⊆ Point.overOpen (X := Over.mk q) U)
    (hΦg : ∀ z ∈ Φ.source, ∀ j, (Φ z).1 j = Point.evaluate (X := Over.mk q) U (g j) (z))
    (ρ : ℝ) (F : C((Fin n → ℂ) × (Fin c → ℂ), ComplexPoint (Over.mk q))) (δ : ℝ) (hδ : 0 < δ)
    (hF : ∀ a : Fin n → ℂ, ‖a‖ < δ → ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ,
      (a, v) ∈ Φ.target ∧ F (a, v) = Φ.symm (a, v))
    (B : Set K) (hB : IsClosed B) (hBgen : ∀ x ∈ B, closure {x} ∉ irreducibleComponents K) :
    ∀ ε : ℝ, 0 < ε → ∃ a : Fin n → ℂ, ‖a‖ < ε ∧
      ∀ v ∈ Metric.ball (0 : Fin c → ℂ) ρ, F (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i
          inferInstance) →
        (∃ C : A3b4aGysinNormalChart q (a3b3_imageCycle i inferInstance) c, F (a, v) = C.point ∧
          ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
            HasFDerivAt (fun v' => (C.chart (F (a, v' + v))).2)
              (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0) ∧
        ∀ w : ComplexPoint (Over.mk (i ≫ q)), a3b4_anMap (q := i ≫ q) (q' := q) i rfl w = F (a, v) →
          ∃ hw : i.base w.underlying ∈ U, w.underlying ∉ B ∧
            ringKrullDim (K.presheaf.stalk w.underlying) = n ∧
            a3b4g_sliceIdeal q i U g a w.underlying hw ⊔ nilradical (K.presheaf.stalk w.underlying) =
              IsLocalRing.maximalIdeal (K.presheaf.stalk w.underlying) := by
  haveI : IsClosedImmersion i := hi
  letI : LocallyOfFiniteType (Over.mk q).hom := ‹LocallyOfFiniteType q›
  letI : QuasiCompact (Over.mk q).hom := ‹QuasiCompact q›
  letI : IsSeparated (Over.mk q).hom := ‹IsSeparated q›
  let φ : Over.mk (i ≫ q) ⟶ Over.mk q := Over.homMk i rfl
  obtain ⟨U', hU', hdim⟩ := a3b4a_gysin_chart_support_dimension_region
    (Over.mk q) (a3b3_imageCycle i inferInstance) hc Φ hΦ
  obtain ⟨B₁, hB₁, hnormal⟩ := a3b4a_gysin_open_support_normal_parameters
    (Over.mk q) (a3b3_imageCycle i inferInstance) U' n c hdim Φ hΦ
  let V : K.Opens := i ⁻¹ᵁ U'
  let S' := (a3b4a_classAlgebraicSupport (Over.mk q).hom (a3b3_imageCycle i inferInstance)).preimage
    U'.ι.continuous
  have hdimV : topologicalKrullDim V.toScheme ≤ (n : ℕ) := by
    rw [a3b4a_gysin_reduced_closed_dimension_eq] at hdim
    refine le_trans ?_ hdim
    have hmem : ∀ v : V.toScheme, (⟨i (V.ι v), v.2⟩ : U'.toScheme) ∈ (S' : Set U'.toScheme) := by
      intro v
      change i (V.ι v) ∈ (a3b4a_classAlgebraicSupport q (a3b3_imageCycle i inferInstance) : Set Z)
      rw [a3b4g_classAlgebraicSupport_imageCycle]
      exact ⟨_, rfl⟩
    let f : V.toScheme → (S' : Set U'.toScheme) := fun v => ⟨⟨i (V.ι v), v.2⟩, hmem v⟩
    have hf : IsInducing f := by
      have hcomp : IsInducing ((fun z : (S' : Set U'.toScheme) => U'.ι z.1) ∘ f) :=
        (IsClosedImmersion.isClosedEmbedding i).isInducing.comp V.ι.isOpenEmbedding.isInducing
      refine IsInducing.of_comp ?_ (U'.ι.continuous.comp continuous_subtype_val) hcomp
      refine Continuous.subtype_mk ?_ _
      exact (U'.ι.isOpenEmbedding.isInducing.continuous_iff).mpr
        (i.continuous.comp V.ι.continuous)
    exact hf.topologicalKrullDim_le
  have hVw : ∀ w : ComplexPoint (Over.mk (i ≫ q)), Point.map φ w ∈ Φ.source →
      w.underlying ∈ V := fun w hw => hU' _ hw
  obtain ⟨N₃, hN₃, hgood⟩ := a3b4g_generic_slice_parameters i hi Φ hΦ U g hΦU hΦg V hdimV hVw
    B hB hBgen
  intro ε hε
  obtain ⟨a, ha, hnot⟩ := a3b4a_gysin_small_parameter_avoiding_null_sets
    (fun b : Bool => if b then B₁ else N₃) (fun b => by cases b <;> simp [hB₁, hN₃])
    (min ε δ) (lt_min hε hδ)
  have haδ : ‖a‖ < δ := ha.trans_le (min_le_right ε δ)
  refine ⟨a, ha.trans_le (min_le_left ε δ), fun v hv hs => ⟨?_, ?_⟩⟩
  · obtain ⟨htarget, heq⟩ := hF a haδ v (Metric.ball_subset_closedBall hv)
    have hy : F (a, v) ∈ Φ.source := heq.symm ▸ Φ.map_target htarget
    have hcoord : Φ (F (a, v)) = (a, v) := by rw [heq, Φ.right_inv htarget]
    have hn : (Φ (F (a, v))).1 ∉ B₁ := by
      rw [hcoord]
      exact hnot true
    obtain ⟨C, hC, hd⟩ := hnormal (F (a, v)) hy (hU' _ hy) hs hn
    simp only [hcoord] at hd
    refine ⟨C, hC.symm, 1, by simp only [Matrix.det_one, ne_eq, one_ne_zero, not_false_eq_true],
      ?_⟩
    have hder := a3b4a_gysin_disk_family_derivative Φ F ρ a v hv
      (fun u hu => (hF a haδ u hu).2) (fun y => (C.chart y).2)
      (ContinuousLinearMap.id ℂ (Fin c → ℂ)) hd
    have hid : ((1 : Matrix (Fin c) (Fin c) ℂ).mulVecLin.toContinuousLinearMap :
        (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) = ContinuousLinearMap.id ℂ (Fin c → ℂ) := by
      ext u k
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_one,
        LinearMap.id_apply, ContinuousLinearMap.id_apply]
    rw [hid]
    exact hder
  · intro w hwF
    obtain ⟨htarget, heq⟩ := hF a haδ v (Metric.ball_subset_closedBall hv)
    have hwF' : Point.map φ w = F (a, v) := hwF
    have hwΦ : Point.map φ w ∈ Φ.source := by
      rw [hwF', heq]
      exact Φ.map_target htarget
    have hcoord : (Φ (Point.map φ w)).1 = a := by rw [hwF', heq, Φ.right_inv htarget]
    have haN : (Φ (Point.map φ w)).1 ∉ N₃ := by
      rw [hcoord]
      exact hnot false
    obtain ⟨hwB, hwdim, hwsl⟩ := hgood w hwΦ haN
    refine ⟨hΦU hwΦ, hwB, hwdim, ?_⟩
    have h := hwsl (hΦU hwΦ)
    rw [hcoord] at h
    exact h

end HodgeLean.Adapters
