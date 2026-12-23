module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicMarkedDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliA2WU0
public import HodgeLean.Foundations.Library.Hilbert.CTrimFramedComparison
public import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedComparison
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_ideal_fg_forall_isPullback_isThetaAdapted_iff_map_eq_bot
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_thetaTypeLocally_of_isThetaAdapted
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_id
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)
open HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W (g34Delta)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "N(" b ")" => GraphCubeFrameData.n (graphCubeFrameAt b)
local notation "Retained(" q ", " s ")" => {w // q w s ≠ 0}

namespace G34RetainedCubicCompareProofs

/-- A framed base change on a specified morphism is a structured FLT pullback: its
polarized clause, line isomorphism and embedded clause are the five entries.
Source: FLT, fermats-last-theorem (2026), at 6e837e75, Definition
`FramedPolarisedAbelianScheme.IsPullback` (checked against the port). -/
theorem isPullback_of_framedBaseChangeAlong {S T : Type} [CommRing S] [CommRing T] {N n : ℕ}
    {φ : S →+* T} {F_S : FramedPolarisedAbelianScheme 8 N n S}
    {F_T : FramedPolarisedAbelianScheme 8 N n T} {j : F_T.A ⟶ F_S.A}
    (h : FramedBaseChangeAlong φ F_S F_T j) :
    FramedPolarisedAbelianScheme.IsPullback φ F_S F_T := by
  obtain ⟨hsq, hmul, hlevel, _⟩ := h.polarized
  obtain ⟨e, _⟩ := h.sections
  exact ⟨j, hsq, hmul, hlevel, ⟨e⟩, h.embedded⟩

/-- Theta type over a coefficient ring from theta-adapted structured base changes along
evaluations that jointly detect elements of the ring. The closed theta-adapted locus
pulls back to an ideal killed by every evaluation, hence zero.
Source: FLT, fermats-last-theorem (2026), at 6e837e75, Thm.
`FramedPolarisedAbelianScheme.exists_ideal_fg_forall_isPullback_isThetaAdapted_iff_map_eq_bot`,
Thm. `FramedPolarisedAbelianScheme.isPullback_id` and Thm.
`FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted` (checked against the port). -/
theorem thetaTypeLocally_of_detecting_evaluations {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (hδd : ∏ i, δ i = N + 1) (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {S W : Type} [CommRing S] [Algebra ℂ S] (q : W → S →ₐ[ℂ] ℂ)
    (hdet : ∀ r, (∀ w, q w r = 0) → r = 0)
    (X : FramedPolarisedAbelianScheme g N n S) (Y : W → FramedPolarisedAbelianScheme g N n ℂ)
    (hY : ∀ w, FramedPolarisedAbelianScheme.IsPullback (q w).toRingHom X (Y w))
    (hA : ∀ w, (Y w).IsThetaAdapted δ e) :
    PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme := by
  obtain ⟨ζ, hprim⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (N + 1) :=
    ⟨_, Complex.isPrimitiveRoot_exp (N + 1) (Nat.succ_ne_zero N)⟩
  have hζ : (algebraMap ℂ S ζ) ^ (N + 1) = 1 := by
    rw [← map_pow, hprim.pow_eq_one, map_one]
  have hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - (algebraMap ℂ S ζ) ^ j) := by
    intro j hj0 hjN
    have hu : IsUnit (1 - ζ ^ j) := isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt hj0.ne' hjN).symm)
    have hmap := hu.map (algebraMap ℂ S)
    rwa [map_sub, map_one, map_pow] at hmap
  obtain ⟨J, -, hJ⟩ :=
    FramedPolarisedAbelianScheme.exists_ideal_fg_forall_isPullback_isThetaAdapted_iff_map_eq_bot
      δ e _ hζ hζu X
  have hJbot : J = ⊥ := by
    refine (Submodule.eq_bot_iff J).mpr fun r hr ↦ hdet r fun w ↦ ?_
    have hmap := (hJ ℂ (q w).toRingHom (Y w) (hY w)).mp (hA w)
    have hmem : (q w).toRingHom r ∈ J.map (q w).toRingHom := Ideal.mem_map_of_mem _ hr
    rw [hmap, Ideal.mem_bot] at hmem
    exact hmem
  have hX : X.IsThetaAdapted δ e :=
    (hJ S (RingHom.id S) X (FramedPolarisedAbelianScheme.isPullback_id X)).mpr
      (by rw [Ideal.map_id, hJbot])
  exact FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted δ hδd e S _ hζ hζu S (𝟙 _) X hX

theorem retainedCubic_compareOnEvaluations_aux
    {b : wtr_Domain 4} {n : ℕ} {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀] [Algebra.FiniteType ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀} {s : R₀}
    {q_s : Retained(q₀, s) → Localization.Away s →ₐ[ℂ] ℂ}
    {F_S : FramedPolarisedAbelianScheme 8 (N(b)) n (Localization.Away s)}
    {F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ}
    (hn : 3 ≤ n) (C : A7MarkedEmbeddedFibres A₃ s q_s F_S (fun w ↦ F w.val))
    (hmarks : ∀ j, orderedMark F_S j ≫ C.model.hom ≫ C.J.subschemeι = C.η j)
    (δ : ∀ w, Over.mk (F w).f ≅ (boundary_g34_universalFamily.univ w.val.val).X)
    (hlabel : ∀ w j, orderedMark (F w) j ≫ (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val =
      retainedCubicMarkImage (b := b) n w.val j)
    (hframe : ∀ w, (F w).frame.toProj = (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val)
    (Z : Retained(q₀, s) → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ)
    (hZ : ∀ w, FramedPolarisedAbelianScheme.IsPullback (q_s w).toRingHom F_S (Z w)) :
    ∃ (H : Scheme) (M : ℕ)
      (ι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℂ))
      (_ : IsImmersion ι)
      (pt : ∀ (T : Type) [CommRing T] [Algebra ℂ T],
        FramedPolarisedAbelianScheme 8 (N(b)) n T →
          {h : (coefficientSpec T).left ⟶ H //
            h ≫ ι ≫ ProjSpace.π ℂ M = (coefficientSpec T).hom}),
      ∀ w : Retained(q₀, s),
        (pt ℂ (Z w)).1 = (coefficientSpecMap (q_s w)).left ≫ (pt (Localization.Away s) F_S).1 ∧
        (pt ℂ (F w.val)).1 =
          (coefficientSpecMap (q_s w)).left ≫ (pt (Localization.Away s) F_S).1 ∧
        ∃ e : (Z w).A ≅ (F w.val).A,
          e.hom ≫ (F w.val).f = (Z w).f ∧
          e.hom ≫ (F w.val).frame.toProj = (Z w).frame.toProj ∧
          (∀ l, orderedMark (Z w) l ≫ e.hom = orderedMark (F w.val) l) ∧
          e.hom ≫ (δ w.val).hom.left ≫ retainedCubicImmersion (b := b) w.val.val =
            (Z w).frame.toProj ∧
          ∀ l, orderedMark (Z w) l ≫ e.hom ≫ (δ w.val).hom.left ≫
              retainedCubicImmersion (b := b) w.val.val =
            retainedCubicMarkImage (b := b) n w.val.val l := by
  have hnC : IsUnit ((n : ℕ) : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hF (w : Retained(q₀, s)) :
      FramedPolarisedAbelianScheme.IsPullback (q_s w).toRingHom F_S (F w.val) :=
    isPullback_of_framedBaseChangeAlong (ctrim_framedComparisonAt C hmarks w)
  obtain ⟨H, M, ι, hι, pt, hpt⟩ := embeddedFramed_compare_on_evaluations hnC
    (AlgHom.id ℂ (Localization.Away s)) q_s q_s (fun w ↦ AlgHom.comp_id (q_s w)) F_S
    (fun w ↦ F w.val) hF
  refine ⟨H, M, ι, hι, pt, fun w ↦ ?_⟩
  obtain ⟨_, hY, hall⟩ := hpt w
  obtain ⟨hnatural, hcriterion⟩ := hall (Z w)
  obtain ⟨e, hbase, hembed, hzero, hlevel⟩ := hcriterion.mp (hnatural (hZ w))
  have hmark : ∀ l, orderedMark (Z w) l ≫ e.hom = orderedMark (F w.val) l := Fin.cases hzero hlevel
  refine ⟨hnatural (hZ w), hY, e, hbase, hembed, hmark, ?_, fun l ↦ ?_⟩
  · rw [← hframe]
    exact hembed
  · rw [← Category.assoc, hmark l]
    exact hlabel w.val l

theorem retainedCubic_thetaType_of_evaluatedFrame_aux
    {b : wtr_Domain 4} {n : ℕ} {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀} {s : R₀}
    {q_s : Retained(q₀, s) → Localization.Away s →ₐ[ℂ] ℂ}
    {F_S : FramedPolarisedAbelianScheme 8 (N(b)) n (Localization.Away s)}
    {F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ}
    (C : A7MarkedEmbeddedFibres A₃ s q_s F_S (fun w ↦ F w.val))
    (hmarks : ∀ j, orderedMark F_S j ≫ C.model.hom ≫ C.J.subschemeι = C.η j)
    (e : Fin (N(b) + 1) ≃ ((i : Fin 8) → ZMod (g34Delta i)))
    (hAdapted : ∀ w : Retained(q₀, s), (F w.val).IsThetaAdapted g34Delta e) :
    PolarisedAbelianScheme.ThetaTypeLocally g34Delta (Localization.Away s)
      F_S.toPolarisedAbelianScheme := by
  have hδd : ∏ i, g34Delta i = N(b) + 1 := by
    have hcard := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_pi] at hcard
    simp only [ZMod.card] at hcard
    exact hcard.symm
  exact thetaTypeLocally_of_detecting_evaluations g34Delta hδd e q_s C.detects F_S
    (fun w ↦ F w.val) (fun w ↦ isPullback_of_framedBaseChangeAlong (ctrim_framedComparisonAt C hmarks w))
    hAdapted

end G34RetainedCubicCompareProofs

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
