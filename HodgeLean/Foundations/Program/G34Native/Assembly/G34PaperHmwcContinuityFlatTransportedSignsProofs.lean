module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodPolarizationProofs
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.RelativeGlobalFunctions
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_iso_eq_of_pullback_section_map_eq_of_surjective_appTop

/-! # Locally constant graph signs of the transported HMWC line -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory Filter TopologicalSpace
open HodgeLean.Papers HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
open scoped CategoryTheory.MonObj TensorProduct Topology

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity

open BoundaryPeriodTorus

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "I" => (Fin 4 ⊕ Fin 4) × Fin 2
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

private theorem sign_eq_of_one_iff {s t : ℂ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h : s = 1 ↔ t = 1) : s = t := by
  rcases hs with hs | hs
  · exact hs.trans (h.mp hs).symm
  · rcases ht with ht | ht
    · have hneg : (-1 : ℂ) ≠ 1 := by norm_num
      exact (hneg (hs.symm.trans (h.mpr ht))).elim
    · exact hs.trans ht.symm

private theorem normalizedInversion_iso_eq (m : B) (L : Line ((F).univ m).X.left)
    (N M : NormalizedInversion L ι[((F).univ m).X].left η[((F).univ m).X].left) :
    N.iso = M.iso := by
  let V := (F).univ m
  let X := V.X
  letI : IsIntegral X.left := V.integral
  letI : IsProjective X.hom := V.projective
  let i := ι[X].left
  let z := η[X].left
  have hz : z ≫ X.hom = 𝟙 _ := Over.w η[X]
  haveI := projective_global_appTop_isIso X
  have hL : Scheme.Modules.IsInvertible L.module := by
    constructor
    intro x
    obtain ⟨U, hx, ⟨e⟩⟩ := L.trivial x
    exact ⟨U, hx, ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.module).symm ≪≫ e⟩⟩
  apply Scheme.Modules.IsInvertible.iso_eq_of_pullback_section_map_eq_of_surjective_appTop
    X.hom z hz (ConcreteCategory.bijective_of_isIso X.hom.appTop).surjective
    _ _ (hL.pullback i)
  have h := congrArg Iso.hom (N.normalized.trans M.normalized.symm)
  let a := ((Scheme.Modules.pullbackCongr N.zero_fixed).app L.module).inv
  let b := ((Scheme.Modules.pullbackComp z i).app L.module).inv
  change a ≫ b ≫ (Scheme.Modules.pullback z).map N.iso.hom =
    a ≫ b ≫ (Scheme.Modules.pullback z).map M.iso.hom at h
  exact (cancel_epi b).mp ((cancel_epi a).mp h)

/-- Two graph sign functions of one line agree, since its normalized inversion lift is unique.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3, for
normalized lifts; G34 v1.5, §6, proof of `thm:transfer`, TeX lines 369–371, for the marking. -/
theorem graphSigns_unique (m : B) (L : Line ((F).univ m).X.left) {s t : Λ → ℂ}
    (hs : GraphSigns m L s) (ht : GraphSigns m L t) : s = t := by
  obtain ⟨N, hN⟩ := hs
  obtain ⟨M, hM⟩ := ht
  have hIso := normalizedInversion_iso_eq m L N M
  funext l
  obtain ⟨_, hv, htest⟩ := hN l
  obtain ⟨_, hw, htest'⟩ := hM l
  rw [hIso] at htest
  exact sign_eq_of_one_iff hv hw (htest.symm.trans htest')

private theorem fixedLineAction_eq_refl_congr {Y T : Scheme} (L : Line Y) (neg : Y ⟶ Y)
    {j k : T ⟶ Y} (h : j = k) (hj : j ≫ neg = j) (hk : k ≫ neg = k)
    (φ : (Scheme.Modules.pullback neg).obj L.module ≅ L.module) :
    fixedLineAction L neg j hj φ = Iso.refl _ ↔ fixedLineAction L neg k hk φ = Iso.refl _ := by
  subst k
  rfl

private theorem graphSigns_eq_of_halfPeriod_eq (m : B) (L : Line ((F).univ m).X.left)
    {s : Λ → ℂ} (hs : GraphSigns m L s) {l k : Λ}
    (h : graphPeriodPoint m ((2 : ℝ)⁻¹) l = graphPeriodPoint m ((2 : ℝ)⁻¹) k) : s l = s k := by
  obtain ⟨N, hN⟩ := hs
  obtain ⟨hl, hv, htest⟩ := hN l
  obtain ⟨hk, hw, htest'⟩ := hN k
  have haction := fixedLineAction_eq_refl_congr L _ (congrArg Over.Hom.left h) hl hk N.iso
  exact sign_eq_of_one_iff hv hw (htest.symm.trans (haction.trans htest'))

private theorem quotient_half_add_double {G V : Type*} [AddCommGroup G] [AddCommGroup V]
    [Module ℂ V] (P : G →+ V) (l k : G) :
    QuotientAddGroup.mk' P.range (Complex.ofReal ((2 : ℝ)⁻¹) • P (l + (k + k))) =
      QuotientAddGroup.mk' P.range (Complex.ofReal ((2 : ℝ)⁻¹) • P l) := by
  let q := QuotientAddGroup.mk' P.range
  let c := Complex.ofReal ((2 : ℝ)⁻¹)
  change q (c • P (l + (k + k))) = q (c • P l)
  have hk : q (P k) = 0 := (QuotientAddGroup.eq_zero_iff (P k)).mpr ⟨k, rfl⟩
  have hreal : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
  have hc : c + c = 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one, c] using congrArg Complex.ofReal hreal
  have hsmul : c • (P k + P k) = P k := by
    rw [smul_add, ← add_smul, hc, one_smul]
  rw [P.map_add l (k + k), P.map_add k k, smul_add c (P l), hsmul, q.map_add, hk, add_zero]

private theorem graphHalfPeriod_add_double (m : B) (l k : Λ) :
    graphPeriodPoint m ((2 : ℝ)⁻¹) (l + (k + k)) = graphPeriodPoint m ((2 : ℝ)⁻¹) l := by
  let P := b2_latticeMap Λ (filtration m)
  let q := QuotientAddGroup.mk' P.range
  let c := Complex.ofReal ((2 : ℝ)⁻¹)
  let Q : (ℂ ⊗[ℤ] Λ) →ₗ[ℂ] ((ℂ ⊗[ℤ] Λ) ⧸ filtration m) := (filtration m).mkQ
  let T := Q.comp graphQuotientLift
  have hP (a : Λ) : T (graphPeriodShift m a) = P a :=
    BoundaryPeriodPolarizationProofs.graphPeriodShift_mkQ m a
  have hq (a : Λ) : q (T (c • graphPeriodShift m a)) = q (c • P a) :=
    congrArg q ((T.map_smul c (graphPeriodShift m a)).trans (congrArg (c • ·) (hP a)))
  unfold graphPeriodPoint
  congr 1
  exact (hq (l + (k + k))).trans ((quotient_half_add_double P l k).trans (hq l).symm)

private def parityRepresentative (r : I → Fin 2) : Λ := fun i ↦ (r i).val

private def parity (l : Λ) (i : I) : Fin 2 := ⟨(l i % 2).toNat, by omega⟩

private theorem graphSigns_reduce_parity (m : B) (L : Line ((F).univ m).X.left)
    {s : Λ → ℂ} (hs : GraphSigns m L s) (l : Λ) : s l = s (parityRepresentative (parity l)) := by
  let k : Λ := fun i ↦ l i / 2
  have hl : l = parityRepresentative (parity l) + (k + k) := by
    funext i
    change l i = ((l i % 2).toNat : ℤ) + (l i / 2 + l i / 2)
    omega
  have h : graphPeriodPoint m ((2 : ℝ)⁻¹) l =
      graphPeriodPoint m ((2 : ℝ)⁻¹) (parityRepresentative (parity l)) :=
    (congrArg (graphPeriodPoint m ((2 : ℝ)⁻¹)) hl).trans (graphHalfPeriod_add_double _ _ _)
  exact graphSigns_eq_of_halfPeriod_eq m L hs h

private def chartSigns {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B}
    {D : AffineFamily C U} {E : SymmetricFamily D} (A : HalfPeriodAction E) (w : U) (l : Λ) : ℂ :=
  Point.evaluate ⊤ (frameScalar A.action ⊤ : Γ(E.family.twoTorsion.left, ⊤)) (A.lift l w)

private theorem chartSigns_isLocallyConstant {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B}
    {D : AffineFamily C U} {E : SymmetricFamily D} (A : HalfPeriodAction E)
    (hp : ∀ m, IsMonHom (C.fibreIso m).hom) : IsLocallyConstant (chartSigns A) := by
  have hscalar := (regularInvolutionScalar_isLocallyConstant _ A.squares).1
  have hpoint (w : U) : GraphSigns w.val (C.transportedLine w.val) (chartSigns A w) :=
    graphSigns_of_chartHalfPeriodAction A w (hp w.val)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro w
  have hfinite : ∀ᶠ v in 𝓝 w, ∀ r : I → Fin 2,
      chartSigns A v (parityRepresentative r) = chartSigns A w (parityRepresentative r) :=
    Filter.eventually_all.mpr fun r ↦
      (hscalar.comp_continuous (A.lift (parityRepresentative r)).continuous).eventually_eq w
  filter_upwards [hfinite] with v hv
  funext l
  exact (graphSigns_reduce_parity _ _ (hpoint v) l).trans
    ((hv (parity l)).trans (graphSigns_reduce_parity _ _ (hpoint w) l).symm)

/-- The regular chart actions give a locally constant function of the marked half-period signs
of the transported line.
Source: G34 v1.5, §2.1 and §6, proof of Theorem `thm:transfer`, TeX lines 150 and 369–371
(checked against source), for the universal family and transported marking. -/
theorem exists_locallyConstantTransportedSigns : FlatTransportedSigns := by
  classical
  intro n hn C hp hcharts
  choose U hU D E hA using hcharts
  let A (m : B) := (hA m).some
  let center (m : B) : U m := ⟨m, hU m⟩
  let s (m : B) := chartSigns (A m) (center m)
  have hs (m : B) : GraphSigns m (C.transportedLine m) (s m) :=
    graphSigns_of_chartHalfPeriodAction (A m) (center m) (hp m)
  refine ⟨s, (IsLocallyConstant.iff_eventually_eq s).mpr ?_, hs⟩
  intro m
  have hlocal := (chartSigns_isLocallyConstant (A m) hp).eventually_eq (center m)
  have hagree (w : U m) : s w.val = chartSigns (A m) w :=
    graphSigns_unique w.val (C.transportedLine w.val) (hs w.val)
      (graphSigns_of_chartHalfPeriodAction (A m) w (hp w.val))
  rw [← (U m).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (center m)]
  exact Filter.eventually_map.mpr (hlocal.mono fun w hw ↦ (hagree w).trans hw)

#print axioms exists_locallyConstantTransportedSigns

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity
