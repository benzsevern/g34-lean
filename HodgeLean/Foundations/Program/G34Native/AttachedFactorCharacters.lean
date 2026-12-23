module

public import HodgeLean.Foundations.Program.G34Native.AttachedPeriodComparison
public import HodgeLean.Foundations.Program.G34Native.CurveFactorSingularImage

@[expose] public section

/-! # The retained factor in rational characters of its actual cellular homology -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ}
  (D : GaloisCurveCover G r) (B : CurveFactorData D)
  (F : hg8_DeltaMap D.root D.C) (hv : Function.Injective F.vert)
  (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
  (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
local instance : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free

/-- The original factor inclusion evaluated on the supplied cellular cycles.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§1.2, 12.1;
Hatcher, Algebraic Topology, Theorem 2.35 and §3.A. -/
def CurveFactorData.toCellularCharacters :
    HQ (B.fiber D).X 1 →ₗ[ℚ] (hg2_H1 ℤ D.root →+ ℚ) :=
  (cellularSingularH1Characters F hv he ht).toLinearMap ∘ₗ B.toSingularH1 D

/-- The cellular map has no new normalization: it is the original normalized projector
character evaluated on the period of the same cellular cycle.
Source: Birkenhake–Lange, §12.1; the normalized character and integral period comparisons. -/
theorem CurveFactorData.toCellularCharacters_apply
    (u : HQ (B.fiber D).X 1) (z : hg2_H1 ℤ D.root) :
    B.toCellularCharacters D F hv he ht u z =
      saturatedCharacterExtension (b4_groupEnd ℂ B.coefficient) B.denominator
        B.projector_sq (B.h1 D u) (attachedPeriodEquiv D F hv he ht z) := by
  change singularH1Characters (TopCat.of D.C) (B.toSingularH1 D u) (hg8_H1map F z) = _
  let P := (b6m_period_comparison D.C).choose
  have h : curveSingularPeriods D (B.toSingularH1 D u) =
      saturatedCharacterExtension (b4_groupEnd ℂ B.coefficient) B.denominator
        B.projector_sq (B.h1 D u) := (curveSingularPeriods D).apply_symm_apply _
  have hz := congrArg (fun χ => χ (P (hg8_H1map F z))) h
  change singularH1Characters (TopCat.of D.C) (B.toSingularH1 D u)
    (P.symm (P (hg8_H1map F z))) = _ at hz
  rw [P.symm_apply_apply] at hz
  exact hz

/-- The actual factor remains embedded after evaluating on the cellular cycles.
Source: Hatcher, Theorem 2.35; `CurveFactorData.toSingularH1_injective`. -/
theorem CurveFactorData.toCellularCharacters_injective :
    Function.Injective (B.toCellularCharacters D F hv he ht) :=
  (cellularSingularH1Characters F hv he ht).injective.comp (B.toSingularH1_injective D)

/-- Its range consists exactly of the characters with the retained projector eigenvalue.
This formulation uses the actual cellular-to-period map and the original denominator.
Source: Birkenhake–Lange, §§5.3, 12.1; `CurveFactorData.mem_singularH1_range_iff`. -/
theorem CurveFactorData.mem_cellularCharacters_range_iff
    (χ : hg2_H1 ℤ D.root →+ ℚ) :
    χ ∈ LinearMap.range (B.toCellularCharacters D F hv he ht) ↔
      ∀ x : b3_periodLattice ℂ D.C,
        χ ((attachedPeriodEquiv D F hv he ht).symm (b4_groupEnd ℂ B.coefficient x)) =
          B.denominator • χ ((attachedPeriodEquiv D F hv he ht).symm x) := by
  let e := cellularSingularH1Characters F hv he ht
  have hrange : χ ∈ LinearMap.range (B.toCellularCharacters D F hv he ht) ↔
      e.symm χ ∈ LinearMap.range (B.toSingularH1 D) := by
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, (e.symm_apply_apply _).symm⟩
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      change e (B.toSingularH1 D u) = χ
      rw [hu, e.apply_symm_apply]
  rw [hrange, B.mem_singularH1_range_iff D]
  have hχ : ∀ x : b3_periodLattice ℂ D.C,
      curveSingularPeriods D (e.symm χ) x =
        χ ((attachedPeriodEquiv D F hv he ht).symm x) := by
    intro x
    have hx := e.apply_symm_apply χ
    have hz := congrArg (fun ψ => ψ ((attachedPeriodEquiv D F hv he ht).symm x)) hx
    change singularH1Characters (TopCat.of D.C) (e.symm χ)
      (hg8_H1map F ((attachedPeriodEquiv D F hv he ht).symm x)) = _ at hz
    have hp : hg8_H1map F ((attachedPeriodEquiv D F hv he ht).symm x) =
        (b6m_period_comparison D.C).choose.symm x := by
      apply (b6m_period_comparison D.C).choose.injective
      exact (attachedPeriodEquiv D F hv he ht).apply_symm_apply x |>.trans
        ((b6m_period_comparison D.C).choose.apply_symm_apply x).symm
    rw [hp] at hz
    exact hz
  simp only [hχ]

#print axioms CurveFactorData.toCellularCharacters
#print axioms CurveFactorData.toCellularCharacters_apply
#print axioms CurveFactorData.toCellularCharacters_injective
#print axioms CurveFactorData.mem_cellularCharacters_range_iff
end HodgeLean.Foundations.Program.G34Native
