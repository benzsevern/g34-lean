module

public import HodgeLean.Foundations.Program.G34Native.SupplierCurveModelsDefs
public import HodgeLean.Foundations.Program.RiemannSurfaceQuotient
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryModelTower
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryAlgebraicInjection
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryAlgebraicGalois
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryComplexFibers

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program

set_option maxRecDepth 4000 in
/-- Existence of the algebraic curve models of a supplier's quotient tower on a Galois cover.
The analytic quotients come from `rsq_exists_manifold`, the algebraic models and maps from
`s0_curve_model_tower`, and the pullback facts from `s0_algebraic_curve_pullback_injective`
and `s0_algebraic_galois_range`. -/
theorem supplierCurveModels_nonempty_aux {G : Type} [Group G] [Finite G] {n : ℕ}
    (cover : G34Native.GaloisCurveCover G n) (S : SupplierChartData G) :
    Nonempty (SupplierCurveModels cover S) := by
  classical
  have hH : ∀ h : S.H, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : cover.C ↦ h • x) :=
    fun h ↦ cover.holomorphic_action h
  have hK : ∀ h : S.χ.ker, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : cover.C ↦ h • x) :=
    fun h ↦ hH h
  letI := rsq_t2Space (Module.finrank_self ℂ) (fun h ↦ (hH h).continuous)
  letI := rsq_t2Space (Module.finrank_self ℂ) (fun h ↦ (hK h).continuous)
  obtain ⟨cy, hy, hπy⟩ := rsq_exists_manifold (Module.finrank_self ℂ) hK
  obtain ⟨cz, hz, hπz⟩ := rsq_exists_manifold (Module.finrank_self ℂ) hH
  letI := cy
  letI := cz
  letI := hy
  letI := hz
  letI := rsq_faithful_quotient (Module.finrank_self ℂ) hH S.χ.ker
  have hcoarsen : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_coarsen (X := cover.C) S.χ.ker) :=
    rsq_contMDiff_of_comp (Module.finrank_self ℂ) hK hπy _ hπz
  have hact : ∀ u : S.H ⧸ S.χ.ker,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : rsq_Quot S.χ.ker cover.C ↦ u • y) := by
    intro u
    induction u using QuotientGroup.induction_on with
    | H h =>
      exact rsq_contMDiff_of_comp (Module.finrank_self ℂ) hK hπy _ (hπy.comp (hH h))
  have hinv : ∀ (u : S.H ⧸ S.χ.ker) (y : rsq_Quot S.χ.ker cover.C),
      rsq_coarsen S.χ.ker (u • y) = rsq_coarsen S.χ.ker y := by
    intro u y
    induction u using QuotientGroup.induction_on with
    | H h =>
      induction y using Quotient.inductionOn' with
      | h x => exact MulAction.orbitRel.Quotient.quotient_smul_eq
  obtain ⟨C₀, Y₀, Z₀, hCi, hCs, hCp, hYi, hYs, hYp, hZi, hZs, hZp,
      hCd, hYd, hZd, eC, eY, eZ, hC, hCi', hY, hYi', hZ, hZi',
      q, p, a, hq', hp', ha, ha1, ham, hai, hap⟩ :=
    s0_curve_model_tower cover.C (rsq_Quot S.χ.ker cover.C) (rsq_Quot S.H cover.C)
      (S.H ⧸ S.χ.ker) (rsq_proj S.χ.ker cover.C) (rsq_coarsen S.χ.ker) hπy hcoarsen hact hinv
  letI := hCi
  letI := hCs
  letI := hCp
  letI := hYi
  letI := hYs
  letI := hYp
  letI := hZi
  letI := hZs
  letI := hZp
  have hqi := s0_algebraic_curve_pullback_injective (rsq_proj S.χ.ker cover.C) hπy
    (rsq_proj_nonconstant (H := S.χ.ker) (X := cover.C) (Module.finrank_self ℂ))
    C₀ Y₀ eC eY q hq'
  have hqr := s0_algebraic_galois_range hK (rsq_proj S.χ.ker cover.C) hπy
    (rsq_proj_isGaloisCover S.χ.ker cover.C) C₀ Y₀ eC eY q hq'
  have : IsProper (q.left ≫ Y₀.hom) := by rw [Over.w]; infer_instance
  have : IsProper q.left := IsProper.of_comp q.left Y₀.hom
  have : IsProper (p.left ≫ Z₀.hom) := by rw [Over.w]; infer_instance
  have : IsProper p.left := IsProper.of_comp p.left Z₀.hom
  have hqfin : IsFinite q.left := by
    apply s0_finite_of_finite_complex_fibers C₀ Y₀ q
    intro y
    obtain ⟨y, rfl⟩ := eY.surjective y
    induction y using Quotient.inductionOn' with
    | h x₀ =>
      apply (Set.finite_range (fun k : S.χ.ker ↦ eC (k • x₀))).subset
      intro c hc
      obtain ⟨x, rfl⟩ := eC.surjective c
      have hc' : Point.map q (eC x) = eY (rsq_proj S.χ.ker cover.C x₀) := hc
      have hxx : rsq_proj S.χ.ker cover.C x = rsq_proj S.χ.ker cover.C x₀ :=
        eY.injective ((hq' x).symm.trans hc')
      obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact hxx)
      exact ⟨k, congrArg eC hk⟩
  have hpfin : IsFinite p.left := by
    apply s0_finite_of_finite_complex_fibers Y₀ Z₀ p
    intro z
    obtain ⟨z, rfl⟩ := eZ.surjective z
    induction z using Quotient.inductionOn' with
    | h x₀ =>
      apply (Set.finite_range
        (fun u : S.H ⧸ S.χ.ker ↦ eY (u • rsq_proj S.χ.ker cover.C x₀))).subset
      intro c hc
      obtain ⟨w, rfl⟩ := eY.surjective c
      induction w using Quotient.inductionOn' with
      | h x =>
        have hc' : Point.map p (eY (rsq_proj S.χ.ker cover.C x)) =
            eZ (rsq_proj S.H cover.C x₀) := hc
        have hxx : rsq_proj S.H cover.C x = rsq_proj S.H cover.C x₀ :=
          eZ.injective ((hp' _).symm.trans hc')
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact hxx)
        refine ⟨QuotientGroup.mk g, ?_⟩
        change eY (rsq_proj S.χ.ker cover.C (g • x₀)) = eY (rsq_proj S.χ.ker cover.C x)
        rw [hg]
  exact ⟨{
    chartY := cy, manifoldY := hy, chartZ := cz, manifoldZ := hz
    C₀ := C₀, Y := Y₀, Z := Z₀
    integralC := hCi, smoothC := hCs, projectiveC := hCp
    integralY := hYi, smoothY := hYs, projectiveY := hYp
    integralZ := hZi, smoothZ := hZs, projectiveZ := hZp
    dimC := hCd, dimY := hYd, dimZ := hZd
    eC := eC, eY := eY, eZ := eZ
    eC_holomorphic := hC, eC_inv_holomorphic := hCi'
    eY_holomorphic := hY, eY_inv_holomorphic := hYi'
    eZ_holomorphic := hZ, eZ_inv_holomorphic := hZi'
    qC := q, finiteCurveQuotient := hqfin, q_square := hq'
    a := a, a_one := ha1, a_mul := ham, a_injective := hai, point_action := ha
    p₀ := p, finiteP := hpfin, a_over := hap, p_square := hp'
    q_pullback_injective := hqi
    q_pullback_range := fun x ↦ hqr x }⟩

end HodgeLean.Foundations.Program
