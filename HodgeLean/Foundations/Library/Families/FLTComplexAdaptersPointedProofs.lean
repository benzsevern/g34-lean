module

public import HodgeLean.Adapters.DegreeOneLatticeDefs
public import HodgeLean.Foundations.Library.Families.ThetaAmpleUniformization
import HodgeLean.Adapters.UniformizationBiholomorphic
import HodgeLean.Foundations.Program.RelativeTorusKernel
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # Proof obligation for comparing the marked and exponential covers -/

public section

open AlgebraicGeometry CategoryTheory Manifold TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped ContDiff

namespace HodgeLean.Foundations.Library.Families.FLTComplexAdaptersPointedProofs

private theorem lattice_coordinates {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (b : Module.Basis ι ℝ V)
    (f : (ι → ℤ) →ₗ[ℤ] V) (hb : ∀ i, b i = f (Pi.basisFun ℤ ι i))
    (v : ι → ℤ) : b.equivFun.symm (fun i ↦ (v i : ℝ)) = f v := by
  rw [Module.Basis.equivFun_symm_apply]
  simp only [hb, Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_sum]
  congr 1
  simpa only [Pi.basisFun_equivFun, LinearEquiv.refl_apply] using
    (Pi.basisFun ℤ ι).sum_equivFun v

private theorem dense_lattice_lines {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (b : Module.Basis ι ℝ V)
    (f : (ι → ℤ) →ₗ[ℤ] V) (hb : ∀ i, b i = f (Pi.basisFun ℤ ι i)) :
    DenseRange (fun p : ℝ × (ι → ℤ) ↦ p.1 • f p.2) := by
  let g := b.equivFun.symm.toContinuousLinearEquiv
  have hd : DenseRange (fun q : ι → ℚ ↦ g (fun i ↦ (q i : ℝ))) :=
    g.surjective.denseRange.comp (DenseRange.piMap fun _ ↦ Rat.denseRange_cast) g.continuous
  apply hd.mono
  rintro _ ⟨q, rfl⟩
  let D : ℕ := ∏ i, (q i).den
  have hD : (D : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (q i).den_ne_zero : D ≠ 0)
  have hdiv (i : ι) : (q i).den ∣ D :=
    Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i)
  choose k hk using hdiv
  let v (i : ι) : ℤ := (q i).num * (k i : ℤ)
  refine ⟨((D : ℝ)⁻¹, v), ?_⟩
  change (D : ℝ)⁻¹ • f v = b.equivFun.symm (fun i ↦ (q i : ℝ))
  apply b.equivFun.injective
  rw [← lattice_coordinates b f hb v, map_smul, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  funext i
  change (D : ℝ)⁻¹ * (v i : ℝ) = (q i : ℝ)
  have hden : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
  have hDi : (D : ℝ) = ((q i).den : ℝ) * (k i : ℝ) := by exact_mod_cast hk i
  rw [Rat.cast_def]
  simp only [v, Int.cast_mul, Int.cast_natCast]
  field_simp
  rw [hDi]
  ring

private theorem differentiableAt_coverComparison
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X)
    (e : b5_V (Fin u.rank → ℤ) u.filtration ≃L[ℝ] (Fin (dim X.left) → ℂ))
    (he : ∀ z, u.cover z = (complexExponential X (dim X.left) (e z)).toMul) :
    DifferentiableAt ℂ e 0 := by
  obtain ⟨chart, hzero, hchart, hinv⟩ :=
    spec_complexExponential_localBiholomorph X (dim X.left) 0
  let U : Opens (ComplexPoint X) := ⟨chart.target, chart.open_target⟩
  have hsource : ∀ᶠ z in nhds 0, e z ∈ chart.source :=
    e.continuous.continuousAt.eventually_mem
      (chart.open_source.mem_nhds (by rwa [map_zero]))
  have htarget : u.cover 0 ∈ U := by
    have h0 : (complexExponential X (dim X.left) 0).toMul = chart 0 := hchart hzero
    rw [he, map_zero, h0]
    exact chart.map_source hzero
  have hnhds : u.cover ⁻¹' (U : Set (ComplexPoint X)) ∈ nhds 0 :=
    (U.isOpen.preimage u.continuous_cover).mem_nhds htarget
  apply differentiableAt_pi.mpr
  intro i
  let g (x : ComplexPoint X) : ℂ := chart.symm x i
  have hg : ContMDiffOn 𝓘(ℂ, Fin (dim X.left) → ℂ) 𝓘(ℂ, ℂ) ω g U :=
    (ContinuousLinearMap.proj (R := ℂ) i).contMDiff.comp_contMDiffOn hinv
  have hhol : (f4_analytification X).IsHolFun (fun x : U ↦ g x) :=
    (f4_isHolFun_iff_contMDiffOn X (dim X.left) g U.isOpen).mpr hg
  obtain ⟨G, hG, hvalue⟩ := (u.holomorphic_iff U _).mp hhol
  apply (hG.differentiableAt hnhds).congr_of_eventuallyEq
  filter_upwards [hsource, hnhds] with z hz hzu
  have hval : g (u.cover z) = G z := hvalue ⟨z, hzu⟩
  have hpoint : (complexExponential X (dim X.left) (e z)).toMul = chart (e z) :=
    hchart hz
  rw [he z, hpoint] at hval
  change chart.symm (chart (e z)) i = G z at hval
  rwa [chart.left_inv hz] at hval

theorem exists_pointedCoverEquiv_of_latticeLoops_aux
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X)
    (ν : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ))
    (hloop : ∀ (l : abelianPeriodLattice X) (r : ℝ),
      u.cover ((r : ℂ) • b5_lattice (Fin u.rank → ℤ) u.filtration (ν l)) =
        abelianLatticeLoop X l (r : UnitAddCircle)) :
    ∃ c : b5_V (Fin u.rank → ℤ) u.filtration ≃L[ℂ] (Fin (dim X.left) → ℂ),
      (∀ z, u.cover z = (complexExponential X (dim X.left) (c z)).toMul) ∧
      ∀ l : abelianPeriodLattice X, c (b5_lattice (Fin u.rank → ℤ) u.filtration (ν l)) = l.val := by
  classical
  letI : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  let L := abelianPeriodLattice X
  letI : DiscreteTopology L := discrete_complexExponentialLattice X (dim X.left)
  letI : IsZLattice ℝ L := isZLattice_complexExponentialLattice X (dim X.left)
  let b := Pi.basisFun ℤ (Fin u.rank)
  obtain ⟨a, ha⟩ := b2_latticeMap_basis b u.filtration u.weightOne
  let α := a.map ((b2_coord _).restrictScalars ℝ)
  let f := b5_lattice (Fin u.rank → ℤ) u.filtration
  have hα (i : Fin u.rank) : α i = f (b i) := by
    change b2_coord _ (a i) = _
    rw [ha]
    rfl
  let marking : (Fin u.rank → ℤ) ≃ₗ[ℤ] L := ν.symm.toIntLinearEquiv
  let β := (b.map marking).ofZLatticeBasis ℝ L
  let p := L.subtype.comp marking.toLinearMap
  have hβ (i : Fin u.rank) : β i = p (b i) :=
    (b.map marking).ofZLatticeBasis_apply ℝ L i
  let e := (α.equivFun.trans β.equivFun.symm).toContinuousLinearEquiv
  have hperiod (l : abelianPeriodLattice X) : e (f (ν l)) = l.val := by
    change β.equivFun.symm (α.equivFun (f (ν l))) = _
    rw [← lattice_coordinates α f hα (ν l), LinearEquiv.apply_symm_apply,
      lattice_coordinates β p hβ (ν l)]
    change (ν.symm (ν l)).val = l.val
    rw [ν.symm_apply_apply]
  have hcover : ∀ z, u.cover z = (complexExponential X (dim X.left) (e z)).toMul := by
    have h := (dense_lattice_lines α f hα).equalizer u.continuous_cover
      ((continuous_complexExponential X (dim X.left)).comp e.continuous) (by
        funext ⟨r, v⟩
        obtain ⟨l, rfl⟩ := ν.surjective v
        change u.cover (r • f (ν l)) = (complexExponential X (dim X.left)
          (e (r • f (ν l)))).toMul
        rw [map_smul, hperiod, ← Complex.coe_smul r (f (ν l)), hloop,
          complexExponential_smul]
        rfl)
    exact congrFun h
  have hd := differentiableAt_coverComparison X u e hcover
  let D := fderiv ℂ e 0
  have hD : D.restrictScalars ℝ = e.toContinuousLinearMap :=
    (hd.hasFDerivAt.restrictScalars ℝ).unique e.toContinuousLinearMap.hasFDerivAt
  have happly (z : b5_V (Fin u.rank → ℤ) u.filtration) : D z = e z :=
    DFunLike.congr_fun hD z
  have hbij : Function.Bijective D :=
    ⟨fun x y hxy ↦ e.injective ((happly x).symm.trans (hxy.trans (happly y))),
      fun y ↦ ⟨e.symm y, (happly _).trans (e.apply_symm_apply y)⟩⟩
  let c := (LinearEquiv.ofBijective D.toLinearMap hbij).toContinuousLinearEquiv
  have hc (z : b5_V (Fin u.rank → ℤ) u.filtration) : c z = e z := happly z
  exact ⟨c, fun z ↦ (hc z).symm ▸ hcover z, fun l ↦ (hc _).trans (hperiod l)⟩

#print axioms exists_pointedCoverEquiv_of_latticeLoops_aux

end HodgeLean.Foundations.Library.Families.FLTComplexAdaptersPointedProofs
