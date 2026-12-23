module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodPolarizationProofs

/-!
Graph-cover polarization and local coordinates for its uniform third power.
Implication from the fixed normalized graph and retained fibre theta algebraization.
Global projective gluing and relative Hilbert containment remain separate steps.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers Module
open scoped ContDiff Manifold TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4
local notation "PeriodModel" => Fin (4 ^ 2) → ℂ
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ
local notation "Q" => weil_period_E (weil_period_diag 3 1)

/-- The graph factor depends holomorphically on both period and cover coordinate.
Source: `weil_period_frame_holomorphicOn` and `graphQuotientCoordinates`. -/
theorem graphPolarizationFactor_contMDiff (l : Λ) :
    ContMDiff (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Cover)) 𝓘(ℂ) ω
      (fun p : PeriodBase × Cover ↦ graphPolarizationFactor p.1 l p.2) :=
  graphPolarizationFactor_contMDiff_aux l

example (l : Λ) :
    ContMDiff (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Cover)) 𝓘(ℂ) ω
      (fun p : PeriodBase × Cover ↦ graphPolarizationFactor p.1 l p.2) :=
  graphPolarizationFactor_contMDiff l

/-- The lattice transition differs from the retained fibre factor by the displayed coboundary.
Source: `b5_H`, `b5_factor` and `graphPolarization_riemann`. -/
theorem graphPolarizationFactor_gauge (τ : PeriodBase) (l : Λ) (z : Cover) :
    graphPolarizationFactor τ l z * graphPolarizationGauge τ z =
      graphPolarizationGauge τ (z + graphPeriodShift τ l) *
        b5_factor Λ (filtration τ) (graphPolarization_weightOne τ) Q l
          (graphThetaCoordinates τ z) :=
  graphPolarizationFactor_gauge_aux τ l z

example (τ : PeriodBase) (l : Λ) (z : Cover) :
    graphPolarizationFactor τ l z * graphPolarizationGauge τ z =
      graphPolarizationGauge τ (z + graphPeriodShift τ l) *
        b5_factor Λ (filtration τ) (graphPolarization_weightOne τ) Q l
          (graphThetaCoordinates τ z) :=
  graphPolarizationFactor_gauge τ l z

/-- A local holomorphic list given on each fibre by a basis of cubic theta sections.
Source: Grauert, Publ. Math. IHES 5 (1960), §7, Satz 5 (direct image and base change). -/
theorem graphCubeLocalFrame_exists (τ : PeriodBase) :
    ∃ (U : TopologicalSpace.Opens PeriodBase) (_ : τ ∈ U) (n : ℕ)
      (sections : U × Cover → (Fin (n + 1) → ℂ)),
      ContMDiff (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Cover))
        𝓘(ℂ, Fin (n + 1) → ℂ) ω sections ∧
      ∀ υ : U, ∃ b : Basis (Fin (n + 1)) ℂ
        (b5_sections Λ (filtration υ.val) (graphPolarization_weightOne υ.val) Q 3),
        ∀ z i, sections (υ, z) i =
          graphPolarizationGauge υ.val z ^ 3 *
            (b i).val (graphThetaCoordinates υ.val z) :=
  graphCubeLocalFrame_exists_aux τ

example (τ : PeriodBase) :
    ∃ (U : TopologicalSpace.Opens PeriodBase) (_ : τ ∈ U) (n : ℕ)
      (sections : U × Cover → (Fin (n + 1) → ℂ)),
      ∀ (υ : U) (i : Fin (n + 1)), ∃ z : Cover, sections (υ, z) i ≠ 0 := by
  obtain ⟨U, hτ, n, sections, _, hbasis⟩ := graphCubeLocalFrame_exists τ
  refine ⟨U, hτ, n, sections, ?_⟩
  intro υ i
  obtain ⟨b, heval⟩ := hbasis υ
  by_contra! hz
  apply b.ne_zero i
  apply Subtype.ext
  funext w
  let coord := b2_coord ((ℂ ⊗[ℤ] Λ) ⧸ filtration υ.val)
  obtain ⟨v, hv⟩ := (filtration υ.val).mkQ_surjective (coord.symm w)
  let z := graphQuotientCoordinates υ.val v
  have hr : (filtration υ.val).mkQ v = (filtration υ.val).mkQ (graphQuotientLift z) :=
    (Submodule.Quotient.eq (filtration υ.val)).mpr
      (graphQuotientCoordinates_remainder_mem υ.val v)
  have hw : graphThetaCoordinates υ.val z = w := by
    change coord ((filtration υ.val).mkQ (graphQuotientLift z)) = w
    exact (congrArg coord (hr.symm.trans hv)).trans (coord.apply_symm_apply w)
  have hzero := (heval z i).symm.trans (hz z)
  rw [hw] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))

/-- A cubic theta basis gives the marked fibre immersion with the given point evaluations.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §4.5;
`b54_polynomial_proj_immersion` on the given basis and degree-one Proj evaluation. -/
theorem graphCubeFibreEmbedding (τ : PeriodBase) (n : ℕ)
    (b : Basis (Fin (n + 1)) ℂ
      (b5_sections Λ (filtration τ) (graphPolarization_weightOne τ) Q 3)) :
    ∃ j : (boundary_g34_universalFamily.univ τ).X.left ⟶
        ProjectiveSpace (Fin (n + 1)) (Spec ↧ℂ),
      IsClosedImmersion j ∧
      j ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ) =
        (boundary_g34_universalFamily.univ τ).X.hom ∧
      ∀ z : Cover,
        let values : Fin (n + 1) → ℂ := fun i ↦
          graphPolarizationGauge τ z ^ 3 * (b i).val (graphThetaCoordinates τ z)
        ∃ hn : values ≠ 0,
          (theta τ (QuotientAddGroup.mk ((filtration τ).mkQ (graphQuotientLift z)))).left ≫ j =
            ComplexProjectiveSpace.vectorToProjectiveSpace values hn :=
  graphCubeFibreEmbedding_aux τ n b

example (τ : PeriodBase) (n : ℕ)
    (b : Basis (Fin (n + 1)) ℂ
      (b5_sections Λ (filtration τ) (graphPolarization_weightOne τ) Q 3))
    (z : Cover) :
    (fun i ↦ graphPolarizationGauge τ z ^ 3 * (b i).val (graphThetaCoordinates τ z)) ≠ 0 := by
  obtain ⟨_, _, _, hvalues⟩ := graphCubeFibreEmbedding τ n b
  exact (hvalues z).choose

/-- The third power gives holomorphic coordinates locally in the period and closed immersions on the marked fibres.
Source: Grauert, Publ. Math. IHES 5 (1960), §7, Satz 5; Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§4.5, 7.3. -/
theorem graphCubeChart_exists (τ : PeriodBase) :
    ∃ (U : TopologicalSpace.Opens PeriodBase) (_ : τ ∈ U) (n : ℕ)
      (sections : U × Cover → (Fin (n + 1) → ℂ)), IsGraphCubeChart U n sections :=
  graphCubeChart_exists_aux τ

example (τ : PeriodBase) :
    ∃ (U : TopologicalSpace.Opens PeriodBase) (_ : τ ∈ U) (n : ℕ)
      (sections : U × Cover → (Fin (n + 1) → ℂ)), IsGraphCubeChart U n sections :=
  graphCubeChart_exists τ

private theorem graphPeriodShift_add (τ : PeriodBase) (l m : Λ) :
    graphPeriodShift τ (l + m) = graphPeriodShift τ l + graphPeriodShift τ m := by
  simp only [graphPeriodShift, map_add]

/-- The graph factor composes in the order of the successive lattice translations.
Source: `graphPolarizationFactor_gauge` and `b5_factor_cocycle`. -/
theorem graphPolarizationFactor_cocycle (τ : PeriodBase) (l m : Λ) (z : Cover) :
    graphPolarizationFactor τ (l + m) z =
      graphPolarizationFactor τ l (z + graphPeriodShift τ m) *
        graphPolarizationFactor τ m z := by
  let a := graphPolarizationFactor τ
  let g := graphPolarizationGauge τ
  let t := graphPeriodShift τ
  let b := b5_factor Λ (filtration τ) (graphPolarization_weightOne τ) Q
  let C := graphThetaCoordinates τ
  have hz : z + t (l + m) = (z + t m) + t l :=
    (congrArg (z + ·) (graphPeriodShift_add τ l m)).trans (by ac_rfl)
  have hb : b (l + m) (C z) = b l (C (z + t m)) * b m (C z) :=
    (b5_factor_cocycle Λ (filtration τ) (graphPolarization_weightOne τ) Q
      (graphPolarization_riemann τ) l m (C z)).trans
      (congrArg (fun w ↦ b l w * b m (C z)) (BoundaryPeriodPolarizationProofs.graphThetaCoordinates_add_shift τ m z).symm)
  apply mul_right_cancel₀ (Complex.exp_ne_zero _ : g z ≠ 0)
  change a (l + m) z * g z = (a l (z + t m) * a m z) * g z
  calc
    a (l + m) z * g z = g (z + t (l + m)) * b (l + m) (C z) :=
      graphPolarizationFactor_gauge τ (l + m) z
    _ = (g ((z + t m) + t l) * b l (C (z + t m))) * b m (C z) := by
      rw [hz, hb, mul_assoc]
    _ = (a l (z + t m) * g (z + t m)) * b m (C z) :=
      congrArg (· * b m (C z)) (graphPolarizationFactor_gauge τ l (z + t m)).symm
    _ = (a l (z + t m) * a m z) * g z := by
      exact (mul_assoc _ _ _).trans
        ((congrArg (a l (z + t m) * ·) (graphPolarizationFactor_gauge τ m z).symm).trans
          (mul_assoc _ _ _).symm)

/-- The orbit carrier projects to the fixed relative torus.
Source: `graphQuotientCoordinates_remainder_mem` and the defining lattice quotient. -/
def graphPolarizationProjection (n : ℕ) : GraphPolarizationPower n → TotalSpace :=
  Quot.lift (fun p : PeriodBase × Cover × ℂ ↦ graphTorusCover (p.1, p.2.1)) (by
    rintro ⟨τ, z, v⟩ _ ⟨l, rfl⟩
    change b2_fiberIncl latticeSystem filtration τ
      (QuotientAddGroup.mk ((filtration τ).mkQ (graphQuotientLift z))) =
      b2_fiberIncl latticeSystem filtration τ (QuotientAddGroup.mk
        ((filtration τ).mkQ (graphQuotientLift (z + graphPeriodShift τ l))))
    apply congrArg (b2_fiberIncl latticeSystem filtration τ)
    let q := QuotientAddGroup.mk' (b2_latticeMap Λ (filtration τ)).range
    let f : Cover →+ b2_torus Λ (filtration τ) :=
      q.comp ((filtration τ).mkQ.comp graphQuotientLift).toAddMonoidHom
    change f z = f (z + graphPeriodShift τ l)
    have hq : q (b2_latticeMap Λ (filtration τ) l) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨l, rfl⟩
    have hzero : f (graphPeriodShift τ l) = 0 :=
      (congrArg q (BoundaryPeriodPolarizationProofs.graphPeriodShift_mkQ τ l)).trans hq
    symm
    exact (map_add f z (graphPeriodShift τ l)).trans
      ((congrArg (f z + ·) hzero).trans (add_zero _)))

/-- The line quotient projection computes to the base graph point on a representative.
Source: `graphPolarizationProjection`. -/
theorem graphPolarizationProjection_mk (τ : PeriodBase) (z : Cover) (v : ℂ) :
    graphPolarizationProjection 1 (Quot.mk _ (τ, z, v)) = graphTorusCover (τ, z) := by
  unfold graphPolarizationProjection
  exact Eq.refl (graphTorusCover (τ, z))

/-- Choose local cubic coordinates at a period and retain the comparison with the marked scheme.
Source: `graphCubeChart_exists`. -/
@[no_expose] def graphCubeChart (τ : PeriodBase) :
    {c : Σ U : TopologicalSpace.Opens PeriodBase, Σ n : ℕ, U × Cover → (Fin (n + 1) → ℂ) //
      τ ∈ c.1 ∧ IsGraphCubeChart c.1 c.2.1 c.2.2} :=
  Classical.choice (by
    obtain ⟨U, hτ, n, sections, hsections⟩ := graphCubeChart_exists τ
    exact ⟨⟨⟨U, n, sections⟩, hτ, hsections⟩⟩)

example (τ : PeriodBase) : τ ∈ (graphCubeChart τ).val.1 := (graphCubeChart τ).property.1

/-- Evaluate the coordinates certified by a marked cubic chart.
Source: Nonvanishing in `IsGraphCubeChart`. -/
@[no_expose] def graphCubeChartPointOf {U : TopologicalSpace.Opens PeriodBase} {n : ℕ}
    {values : U × Cover → (Fin (n + 1) → ℂ)} (chart : IsGraphCubeChart U n values)
    (p : U × Cover) : Spec ↧ℂ ⟶ ProjectiveSpace (Fin (n + 1)) (Spec ↧ℂ) :=
  ComplexProjectiveSpace.vectorToProjectiveSpace (values p)
    (((chart.2.2 p.1).choose_spec.2.2 p.2).choose)

example (τ : PeriodBase) (p : (graphCubeChart τ).val.1 × Cover) :
    Spec ↧ℂ ⟶ ProjectiveSpace (Fin ((graphCubeChart τ).val.2.1 + 1)) (Spec ↧ℂ) :=
  graphCubeChartPointOf (graphCubeChart τ).property.2 p

/-- Evaluate a marked cubic chart using the projection-fibre homeomorphism.
Source: `fibrePoint_isHomeomorph` and the marked immersion in `IsGraphCubeChart`. -/
@[no_expose] def graphCubeChartMapOf {U : TopologicalSpace.Opens PeriodBase} {n : ℕ}
    {values : U × Cover → (Fin (n + 1) → ℂ)} (chart : IsGraphCubeChart U n values)
    (x : {x : TotalSpace // projection x ∈ U}) :
    Spec ↧ℂ ⟶ ProjectiveSpace (Fin (n + 1)) (Spec ↧ℂ) :=
  let υ : U := ⟨projection x.val, x.property⟩
  let e := IsHomeomorph.homeomorph (fibrePoint υ.val) (fibrePoint_isHomeomorph υ.val)
  (e.symm ⟨x.val, rfl⟩).left ≫ (chart.2.2 υ).choose

example (τ : PeriodBase) (x : {x : TotalSpace // projection x ∈ (graphCubeChart τ).val.1}) :
    Spec ↧ℂ ⟶ ProjectiveSpace (Fin ((graphCubeChart τ).val.2.1 + 1)) (Spec ↧ℂ) :=
  graphCubeChartMapOf (graphCubeChart τ).property.2 x

/-- The homogeneous point obtained by evaluating the chosen cubic sections on the cover.
Source: `graphCubeChart` and the nonvanishing clause of `IsGraphCubeChart`. -/
@[no_expose] def graphCubeChartPoint (τ : PeriodBase)
    (p : (graphCubeChart τ).val.1 × Cover) :
    Spec ↧ℂ ⟶ ProjectiveSpace (Fin ((graphCubeChart τ).val.2.1 + 1)) (Spec ↧ℂ) :=
  graphCubeChartPointOf (graphCubeChart τ).property.2 p

example (τ : PeriodBase) (p : (graphCubeChart τ).val.1 × Cover) :
    Spec ↧ℂ ⟶ ProjectiveSpace (Fin ((graphCubeChart τ).val.2.1 + 1)) (Spec ↧ℂ) :=
  graphCubeChartPoint τ p

/-- Evaluate the chart at a point of the torus using its retained marked fibre.
Source: `fibrePoint_isHomeomorph` and `graphCubeChart_exists`. -/
@[no_expose] def graphCubeChartMap (τ : PeriodBase)
    (x : {x : TotalSpace // projection x ∈ (graphCubeChart τ).val.1}) :
    Spec ↧ℂ ⟶ ProjectiveSpace (Fin ((graphCubeChart τ).val.2.1 + 1)) (Spec ↧ℂ) :=
  graphCubeChartMapOf (graphCubeChart τ).property.2 x

example (τ : PeriodBase) (p : (graphCubeChart τ).val.1 × Cover) :
    graphCubeChartMap τ ⟨graphTorusCover (p.1.val, p.2), p.1.property⟩ =
      graphCubeChartPoint τ p := by
  let c := graphCubeChart τ
  let υ := p.1.val
  let e := IsHomeomorph.homeomorph (fibrePoint υ) (fibrePoint_isHomeomorph υ)
  have he : e.symm ⟨graphTorusCover (υ, p.2), rfl⟩ =
      theta υ (QuotientAddGroup.mk ((filtration υ).mkQ (graphQuotientLift p.2))) := by
    apply e.symm_apply_eq.mpr
    apply Subtype.ext
    change _ = b2_fiberIncl latticeSystem filtration υ
      ((theta υ).symm (theta υ (QuotientAddGroup.mk ((filtration υ).mkQ (graphQuotientLift p.2)))))
    exact (congrArg (b2_fiberIncl latticeSystem filtration υ)
      ((theta υ).symm_apply_apply (QuotientAddGroup.mk
        ((filtration υ).mkQ (graphQuotientLift p.2))))).symm
  unfold graphCubeChartMap graphCubeChartPoint graphCubeChartMapOf graphCubeChartPointOf
  change (e.symm ⟨graphTorusCover (υ, p.2), rfl⟩).left ≫ (c.property.2.2.2 p.1).choose = _
  exact (congrArg (fun x ↦ x.left ≫ (c.property.2.2.2 p.1).choose) he).trans
    ((c.property.2.2.2 p.1).choose_spec.2.2 p.2).choose_spec

end HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
