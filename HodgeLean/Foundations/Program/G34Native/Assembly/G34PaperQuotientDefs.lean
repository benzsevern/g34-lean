module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Library.Analytic.Analytification
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Covering.Quotient

/-! # Level and polarization-line subgroups of the retained G34 lattice -/

@[expose] public noncomputable section

open AlgebraicGeometry HodgeLean.Papers HodgeLean.Foundations.Program
open HodgeLean.Foundations.Analytic
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperQuotient

local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "E" => weil_period_E (weil_period_diag 3 1)
local notation "ω₀" => (weil_period_omega (ι := Fin 4 ⊕ Fin 4))
local notation "B" => wtr_Domain 4
local notation "V" => (Fin (4 ^ 2) → ℂ)

/-- Principal full level on the retained lattice: preserve the Riemann form, commute with the
square-root generator of the order and act trivially modulo `n`.
Source: G34 v1.5, §2.1 (checked against source), with the retained lattice of
`G34PaperModuli.g34HModFamilyFibreIso_paperModuli`. -/
def levelGroup (n : ℕ) : Subgroup (Λ ≃ₗ[ℤ] Λ) where
  carrier := {g | (∀ x y, E (g x) (g y) = E x y) ∧ (∀ x, g (ω₀ x) = ω₀ (g x)) ∧
    ∀ x, ∃ l : Λ, g x = x + (n : ℤ) • l}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun x ↦ ⟨0, by rw [smul_zero, add_zero]; rfl⟩⟩
  mul_mem' := by
    rintro g h ⟨hgE, hgω, hgn⟩ ⟨hhE, hhω, hhn⟩
    refine ⟨fun x y ↦ (hgE (h x) (h y)).trans (hhE x y), ?_, ?_⟩
    · intro x
      change g (h (ω₀ x)) = ω₀ (g (h x))
      rw [hhω, hgω]
    · intro x
      obtain ⟨a, ha⟩ := hgn (h x)
      obtain ⟨b, hb⟩ := hhn x
      refine ⟨b + a, ?_⟩
      change g (h x) = x + (n : ℤ) • (b + a)
      rw [ha, hb, smul_add, add_assoc]
  inv_mem' := by
    rintro g ⟨hE, hω, hn⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      change E (g.symm x) (g.symm y) = E x y
      simpa only [LinearEquiv.apply_symm_apply] using (hE (g.symm x) (g.symm y)).symm
    · intro x
      change g.symm (ω₀ x) = ω₀ (g.symm x)
      apply g.injective
      rw [g.apply_symm_apply, hω, g.apply_symm_apply]
    · intro x
      obtain ⟨a, ha⟩ := hn (g.symm x)
      rw [g.apply_symm_apply] at ha
      refine ⟨-a, ?_⟩
      change g.symm x = x + (n : ℤ) • (-a)
      rw [smul_neg, ← sub_eq_add_neg]
      exact eq_sub_of_add_eq ha.symm

/-- The refinement of the retained cubic line. The third power leaves the sign of the graph
semicharacter unchanged.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.2, Theorem 2.2.3
(checked against source); `BoundaryPeriodTorus.graphPolarizationFactor`. -/
def lineRefinement (x : Λ) : ZMod 2 := b5_refinement Λ E x

/-- The subgroup preserving the symmetric line in the marked period family.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.2, Theorem 2.2.3
(checked against source). -/
def lineStabilizer (n : ℕ) : Subgroup (levelGroup n) where
  carrier := {g | ∀ x, lineRefinement (g.val x) = lineRefinement x}
  one_mem' := fun _ ↦ rfl
  mul_mem' := by
    intro g h hg hh x
    exact (hg (h.val x)).trans (hh x)
  inv_mem' := by
    intro g hg x
    change lineRefinement (g.val.symm x) = lineRefinement x
    simpa only [LinearEquiv.apply_symm_apply] using (hg (g.val.symm x)).symm

private theorem lineRefinement_add_twice (x y : Λ) :
    lineRefinement (x + (2 : ℤ) • y) = lineRefinement x := by
  have htwo : ((2 : ℤ) : ZMod 2) = 0 := by decide
  unfold lineRefinement b5_refinement
  simp only [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, htwo, zero_mul, add_zero]
  · rfl

/-- The retained principal group at level six lies inside the stabilizer at level three.
Source: G34 v1.5, §2.1 (checked against source); Birkenhake–Lange, *Complex Abelian Varieties*,
2nd ed. (2004), §2.2, Theorem 2.2.3 (checked against source). -/
theorem level_six_in_lineStabilizer (g : levelGroup 6) : ∃ h : lineStabilizer 3, h.val.val = g.val := by
  obtain ⟨hE, hω, h6⟩ := g.property
  have h3 (x : Λ) : ∃ l : Λ, g.val x = x + (3 : ℤ) • l := by
    obtain ⟨l, hl⟩ := h6 x
    refine ⟨(2 : ℤ) • l, ?_⟩
    rw [← mul_smul, show (3 : ℤ) * 2 = (↑(6 : ℕ) : ℤ) by decide]
    exact hl
  refine ⟨⟨⟨g.val, hE, hω, h3⟩, ?_⟩, rfl⟩
  intro x
  obtain ⟨l, hl⟩ := h6 x
  change lineRefinement (g.val x) = lineRefinement x
  rw [hl, show (↑(6 : ℕ) : ℤ) = 2 * 3 by decide, mul_smul, lineRefinement_add_twice]

local notation "I" => ((Fin 4 ⊕ Fin 4) × Fin 2)

private def refinementCode {n : ℕ} (g : levelGroup n) (r : I → ZMod 2) : ZMod 2 :=
  lineRefinement (g.val.symm (fun i ↦ ((r i).val : ℤ)))

private theorem refinementCode_at {n : ℕ} (g : levelGroup n) (x : Λ) :
    refinementCode g (fun i ↦ (x i : ZMod 2)) = lineRefinement (g.val.symm x) := by
  let r : Λ := fun i ↦ ((x i : ZMod 2).val : ℤ)
  have hex (i : I) : ∃ l : ℤ, x i = r i + 2 * l := by
    have hc : (r i : ZMod 2) = (x i : ZMod 2) := by
      change (((x i : ZMod 2).val : ℤ) : ZMod 2) = (x i : ZMod 2)
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (r i) (x i) 2).mp hc
    exact ⟨l, by omega⟩
  choose l hl using hex
  have hx : x = r + (2 : ℤ) • l := funext hl
  change lineRefinement (g.val.symm r) = lineRefinement (g.val.symm x)
  conv_rhs => rw [hx, map_add, map_smul, lineRefinement_add_twice]

/-- The line stabilizer has finite index, because the orbit of the refinement factors
through the functions on the lattice modulo two.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.2, Theorem 2.2.3
(checked against source); Mathlib `Subgroup.finiteIndex_of_finite_quotient`. -/
theorem lineStabilizer_finiteIndex (n : ℕ) : (lineStabilizer n).FiniteIndex := by
  classical
  let H := lineStabilizer n
  let encode (c : levelGroup n ⧸ H) : (I → ZMod 2) → ZMod 2 := refinementCode c.out
  have hencode : Function.Injective encode := by
    intro c d h
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' d]
    apply QuotientGroup.eq.mpr
    intro x
    change lineRefinement (c.out.val.symm (d.out.val x)) = lineRefinement x
    have h' := congrFun h (fun i ↦ (d.out.val x i : ZMod 2))
    change refinementCode c.out _ = refinementCode d.out _ at h'
    rw [refinementCode_at, refinementCode_at, LinearEquiv.symm_apply_apply] at h'
    exact h'
  letI := Finite.of_injective encode hencode
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Analytic charts in which a map is locally a biholomorphism.
Source: G34 v1.5, §6, proof of `thm:transfer` (checked against source), the local
chart property of the quotient projection used there. -/
def HasLocalBiholomorphicCharts {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V X] [ChartedSpace V Y] (p : X → Y) : Prop :=
  ∀ x, ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ Set.EqOn p e e.source ∧
    ContMDiffOn 𝓘(ℂ, V) 𝓘(ℂ, V) ω e e.source ∧
    ContMDiffOn 𝓘(ℂ, V) 𝓘(ℂ, V) ω e.symm e.target

/-- Complex manifold charts on an orbit quotient of the retained period domain. The topology
is the quotient topology, and each quotient projection has analytic local inverses.
Source: G34 v1.5, §2.1 and §6, proof of `thm:transfer` (checked against source). -/
structure PeriodQuotientCharts (G : Type) [Group G] [MulAction G B] where
  charted : ChartedSpace V (MulAction.orbitRel.Quotient G B)
  manifold : letI := charted
    IsManifold 𝓘(ℂ, V) ω (MulAction.orbitRel.Quotient G B)
  hausdorff : T2Space (MulAction.orbitRel.Quotient G B)
  secondCountable : SecondCountableTopology (MulAction.orbitRel.Quotient G B)
  localCharts : letI := charted
    HasLocalBiholomorphicCharts (Quotient.mk (MulAction.orbitRel G B))

/-- The complex space of the quotient charts.
Source: G34 v1.5, §2.1 (checked against source); `an_manifoldSpace`. -/
def PeriodQuotientCharts.analyticSpace {G : Type} [Group G] [MulAction G B]
    (S : PeriodQuotientCharts G) : an_ReducedSpace (MulAction.orbitRel.Quotient G B) := by
  letI := S.charted
  letI := S.manifold
  letI := S.hausdorff
  letI := S.secondCountable
  exact an_manifoldSpace V _

open G34PaperHmwc G34PaperModuli in
/-- The origin comparison on the exact retained data. `markedAction` fixes the action on
periods by transport of the graph filtration on the complexified integral lattice. The
comparison and its inverse are holomorphic for the scheme's analytification.
Source: G34 v1.5, §2.1 and §6, proof of `thm:transfer` (checked against source), with the
symmetric-line group from the Appell–Humbert description, Birkenhake–Lange (2004), §2.2. -/
structure OriginComparison {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] where
  action : MulAction (levelGroup n) B
  markedAction : letI := action
    ∀ (g : levelGroup n) (m : B), BoundaryPeriodTorus.filtration (g • m) =
      (BoundaryPeriodTorus.filtration m).map (g.val.toLinearMap.baseChange ℂ)
  continuousAction : letI := action
    ContinuousConstSMul (levelGroup n) B
  full : letI := action
    PeriodQuotientCharts (levelGroup n)
  retained : letI := action
    PeriodQuotientCharts (lineStabilizer n)
  compare : letI := action
    MulAction.orbitRel.Quotient (lineStabilizer n) B ≃ₜ ComplexPoint (K.paper D)
  forward_holomorphic : letI := action
    an_IsHom retained.analyticSpace (f4_analytification (K.paper D)) compare
  inverse_holomorphic : letI := action
    an_IsHom (f4_analytification (K.paper D)) retained.analyticSpace compare.symm
  classifying : letI := action
    ∀ m : B, compare (Quotient.mk (MulAction.orbitRel (lineStabilizer n) B) m) = K.paperPoint D hc m

end HodgeLean.Foundations.Program.G34Native.G34PaperQuotient

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperQuotient.level_six_in_lineStabilizer
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperQuotient.lineStabilizer_finiteIndex
