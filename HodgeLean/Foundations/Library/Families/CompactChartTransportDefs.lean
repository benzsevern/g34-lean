module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedDefs

@[expose] public section

/-! Integral H₁ transport between the actual fibres of a compact product chart. -/

noncomputable section
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families

/-- A compact product chart on the restriction of a single projection.
Source: Hatcher, Algebraic Topology, §4.2, fibre bundle local trivializations. -/
structure CompactFamilyChart {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    (π : X → B) (U : Set B) (F : Type) [TopologicalSpace F] [CompactSpace F] where
  trivialization : {x : X // π x ∈ U} ≃ₜ U × F
  overBase : ∀ x, (trivialization x).1.val = π x.val

/-- Restrict the specified chart to the actual fibre over `b`.
Source: Hatcher, Algebraic Topology, §4.2, local trivializations over the base. -/
def CompactFamilyChart.fibreCoordinate {B X F : Type}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace F] [CompactSpace F]
    {π : X → B} {U : Set B} (chart : CompactFamilyChart π U F) (b : U) :
    {x : X // π x = b.val} ≃ₜ F where
  toFun x := (chart.trivialization ⟨x.val, x.property.symm ▸ b.property⟩).2
  invFun y := ⟨(chart.trivialization.symm (b, y)).val, by
    have h := chart.overBase (chart.trivialization.symm (b, y))
    rw [chart.trivialization.apply_symm_apply] at h
    exact h.symm⟩
  left_inv x := by
    let z : {x : X // π x ∈ U} := ⟨x.val, x.property.symm ▸ b.property⟩
    have h : (chart.trivialization z).1 = b :=
      Subtype.ext ((chart.overBase z).trans x.property)
    change Subtype.mk (chart.trivialization.symm (b, (chart.trivialization z).2)).val _ = x
    apply Subtype.ext
    simp only [← h, Prod.mk.eta, chart.trivialization.symm_apply_apply, z]
  right_inv y := by
    change (chart.trivialization (chart.trivialization.symm (b, y))).2 = y
    rw [chart.trivialization.apply_symm_apply]
  continuous_toFun := continuous_snd.comp
    (chart.trivialization.continuous.comp (continuous_subtype_val.subtype_mk _))
  continuous_invFun :=
    ((continuous_subtype_val.comp chart.trivialization.symm.continuous).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _

/-- Transport in a chart uses the singular H₁ map of the actual fibre homeomorphism.
Source: `b6m_H1Equiv`; Hatcher, Algebraic Topology, §2.1, functoriality. -/
def CompactFamilyChart.geometricH1Transport {B X F : Type}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace F] [CompactSpace F]
    {π : X → B} {U : Set B} (chart : CompactFamilyChart π U F) (b c : U) :
    b6m_H1 {x : X // π x = b.val} ≃ₗ[ℤ] b6m_H1 {x : X // π x = c.val} :=
  (b6m_H1Equiv (chart.fibreCoordinate b)).trans
    (b6m_H1Equiv (chart.fibreCoordinate c)).symm

/-- Finite path segments in specified charts of the same projection, with shared actual
endpoints. Different charts may use different compact models.
Source: Hatcher, Algebraic Topology, §1.2, subdivision of paths, and §4.2, local trivializations. -/
inductive CompactChartWalk {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    (π : X → B) : B → B → Type 1 where
  | nil (b : B) : CompactChartWalk π b b
  | step {U : Set B} {F : Type} [TopologicalSpace F] [CompactSpace F]
      (chart : CompactFamilyChart π U F) {b c : U} {d : B}
      (segment : Path b c) (tail : CompactChartWalk π c.val d) : CompactChartWalk π b.val d

/-- Compose the integral H₁ maps of a specified sequence of compact chart segments.
Source: Hatcher, Algebraic Topology, §2.1, functoriality of singular homology. -/
def CompactChartWalk.chartWalkH1Transport {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    {π : X → B} {b c : B} (walk : CompactChartWalk π b c) :
    b6m_H1 {x : X // π x = b} ≃ₗ[ℤ] b6m_H1 {x : X // π x = c} := by
  induction walk with
  | nil b => exact LinearEquiv.refl ℤ _
  | @step U F instF hF chart src dst d segment tail ih =>
      exact (chart.geometricH1Transport src dst).trans ih

example {B X F : Type}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace F] [CompactSpace F]
    {π : X → B} {U : Set B} (e : {x : X // π x ∈ U} ≃ₜ U × F)
    (overBase : ∀ x, (e x).1.val = π x.val) : CompactFamilyChart π U F :=
  ⟨e, overBase⟩

example {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    (π : X → B) (b : B) : CompactChartWalk π b b :=
  .nil b

end HodgeLean.Foundations.Library.Families
