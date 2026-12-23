module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentSupportDefs

/-! # The marked origin point and the composed matrix coordinates

The marked origin factors through its connected component, and the representer comparison
composes with the polarized graph to give natural matrix coordinates.

Source: G34 v1.5 §2.1, subsec:moduli l.149-150 (checked against source): the moduli component
through the marked base point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSupport

open HodgeLean.Papers G34PaperHmwc G34PaperModuli
open HodgeLean.Foundations.Library.Families.WeilModuli

local notation "CSpec" => Spec (CommRingCat.of ℂ)

set_option maxHeartbeats 400000 in
/-- The marked origin factors through its open connected component.
Source: G34 v1.5, §2.1 (checked against source), and Mathlib `IsOpenImmersion.lift`. -/
theorem exists_markedOrigin_point {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) :
    let origin : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let x₀ : K.K :=
      (weilClassifyingMap K.ptK D.obj D.thetaType D.w origin).left (IsLocalRing.closedPoint ℂ)
    let x : (K.paper D).left := ⟨x₀, mem_connectedComponent⟩
    let U := paperModuliOpens K.ptK D.obj D.thetaType D.w
    ∃ pt : ComplexPoint (K.paper D), pt.left (IsLocalRing.closedPoint ℂ) = x ∧
      pt.left ≫ U.ι = (weilClassifyingMap K.ptK D.obj D.thetaType D.w origin).left := by
  intro origin x₀ x U
  let p := weilClassifyingMap K.ptK D.obj D.thetaType D.w origin
  have hrange : Set.range p.left.base ⊆ Set.range U.ι.base := by
    rintro _ ⟨y, rfl⟩
    change ↥CSpec at y
    rw [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
    exact ⟨x, rfl⟩
  let q := IsOpenImmersion.lift U.ι p.left hrange
  have hq : q ≫ U.ι = p.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Over.homMk q ?_, ?_, hq⟩
  · change q ≫ U.ι ≫ K.πK = 𝟙 _
    rw [← Category.assoc, hq]
    exact p.w
  · apply Subtype.ext
    exact congrArg (fun f : CSpec ⟶ K.K ↦ f (IsLocalRing.closedPoint ℂ)) hq

set_option maxHeartbeats 400000 in
/-- Compose the representer comparison with the polarized graph on the same Weil-pair classes.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
Cor. 2.2.4.10–12; composition of the two comparisons. -/
theorem naturalMatrixCoordinates_of_weilPairComparisons
    {a b : ℤ} {sig N n : ℕ} {δ : Fin (2 * sig) → ℕ} [∀ i, NeZero (δ i)]
    {Y : Scheme.{0}} {f : Y ⟶ CSpec}
    {ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      WeilPair (QuadraticAlgebra ℤ a b) star sig (2 * sig) (N + 1) n
        (PolarisedAbelianScheme.ThetaTypeLocally δ) S → SchemeHomOver s f}
    {u : WeilPair (QuadraticAlgebra ℤ a b) star sig (2 * sig) (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) ℂ}
    {U : Y.Opens} {pt : CSpec ⟶ U.toScheme}
    (h₁ : PointedWeilPairComparison ptK u U pt) (h₂ : PolarizedGraphCoordinates a b u) :
    NaturalMatrixCoordinates (U.ι ≫ f) pt sig := by
  obtain ⟨γ, _, hγ⟩ := h₁
  obtain ⟨η, hη⟩ := h₂
  refine ⟨fun V _ _ _ _ _ ↦ (γ V).symm.trans (η V), ?_⟩
  intro V W _ _ _ _ _ _ _ _ _ _ φ p
  obtain ⟨v, hv⟩ := Quot.exists_rep ((γ V).symm p)
  have hp : γ V v.isoClass = p := (congrArg (γ V) hv).trans ((γ V).apply_symm_apply p)
  obtain ⟨w, hpb, hw⟩ := hγ V W φ v
  change η W ((γ W).symm (p.map φ)) = (η V ((γ V).symm p)).map φ
  rw [← hp, ← hw, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hη V W φ v w hpb

#print axioms exists_markedOrigin_point
#print axioms naturalMatrixCoordinates_of_weilPairComparisons

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSupport
