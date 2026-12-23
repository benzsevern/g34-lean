module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PDBridgeDefs
public import HodgeLean.Foundations.Library.Hilbert.RelativeCycleIncidence
public import HodgeLean.Foundations.Program.WeilSpreadingFrame
public import HodgeLean.Adapters.NormalConeB4aClassExistsPure

/-! # P-d bridge: row 47 (`hCycleLocallyConstant`) from the P-d units

`G34PDBridge.g34_pd7_of_units` derives PD7 (`G34PD7CycleClassLocallyConstant`: row 47,
`∀ i, IsLocallyConstant (cycleClass i)`, from row 48 and the H-hilb/H-mod values) from the P-d
units stated as named propositions:
- library units PD2, PD3 (naturality half), PD5 (`FlatFamilyFibreClassProps`), and the library
  unit `ComplexPointsPullbackHomeomorph`;
- G34 units (`Assembly/G34PDBridgeDefs.lean`) PD4 (`G34PD4LatticeCylinderMark`; its first statement `G34PD4LatticeHomeomorph` is
  stated but implied by the H-mod family comparison) and PD6 (`G34PD6FrameCoherent`);
- H-mod's continuous family form of `fibreIso`;
- the one added hypothesis `G34PDSlotRealization` (H-hilb / P-b: the slot ideals are fibre ideals of a flat family over
  a resolution). `g34_hCycleLocallyConstant_of_pd` is the consumer form: the binder `hCycleLocallyConstant` of
  `G34TopOfOpen.g34_actual_theoremA_of_open'` (row 47, `Assembly/TopOfOpen.lean:319`), which
  `g34_actual_theoremA_of_open''` copies verbatim, with PD5 discharged by `pd5_of_steps`.

Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters HodgeLean.Foundations.Singular
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Program
open scoped Manifold ContDiff
open HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps
  (pts homeoHom slotClass comparisonSing pointMap pullbackFst_over)

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "E" => (Fin (4 ^ 2) → ℂ)
local notation "FixedPeriods" =>
  b2_constLocalSystem B (weil_period_Lattice (Fin 4 ⊕ Fin 4))
local notation "FixedDual" => b2b_dualLocalSystem FixedPeriods

namespace G34PDBridge
set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Slot transport.** For one slot family realized by a slot ambient, the marked slot classes transport along every
path of the parameter space: PD2 gives the fibre comparison, the complex points of `Z = A ×_M S` and H-mod's family
comparison give the path cylinders, PD3 (naturality) and PD4 give their marking compatibility, and PD5 assembles them.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §6, proof of Lemma 6.1 (lem:locus), second paragraph (TeX l.359; checked
against source). -/
theorem slot_transport
    (hPD2 : FlatFamilyFibreClassProps.PD2FlatFamilySupportedFibreClass)
    (hPD3 : FlatFamilyFibreClassProps.PD3ComparisonNatural)
    (hPD4 : G34PD4LatticeCylinderMark)
    (hPD5 : FlatFamilyFibreClassProps.PD5RelativeHilbertClassTransport)
    (hPullback : FlatFamilyFibreClassProps.ComplexPointsPullbackHomeomorph)
    (M : Over (Spec (CommRingCat.of ℂ))) (relativeA : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (hHMod : G34HModFamilyFibreIso M relativeA q fibreIso)
    {P : Type} [TopologicalSpace P] (π : P → B) (hπ : Continuous π)
    (J : ∀ p, ((F).univ (π p)).X.left.IdealSheafData)
    (A : G34PDSlotAmbient M relativeA q fibreIso π J) :
    ∀ {p p' : P} (γ : Path p p'),
      topBettiL.transport (Path.Homotopic.Quotient.mk (γ.map hπ))
          (mark8 (π p) (slotClass ((F).univ (π p)).X 4 (J p))) =
        mark8 (π p') (slotClass ((F).univ (π p')).X 4 (J p')) := by
  obtain ⟨θ, Ψ, hΨ, hlat⟩ := hHMod
  haveI := A.smoothBase
  haveI := A.noetherianTotal
  haveI := A.smoothSnd
  haveI := A.smoothTotal
  haveI := A.quasiCompactTotal
  haveI := A.separatedTotal
  obtain ⟨ΨZ, hΨZ⟩ := hPullback relativeA.total.hom A.g M.hom
  obtain ⟨β, hβ⟩ := a3b4a_cycleClass_exists_of_codimension
    (pullback.snd relativeA.total.hom A.g ≫ A.g ≫ M.hom)
    (a3b3_imageCycle A.K.subschemeι inferInstance) 4 A.codim
  -- the fibre maps into the ambient
  let j : ∀ p, pts ((F).univ (π p)).X ⟶
      a3b4_an (pullback.snd relativeA.total.hom A.g ≫ A.g ≫ M.hom) := fun p ↦
    pointMap ((F).univ (π p)).X _ ((A.φ p).hom ≫ pullback.fst _ (A.σ p).left) (A.φ_over p)
  have hj : ∀ (p₁ p₂ : P) (_ : p₁ = p₂) (y : G34Torus),
      j p₁ (θ (π p₁) y) = j p₂ (θ (π p₂) y) := by
    intro p₁ p₂ h y
    subst h
    rfl
  -- the ambient point over `(σ p, Ψ (π p, y))`
  have hmem : ∀ (p : P) (y : G34Torus),
      Point.map (Over.homMk relativeA.total.hom rfl :
          Over.mk (relativeA.total.hom ≫ M.hom) ⟶ Over.mk M.hom) (Ψ (π p, y)).1.2 =
        Point.map (Over.homMk A.g rfl : Over.mk (A.g ≫ M.hom) ⟶ Over.mk M.hom) (A.σ p) :=
    fun p y ↦ (Ψ (π p, y)).2.trans
      ((congrArg q (congrArg Prod.fst (hΨ (π p) y))).trans (A.σ_over p).symm)
  let point : P → G34Torus → a3b4_an (pullback.snd relativeA.total.hom A.g ≫ A.g ≫ M.hom) :=
    fun p y ↦ ΨZ.symm ⟨((Ψ (π p, y)).1.2, A.σ p), hmem p y⟩
  have hpoint_cont : Continuous (fun z : P × G34Torus ↦ point z.1 z.2) := by
    refine ΨZ.symm.continuous.comp (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
    · exact continuous_snd.comp (continuous_subtype_val.comp
        (Ψ.continuous.comp ((hπ.comp continuous_fst).prodMk continuous_snd)))
    · exact A.continuous_σ.comp continuous_fst
  have hpoint : ∀ (p : P) (y : G34Torus), point p y = j p (θ (π p) y) := by
    intro p y
    apply ΨZ.injective
    show ΨZ (ΨZ.symm ⟨((Ψ (π p, y)).1.2, A.σ p), hmem p y⟩) = ΨZ (j p (θ (π p) y))
    rw [Homeomorph.apply_symm_apply]
    obtain ⟨h1, h2⟩ := slot_point_eq M relativeA q fibreIso π J A p (θ (π p) y)
    apply Subtype.ext
    rw [hΨZ]
    exact Prod.ext ((congrArg Prod.snd (hΨ (π p) y)).trans h1.symm) h2.symm
  -- PD5 at the slot ambient
  intro p₀ p₁ γ₀
  refine hPD5 topBettiL π hπ (fun m ↦ ((F).univ m).X) 4 mark8 J
    (a3b4_an (pullback.snd relativeA.total.hom A.g ≫ A.g ≫ M.hom))
    (a3b4_cycleSupport (pullback.snd relativeA.total.hom A.g ≫ A.g ≫ M.hom)
      (a3b3_imageCycle A.K.subschemeι inferInstance)) β j ?_
    (fun {p p'} _ ↦ homeoHom ((θ (π p')).symm.trans (θ (π p))))
    (fun {p p'} γ ↦ ⟨fun tx ↦ point (γ tx.1) ((θ (π p)).symm tx.2),
      hpoint_cont.comp ((γ.continuous.comp continuous_fst).prodMk
        ((θ (π p)).symm.continuous.comp continuous_snd))⟩) ?_ ?_ ?_ γ₀
  · -- `hfibre`: PD2 at the fibre over `σ p`
    intro p
    beta_reduce
    rw [A.ideal p]
    exact hPD2 (pullback.snd relativeA.total.hom A.g ≫ A.g ≫ M.hom)
      (pullback.snd relativeA.total.hom A.g) (A.g ≫ M.hom) rfl A.K A.flat 4 A.codim β hβ
      ((F).univ (π p)).X (A.σ p).left (by simpa using Over.w (A.σ p)) (A.φ p) (A.φ_over p)
  · -- `hzero`
    intro p p' γ x
    change point (γ 0) ((θ (π p)).symm x) = j p x
    rw [hpoint, hj (γ 0) p γ.source, Homeomorph.apply_symm_apply]
  · -- `hone`
    intro p p' γ x
    change point (γ 1) ((θ (π p)).symm ((θ (π p)) ((θ (π p')).symm x))) = j p' x
    rw [Homeomorph.symm_apply_apply, hpoint, hj (γ 1) p' γ.target, Homeomorph.apply_symm_apply]
  · -- `hmark`: PD3 (naturality), then PD4 with H-mod's degree-one compatibility
    intro p p' γ v
    have h3 : comparisonSing ((F).univ (π p')).X (2 * 4)
          (cohomologyMap ℚ (2 * 4) (homeoHom ((θ (π p')).symm.trans (θ (π p)))) v) =
        HodgeLean.Topology.RationalSheafComparison.sheafPullback
          (homeoHom ((θ (π p')).symm.trans (θ (π p)))) (2 * 4)
          (comparisonSing ((F).univ (π p)).X (2 * 4) v) :=
      hPD3 ((F).univ (π p')).X ((F).univ (π p)).X ((θ (π p')).symm.trans (θ (π p))) (2 * 4) v
    have h4 : topBettiL.transport (Path.Homotopic.Quotient.mk (γ.map hπ))
          (mark8 (π p) (comparisonSing ((F).univ (π p)).X (2 * 4) v)) =
        mark8 (π p') (HodgeLean.Topology.RationalSheafComparison.sheafPullback
          (homeoHom ((θ (π p')).symm.trans (θ (π p)))) (2 * 4)
          (comparisonSing ((F).univ (π p)).X (2 * 4) v)) :=
      hPD4 (Path.Homotopic.Quotient.mk (γ.map hπ))
        (homeoHom ((θ (π p')).symm.trans (θ (π p))))
        (hlat (Path.Homotopic.Quotient.mk (γ.map hπ)))
        (comparisonSing ((F).univ (π p)).X (2 * 4) v)
    exact h4.trans (congrArg (mark8 (π p')) h3.symm)

set_option maxHeartbeats 400000 in
/-- **PD7 from the units.** PD2, PD3 (naturality), PD4 (marking), PD5, PD6 and the complex points of fibre products give
PD7: per slot `slot_transport`, then linearity over the word, then `relativeCycleClass_locallyConstant_of_transport`
(step a) at the transport frame, whose coherence is PD6. Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §6, proof of Lemma 6.1
(lem:locus), second paragraph (TeX l.359; checked against source). -/
theorem g34_pd7_of_units
    (hPD2 : FlatFamilyFibreClassProps.PD2FlatFamilySupportedFibreClass)
    (hPD3 : FlatFamilyFibreClassProps.PD3ComparisonNatural)
    (hPD4 : G34PD4LatticeCylinderMark)
    (hPD5 : FlatFamilyFibreClassProps.PD5RelativeHilbertClassTransport)
    (hPD6 : G34PD6FrameCoherent)
    (hPullback : FlatFamilyFibreClassProps.ComplexPointsPullbackHomeomorph) :
    G34PD7CycleClassLocallyConstant := by
  intro M relativeA q fibreIso cycleIndex cycleDim cycleSpace _ _ cycleProjection cycleClass
    wordLength cycleIdeal hCycleHolomorphic hHMod hSlot hCycleClass i
  haveI : LocallyPathConnectedSpace (cycleSpace i) :=
    ChartedSpace.locallyPathConnectedSpace (H := Fin (cycleDim i) → ℂ) (M := cycleSpace i)
  haveI := wtr_domain_simplyConnectedSpace 4
  have hπ : Continuous (cycleProjection i) := (hCycleHolomorphic i).continuous
  -- the transport frame
  let path0 : ∀ m : B, Path.Homotopic.Quotient m origin :=
    fun m ↦ Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath m origin)
  let frame : ∀ m : B, topBettiL.fiber m ≃ₗ[ℚ] topBettiL.fiber origin :=
    fun m ↦ topBettiL.transport (path0 m)
  have hframe : ∀ m (path : Path.Homotopic.Quotient m origin),
      frame m = topBettiL.transport path := fun m path ↦ by
    rw [Subsingleton.elim path (path0 m)]
  have hcls : ∀ p, cycleClass i p = (topBettiMark (cycleProjection i p)).trans
      (frame (cycleProjection i p))
      (∑ j : Fin (wordLength i), Top.restrictedHilbertClass ((F).univ (cycleProjection i p)).X
        (f1_weilDegree ((F).univ (cycleProjection i p))) (cycleIdeal i p j)) :=
    hCycleClass (fun m ↦ (topBettiMark m).trans (frame m))
      (fun m path ↦ by beta_reduce; rw [hframe m path]) i
  -- the marked word classes and their transport
  let cls : ∀ p, topBettiL.fiber (cycleProjection i p) := fun p ↦
    topBettiMark (cycleProjection i p)
      (∑ j : Fin (wordLength i), Top.restrictedHilbertClass ((F).univ (cycleProjection i p)).X
        (f1_weilDegree ((F).univ (cycleProjection i p))) (cycleIdeal i p j))
  have htransport : ∀ {p p' : cycleSpace i} (γ : Path p p'),
      topBettiL.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (cls p) = cls p' := by
    intro p p' γ
    simp only [cls, map_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    obtain ⟨A⟩ := hSlot i j
    rw [← mark8_slotClass, ← mark8_slotClass]
    exact slot_transport hPD2 hPD3 hPD4 hPD5 hPullback M relativeA q fibreIso hHMod
      (cycleProjection i) hπ (fun p ↦ cycleIdeal i p j) A γ
  have hlc := relativeCycleClass_locallyConstant_of_transport topBettiL (cycleProjection i) hπ
    frame (fun γ ↦ hPD6 frame hframe γ) cls htransport
  have heq : cycleClass i = fun p ↦ frame (cycleProjection i p) (cls p) := by
    funext p
    rw [hcls p, LinearEquiv.trans_apply]
  rw [heq]
  exact hlc

set_option maxHeartbeats 400000 in
/-- **Row 47 from the P-d units (consumer form).** The binder
`hCycleLocallyConstant : ∀ i, IsLocallyConstant (cycleClass i)` of `G34TopOfOpen.g34_actual_theoremA_of_open'` (row 47,
`Assembly/TopOfOpen.lean:319`; copied verbatim by `g34_actual_theoremA_of_open''`), from the consumer's own binders
`hCycleHolomorphic` and `hCycleClass`, H-mod's family comparison, the slot realization, and the units PD2, PD3
(naturality), PD4 (marking), PD6 and the complex points of fibre products. PD5 is `pd5_of_steps`. Source: G34 v1.5
(weil-qsqrt3-v1.5.tex), §6, proof of Lemma 6.1 (lem:locus), second paragraph (TeX l.359; checked against source);
`g34_pd7_of_units`. -/
theorem g34_hCycleLocallyConstant_of_pd
    (hPD2 : FlatFamilyFibreClassProps.PD2FlatFamilySupportedFibreClass)
    (hPD3 : FlatFamilyFibreClassProps.PD3ComparisonNatural)
    (hPD4 : G34PD4LatticeCylinderMark)
    (hPD6 : G34PD6FrameCoherent)
    (hPullback : FlatFamilyFibreClassProps.ComplexPointsPullbackHomeomorph)
    (M : Over (Spec (CommRingCat.of ℂ))) (relativeA : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (cycleIndex : Type) (cycleDim : cycleIndex → ℕ) (cycleSpace : cycleIndex → Type)
    [cycleTopology : ∀ i, TopologicalSpace (cycleSpace i)]
    [cycleCharts : ∀ i, ChartedSpace (Fin (cycleDim i) → ℂ) (cycleSpace i)]
    (cycleProjection : ∀ i, cycleSpace i → B)
    (cycleClass : ∀ i, cycleSpace i → topBettiL.fiber origin)
    (wordLength : cycleIndex → ℕ)
    (cycleIdeal : ∀ i (p : cycleSpace i), Fin (wordLength i) →
      ((F).univ (cycleProjection i p)).X.left.IdealSheafData)
    (hCycleHolomorphic : ∀ i,
      ContMDiff 𝓘(ℂ, Fin (cycleDim i) → ℂ) 𝓘(ℂ, E) ω (cycleProjection i))
    (hHMod : G34HModFamilyFibreIso M relativeA q fibreIso)
    (hSlot : G34PDSlotRealization M relativeA q fibreIso cycleProjection wordLength cycleIdeal)
    (hCycleClass : ∀ (frame : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ]
        topBettiL.fiber origin),
      (∀ m (path : Path.Homotopic.Quotient m origin),
        frame m = (topBettiMark m).trans (topBettiL.transport path)) →
      ∀ i p, cycleClass i p = frame (cycleProjection i p)
        (∑ j : Fin (wordLength i),
          let A := (F).univ (cycleProjection i p)
          Top.restrictedHilbertClass A.X (f1_weilDegree A) (cycleIdeal i p j))) :
    ∀ i, IsLocallyConstant (cycleClass i) :=
  g34_pd7_of_units hPD2 hPD3 hPD4 FlatFamilyFibreClassProps.pd5_of_steps hPD6 hPullback
    M relativeA q fibreIso cycleIndex cycleDim cycleSpace cycleProjection cycleClass wordLength
    cycleIdeal hCycleHolomorphic hHMod hSlot hCycleClass

#print axioms slot_transport
#print axioms g34_pd7_of_units
#print axioms g34_hCycleLocallyConstant_of_pd

end G34PDBridge

end HodgeLean.Foundations.Program.G34Native
