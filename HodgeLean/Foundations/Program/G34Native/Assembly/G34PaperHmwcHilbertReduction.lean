module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertPresentationInputs
public import HodgeLean.Foundations.Library.Families.PolarizationBlock
public import HodgeLean.Foundations.Library.Families.WeilModuliU2H0Steps

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families (RelativePolarizationBlock)
open HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily (gluingData piece)
open HodgeLean.Foundations.Library.Hilbert.RelativeHilbertPresentationInputs

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.G34PaperHmwcHilbertReduction

open G34PaperModuli G34PaperModuliA2W

private theorem ordinaryFamily_dimension {n : ℕ} (M : OrdinaryModel n) (hn : 3 ≤ n) :
    SmoothOfRelativeDimension 8 (M.family hn).total.hom := by
  let hQ := G34HModForgetFrameCarrier.thetaTypeLocally_stable (N := g34N) (n := n) g34Delta
  let hn' := G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn
  rw [OrdinaryModel.family, M.fine.gluedFamily_total hn hQ hn']
  letI hloc : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension.{0} 8) :=
    @HasRingHomProperty.instIsZariskiLocalAtTarget _ _ inferInstance
  letI : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{0} 8) := hloc.toRespects
  refine HodgeLean.Foundations.Library.Families.AbelianSchemeGluingProofs.prop_toBase
    (gluingData hn hQ hn' M.fine) (P := @SmoothOfRelativeDimension.{0} 8) (fun U ↦ ?_)
  exact (MorphismProperty.cancel_right_of_respectsIso (@SmoothOfRelativeDimension.{0} 8)
    (piece M.fine U).val.f U.2.isoSpec.inv).2
      (HodgeLean.Foundations.Library.Families.WeilModuliU2H0Steps.smoothOfRelativeDimension
        (piece M.fine U).val)

private theorem paperFamily_dimension {n : ℕ} (hn : 3 ≤ n) {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) :
    SmoothOfRelativeDimension 8 (K.paperFamily D hn).total.hom :=
  (smoothOfRelativeDimension_isStableUnderBaseChange (n := 8)).of_isPullback
    (IsPullback.of_hasPullback (M.family hn).total.hom
      (paperForget K.ptK D.obj D.thetaType D.w K.forget K.forget_over).left)
    (ordinaryFamily_dimension M hn)

/-- On the prescribed Weil component, pull back the ordinary polarization block and apply
the Hilbert inputs using the specified marked point map and fibre comparison.
Source: G34 v1.5, §6, proof of Lemma 6.1, first paragraph, checked against source. -/
theorem exists_of_inputs {n : ℕ} (hn : 3 ≤ n) {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    (hBlock : Nonempty (RelativePolarizationBlock (Over.mk M.πM) (M.family hn)))
    (absolute : AbsoluteProjectiveHilbert)
    (relative : RelativeHilbertOfClosedEmbedding) :
    Nonempty (HilbertModel (K.paper D) (K.paperFamily D hn) (K.paperPoint D hc) (K.paperIso D hn hc)) := by
  let S := K.paper D
  let A := K.paperFamily D hn
  let U := paperModuliOpens K.ptK D.obj D.thetaType D.w
  letI : LocallyOfFinitePresentation M.πM := M.finitePresentation
  letI : IsSeparated M.πM := M.separated
  letI : IsFinite K.forget := K.finite
  have hπ : U.ι ≫ K.forget ≫ M.πM = S.hom := congrArg (fun g ↦ U.ι ≫ g) K.forget_over
  letI : LocallyOfFiniteType S.hom :=
    hπ ▸ inferInstanceAs (LocallyOfFiniteType (U.ι ≫ K.forget ≫ M.πM))
  letI : IsSeparated S.hom :=
    hπ ▸ inferInstanceAs (IsSeparated (U.ι ≫ K.forget ≫ M.πM))
  letI : TopologicalSpace.NoetherianSpace S.left :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (U : Set K.K))
  letI : CompactSpace S.left := inferInstance
  letI : QuasiCompact S.hom := (quasiCompact_iff_compactSpace S.hom).2 inferInstance
  letI : IsLocallyNoetherian S.left := LocallyOfFiniteType.isLocallyNoetherian S.hom
  obtain ⟨block⟩ := hBlock
  let paperBlock : RelativePolarizationBlock S A :=
    block.baseChange (paperForget K.ptK D.obj D.thetaType D.w K.forget K.forget_over)
  exact ⟨{
    fibreDimension := paperFamily_dimension hn K D
    spaces := {
      polarizationDim := paperBlock.dim
      polarization := paperBlock.pol
      polarizationOverBase := paperBlock.overBase
      projectiveEmbedding := paperBlock.closedImmersion
      fibreIso := K.paperIso D hn hc
      hilbert := fun P _ ↦ relative absolute S A.total.hom paperBlock.dim paperBlock.pol
        paperBlock.overBase paperBlock.closedImmersion P }
    sameIso := rfl }⟩

#print axioms exists_of_inputs

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.G34PaperHmwcHilbertReduction
