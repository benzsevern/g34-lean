module

public import HodgeLean.Papers.G34.Assembly.G34PaperHmwcW4
import HodgeLean.Papers.G34.Assembly.TheoremAWitnessFinal
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwc
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliGeometry
import HodgeLean.Foundations.Program.G34Native.Assembly.G34Q0Coverage
import HodgeLean.Foundations.Program.G34Native.Assembly.G34ResolvedHilbertWords
import HodgeLean.Foundations.Program.G34Native.LemGm.IsotypicR1Rational
import HodgeLean.Foundations.Program.G34Native.RationalSigmaGeneratorChecks
import HodgeLean.Foundations.Library.Families.WeilOrderInstallationAssembly

/-! # G34 Theorem A witness assembled at full level three -/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34TheoremASkeleton

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The level-three Hilbert resolution supplies the cycle family for W4. The printed
rational σ-module supplies the sheaf data and the Schoen witness supplies Corollary 4.7.
Source: G34 v1.5, Theorem A (TeX lines 77–79), §6 Lemma 6.1 and transfer
(`lem:locus`, `thm:transfer`, lines 352–371), and §9, proof of Theorem A (lines 544–546),
checked against source. -/
theorem theoremA_skeleton (X : Over (Spec ↧ℂ))
    [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] : G34TheoremAStatement X := by
  have hMarked : G34PaperHmwc.MarkedRouteInput := fun {n} hn M ↦ by
    obtain ⟨C⟩ := G34PaperHmwc.exists_markedAnalyticCover (n := n) hn M
    exact C.installOrder WeilOrderInstallationAssembly.algebraization
  have hResolved : G34PaperHmwc.ResolvedHilbertWordsInput := by
    unfold G34PaperHmwc.ResolvedHilbertWordsInput
    intro n hn M K D hc H
    letI := H.finiteType
    letI := H.quasiCompact
    letI := H.separated
    letI := G34PaperHmwc.WeilModel.paper_smoothOfRelativeDimension (n := n) K D hn
    exact G34PaperHmwc.G34ResolvedHilbertWords.exists_resolvedHilbertWords_of_localInverses H
      (G34Q0Coverage.paperPoint_hasAnalyticLocalInverses K D hn hc)
  letI := RationalSigmaGeneratorChecks.printedSigmaModule_moduleFinite
  letI := LemGm.gmFlatIso_card_ne_zero
  let 𝓐 := LemGm.isotypicR1_ratStructure printedSigmaModule
  exact G34PaperHmwc.hmwc_feeds_w4 3 le_rfl G34PaperHmwc.exists_finiteWeilModel hMarked
    G34PaperHmwc.continuous_weilClassifyingMap_at_markedRoute
    G34PaperHmwc.exists_paperHilbertSpaces hResolved G34PaperHmwc.flatHilbertSlotFamily
    G34PaperHmwc.wordClass_transportFrame printedSigmaModule printedSigmaModule_rationalSigmaModule
    𝓐 _ (Iso.refl _)
    ⟨𝓐.sheaf, 𝓐.underlyingIso ≪≫ LemGm.gmSheafIsoDeck (K := ℚ) printedSigmaModule _ (Iso.refl _) 1⟩
    TheoremAWitness.theoremA_hCor47_holds X

end HodgeLean.Papers.G34.G34TheoremASkeleton
