module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PDBridge
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PDSupply
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PDSupplyPD2
public import HodgeLean.Foundations.Library.Hilbert.ComplexPointsPullback
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_quasiProjective


/-! # Explicit inputs for rows 47 and 48 at the G34 paper universal family

The assembly uses the finite Weil forgetful model, the marked ordinary route, and the resolved
slot families in the paper component. The two rows use the same ideals, classes and transport.
Scope: implication from `exists_finiteWeilModel`, `exists_markedRoute`,
`continuous_weilClassifyingMap_at_markedRoute`, `exists_paperHilbertSpaces`,
`exists_resolvedHilbertWords`, `flatHilbertSlotFamily` and `wordClass_transportFrame`
to W4 rows 47 and 48 (`hCycleLocallyConstant` and `hCycleClass`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hilbert HodgeLean.Foundations.Library.Families.WeilModuli
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli G34PaperModuliA2W

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)


/-- W2/W3 at the paper theta type and full level, over the supplied ordinary fine model.
Source: G34 v1.5, §2.1 (checked against source); Lan (2021), Cor. 1.4.1.12 and Rem. 1.4.3.9. -/
abbrev FiniteWeilModelInput : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (M : OrdinaryModel n),
    Nonempty (WeilModel M)

/-- The joint A2-W route (ii) witness and H1 on the prescribed level fibres.
Source: G34 v1.5, §2.1 and §6, theorem thm:transfer (checked against source); Birkenhake–Lange,
2nd ed. (2004), Th. 8.3.2 and §8.7. -/
abbrev MarkedRouteInput : Prop :=
  ∀ {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n),
    ∃ D : MarkedFibres n, G34PDBridge.G34HModFamilyFibreIso (Over.mk M.πM) (M.family hn)
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType) (D.ordinaryIso M hn)

/-- Continuity of the lift that carries the Weil action on the same marked fibres.
Source: G34 v1.5, §2.1 and §6, theorem thm:transfer (checked against source); Deligne–Milne (1982),
I §6, proof of Proposition 6.1. -/
abbrev WeilContinuityInput : Prop :=
  ∀ {n : ℕ} (hn : 3 ≤ n) {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n)
    (hroute : G34PDBridge.G34HModFamilyFibreIso (Over.mk M.πM) (M.family hn)
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType) (D.ordinaryIso M hn)),
    Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)

/-- Relative Hilbert representability in the embedded paper universal family.
Source: G34 v1.5, §6, proof of Lemma 6.1, first paragraph (checked against source). -/
abbrev PaperHilbertSpacesInput : Prop :=
  ∀ {n : ℕ} (hn : 3 ≤ n) {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)),
    Nonempty (HilbertModel (K.paper D) (K.paperFamily D hn) (K.paperPoint D hc) (K.paperIso D hn hc))

/-- The countable smooth refinements of finite Hilbert words on the paper family.
Source: G34 v1.5, §6, proof of Lemma 6.1, second paragraph (checked against source). -/
abbrev ResolvedHilbertWordsInput : Prop :=
  ∀ {n : ℕ} (hn : 3 ≤ n) {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    (H : HilbertModel (K.paper D) (K.paperFamily D hn) (K.paperPoint D hc) (K.paperIso D hn hc)),
    Nonempty (ResolvedWords H)

/-- The pullback of the universal flat closed subscheme along a resolved slot.
Source: G34 v1.5, §6, proof of Lemma 6.1, second paragraph (checked against source). -/
abbrev FlatHilbertSlotFamilyInput : Prop :=
  ∀ {M : Over CSpec} {A : RelativeAbelianScheme M.left}
    {q : B → ComplexPoint M} {fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
    {H : HilbertModel M A q fibreIso} (R : ResolvedWords H) (i : R.index) (j : Fin (R.length i)),
    Nonempty (ResolvedSlotFamily R i j)

/-- The class of the resolved cycle word is the W4 class in its transport frame.
Source: G34 v1.5, §6, proof of Lemma 6.1, second paragraph (checked against source). -/
abbrev WordClassTransportInput : Prop :=
  ∀ {M : Over CSpec} {A : RelativeAbelianScheme M.left}
    {q : B → ComplexPoint M} {fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
    {H : HilbertModel M A q fibreIso} (R : ResolvedWords H)
    (slots : ∀ i j, ResolvedSlotFamily R i j),
    WordClassAgreement R (resolvedCycleClass R slots)

private theorem ordinaryModel_nonempty {n : ℕ} (hn : 3 ≤ n) : Nonempty (OrdinaryModel n) := by
  obtain ⟨M, πM, pt, hM, hsep, hqc, hfp, -⟩ :=
    PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective
      8 g34N n g34Delta g34Delta_prod hn ℂ (G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn)
      (isUnit_iff_ne_zero.mpr (by norm_num))
  exact ⟨⟨M, πM, pt, hM, hsep, hqc, hfp⟩⟩

private theorem ordinary_comparison_at_pullback {M M' : Over CSpec} (c : M' ⟶ M)
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (q' : B → ComplexPoint M')
    (hq : q = fun m ↦ q' m ≫ c)
    (fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X)
    (h : G34PDBridge.G34HModFamilyFibreIso M A q fibreIso) :
    G34PDBridge.G34HModFamilyFibreIso M A (fun m ↦ q' m ≫ c)
      (fun m ↦ b1_complexFiber_baseChangeIso A c (q' m) ≪≫
        pullbackClassifyingFibreIso c A (q m) (q' m) (congrFun hq m) (fibreIso m)) := by
  subst q
  simpa only [pullbackClassifyingFibreIso, eqToIso_refl, Iso.refl_trans, Iso.self_symm_id_assoc] using h

private theorem hmod_at_paper {n : ℕ} (hn : 3 ≤ n) {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    (hroute : G34PDBridge.G34HModFamilyFibreIso (Over.mk M.πM) (M.family hn)
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType) (D.ordinaryIso M hn)) :
    G34PDBridge.G34HModFamilyFibreIso (K.paper D) (K.paperFamily D hn) (K.paperPoint D hc)
      (K.paperIso D hn hc) := by
  have hmem := weilClassifyingMap_mem_component K.ptK D.obj D.thetaType D.w hc
  have hpoint := paperClassifyingMap_eq_comp_paperForget (pt := M.pt) K.ptK K.forget K.forget_over K.forget_point
    D.obj D.thetaType D.w hmem
  have hq := continuous_paperModuliClassifyingMap_of_continuous K.ptK D.obj D.thetaType D.w hmem hc
  refine g34HModFamilyFibreIso_paperModuli K.ptK K.forget K.forget_over D.obj D.thetaType D.w hmem
    hq (M.family hn) (K.paperIso D hn hc) ?_
  exact ordinary_comparison_at_pullback _ (M.family hn) _ (K.paperPoint D hc) hpoint
    (D.ordinaryIso M hn) hroute

/-- The row 47 and row 48 supplier at the prescribed full level. The projection, slots and
class labels come from one Hilbert resolution family at the paper component.
Source: G34 v1.5, §2.1 and §6, proof of Lemma 6.1 (checked against source). -/
theorem hmwc_of_inputs (n : ℕ) (hn : 3 ≤ n)
    (exists_finiteWeilModel : FiniteWeilModelInput)
    (exists_markedRoute : MarkedRouteInput)
    (continuous_weilClassifyingMap_at_markedRoute : WeilContinuityInput)
    (exists_paperHilbertSpaces : PaperHilbertSpacesInput)
    (exists_resolvedHilbertWords : ResolvedHilbertWordsInput)
    (flatHilbertSlotFamily : FlatHilbertSlotFamilyInput)
    (wordClass_transportFrame : WordClassTransportInput) : Statement n hn := by
  obtain ⟨M⟩ := ordinaryModel_nonempty hn
  obtain ⟨D, hroute⟩ := exists_markedRoute hn M
  obtain ⟨K⟩ := exists_finiteWeilModel n hn M
  have hc := continuous_weilClassifyingMap_at_markedRoute hn K D hroute
  have hmod := hmod_at_paper hn K D hc hroute
  obtain ⟨H⟩ := exists_paperHilbertSpaces hn K D hc
  obtain ⟨R⟩ := exists_resolvedHilbertWords hn K D hc H
  let slots (i : R.index) (j : Fin (R.length i)) : ResolvedSlotFamily R i j :=
    Classical.choice (flatHilbertSlotFamily R i j)
  have hword := wordClass_transportFrame R slots
  refine ⟨M, D, K, hc, H, R, slots, ?_, hword⟩
  exact G34PDBridge.g34_hCycleLocallyConstant_of_pd
    G34PDSupply.g34_pd2_supply G34PDSupply.g34_pd3nat_supply G34PDSupply.g34_pd4_supply
    G34PDSupply.g34_pd6_supply complexPointsPullbackHomeomorph
    (K.paper D) (K.paperFamily D hn) (K.paperPoint D hc) (K.paperIso D hn hc)
    R.index R.dim R.space R.projection (resolvedCycleClass R slots) R.length R.ideal R.holomorphic
    hmod (fun i j ↦ ⟨(slots i j).ambient⟩) hword

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.hmwc_of_inputs
