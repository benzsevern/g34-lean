module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFiniteModel
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFlatSlotFamily
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcWordClass
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcProofs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFromInputs

/-! # Rows 47 and 48 at the G34 paper universal family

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


/-- Joint geometric input for the marked route at full level on the supplied ordinary model.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141), §2.1 (subsec:moduli,
TeX lines 149–150) and §6 (thm:transfer, TeX line 371), checked against source. -/
theorem exists_markedAnalyticCover {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n) :
    Nonempty (MarkedAnalyticCover hn M) :=
  G34PaperHmwcProofs.exists_markedAnalyticCover_aux hn M

/-- Continuity of the lift that carries the Weil action on the same marked fibres.
Source: G34 v1.5, §2.1 and §6, theorem thm:transfer (checked against source); Deligne–Milne (1982),
I §6, proof of Proposition 6.1. -/
theorem continuous_weilClassifyingMap_at_markedRoute {n : ℕ} (hn : 3 ≤ n) {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n)
    (hroute : G34PDBridge.G34HModFamilyFibreIso (Over.mk M.πM) (M.family hn)
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType) (D.ordinaryIso M hn)) :
    Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w) :=
  G34PaperHmwcProofs.continuous_weilClassifyingMap_at_markedRoute_aux hn K D hroute

/-- Relative Hilbert representability in the embedded paper universal family.
Source: G34 v1.5, §6, proof of Lemma 6.1, first paragraph (checked against source). -/
theorem exists_paperHilbertSpaces {n : ℕ} (hn : 3 ≤ n) {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)) :
    Nonempty (HilbertModel (K.paper D) (K.paperFamily D hn) (K.paperPoint D hc) (K.paperIso D hn hc)) :=
  G34PaperHmwcProofs.exists_paperHilbertSpaces_aux hn K D hc

private theorem flatHilbertSlotFamily_ideal_check {M : Over CSpec} {A : RelativeAbelianScheme M.left}
    {q : B → ComplexPoint M} {fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
    {H : HilbertModel M A q fibreIso} (R : ResolvedWords H) (i : R.index) (j : Fin (R.length i))
    (p : R.space i) :
    ∃ S : ResolvedSlotFamily R i j, R.ideal i p j =
      S.ambient.K.comap ((S.ambient.φ p).hom ≫ pullback.fst _ (S.ambient.σ p).left) := by
  obtain ⟨S⟩ := flatHilbertSlotFamily R i j
  exact ⟨S, S.ambient.ideal p⟩

example (n : ℕ) (hn : 3 ≤ n) (M : OrdinaryModel n) :
    Nonempty (WeilModel M) :=
  exists_finiteWeilModel n hn M

example {n : ℕ} (hn : 3 ≤ n) {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n)
    (hroute : G34PDBridge.G34HModFamilyFibreIso (Over.mk M.πM) (M.family hn)
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType) (D.ordinaryIso M hn)) :
    Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w) :=
  continuous_weilClassifyingMap_at_markedRoute hn K D hroute

example {n : ℕ} (hn : 3 ≤ n) {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)) :
    Nonempty (HilbertModel (K.paper D) (K.paperFamily D hn) (K.paperPoint D hc) (K.paperIso D hn hc)) :=
  exists_paperHilbertSpaces hn K D hc

example {M : Over CSpec} {A : RelativeAbelianScheme M.left}
    {q : B → ComplexPoint M} {fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
    {H : HilbertModel M A q fibreIso} (R : ResolvedWords H) (i : R.index) (j : Fin (R.length i)) :
    Nonempty (ResolvedSlotFamily R i j) :=
  flatHilbertSlotFamily R i j

example {M : Over CSpec} {A : RelativeAbelianScheme M.left}
    {q : B → ComplexPoint M} {fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
    {H : HilbertModel M A q fibreIso} (R : ResolvedWords H)
    (slots : ∀ i j, ResolvedSlotFamily R i j) :
    WordClassAgreement R (resolvedCycleClass R slots) :=
  wordClass_transportFrame R slots

#print axioms flatHilbertSlotFamily_ideal_check

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.exists_finiteWeilModel
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.exists_markedAnalyticCover
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.continuous_weilClassifyingMap_at_markedRoute
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.exists_paperHilbertSpaces
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.flatHilbertSlotFamily
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.wordClass_transportFrame