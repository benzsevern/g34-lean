module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4acTarget
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cLocus
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cReMarkingSteps

/-! # A2-W, U4c from its steps (body)

PAPER: weil-qsqrt3-v1.5.tex §6 lem:locus l.354-360; checked against source. The fibre isomorphisms are chosen again
for each `m`.

- `G34PaperModuliU4cSteps.forgetFrameFibreIso_eq_trans`: `forgetFrameFibreIso` at `objIso` is `forgetFrameFibreIso` at
  any `objIso₀`, followed by `objIso₀ m` inverted and `objIso m`; so it has the shape `α m ≪≫ objIso m` of U4c-2
  with `α` independent of `objIso`.
- `g34ReMarking_of_targets`: U4c from U4c-1 (`comparisonLocallyConstant_of_transport_target`) and U4c-2
  (`reMarking_atTransport_target`). If no normalized transport of a trivialization exists, `ComparisonLocallyConstant`
  holds for any choice; otherwise U4c-2 at such a transport gives `objIso`, and U4c-1 extends local constancy to every
  transport.
This module has no proof of its own; its closure has `gluedFamily_polarizationBlock` (HM-A2P-pol) through
`G34PaperModuliU4cDefs`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily

namespace G34PaperModuliU4cSteps

open G34HModForgetFrameCarrier

/-- **Changing the last factor of a composite isomorphism.** `s ≪≫ q ≪≫ e ≪≫ b` is `s ≪≫ q ≪≫ e ≪≫ b₀`, followed by
`b₀` inverted and `b`.
Source: Mathlib `CategoryTheory.Iso.hom_inv_id_assoc`; Mac Lane, *Categories for the Working Mathematician*, 2nd ed.
(1998), §I.5 (isomorphisms; citation not checked against the text). -/
theorem iso_trans_eq_trans_symm_trans {C : Type*} [Category C] {P Q R S T : C} (s : P ≅ Q) (q : Q ≅ R)
    (e : R ≅ S) (b b₀ : S ≅ T) : s ≪≫ q ≪≫ e ≪≫ b = ((s ≪≫ q ≪≫ e ≪≫ b₀) ≪≫ b₀.symm) ≪≫ b := by
  ext1
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- **`forgetFrameFibreIso` in the shape `α m ≪≫ objIso m`.** Changing `objIso₀` to `objIso` in
`forgetFrameFibreIso` composes with `objIso₀ m` inverted and `objIso m`.
Source: `iso_trans_eq_trans_symm_trans`; `forgetFrameFibreIso`, `classifyingFibreIso` (G34 v1.5,
Thm. thm:transfer l.371, as cited there). -/
theorem forgetFrameFibreIso_eq_trans {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (𝒜 : RelativeAbelianScheme (Over.mk πM).left)
    (e𝒜 : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S),
      (b1_baseChange 𝒜 (pt S s X).1).total ≅ Over.mk X.val.f)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (objIso₀ objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X) :
    forgetFrameFibreIso ι 𝒜 e𝒜 c hc obj hQ q' hq' objIso =
      fun m ↦ (forgetFrameFibreIso ι 𝒜 e𝒜 c hc obj hQ q' hq' objIso₀ m ≪≫ (objIso₀ m).symm) ≪≫ objIso m := by
  funext m
  exact iso_trans_eq_trans_symm_trans _ _ _ (objIso m) (objIso₀ m)

end G34PaperModuliU4cSteps

namespace G34PaperModuliA2W

open G34HModForgetFrameCarrier G34HModFamilyIso

/-- **U4c from U4c-1 and U4c-2 (body).** The re-marking of U4c exists for every `3 ≤ n` and frame index `e`, given
transport independence (U4c-1) and the re-marking at one transport (U4c-2). Source: G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.354-360 (checked against source). -/
theorem g34ReMarking_of_targets {n : ℕ} (hn : 3 ≤ n) (e : Fin (g34N + 1) ≃ ((i : Fin 8) → ZMod (g34Delta i)))
    (h1 : comparisonLocallyConstant_of_transport_target) (h2 : reMarking_atTransport_target) :
    g34ReMarking_target n hn e := by
  intro H πH ptH hH Hθ ι hιc _ _ _ hιθ M πM pt hM κ hκ obj hθ q' hq' hhol hiso
  by_contra hcon
  refine hcon ⟨fun m ↦ (hiso m).some, fun φ h0 hΦ ↦ ?_⟩
  exfalso
  let M' := Over.mk (ι ≫ πH)
  let relativeA := b1_baseChange (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn
    (thetaTypeLocally_stable g34Delta) (isUnit_natCast_of_three_le hn) hM) κ.left
  let X (m : B) := Over.mk (obj m).f
  let α (m : B) : (b1_complexFiber relativeA (q' m)).total ≅ X m :=
    forgetFrameFibreIso ι
        (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn (thetaTypeLocally_stable g34Delta)
          (isUnit_natCast_of_three_le hn) hM)
        (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso hn
          (thetaTypeLocally_stable g34Delta) (isUnit_natCast_of_three_le hn) hM)
        κ hκ obj
        (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod e (obj m) (hθ m))
        q' hq' (fun m ↦ (hiso m).some) m ≪≫ ((hiso m).some).symm
  obtain ⟨objIso0, hP, hpoint, hplane⟩ := reMarking_compatibleOrigin_of_hodgePlanes
    G34PaperModuliU4cLocus.transportedHodgePlaneCoincidence_isClosedAnalytic
    G34PaperModuliU4cLocus.transportedLatticeHodgeIso_iff M' relativeA q' hhol X α hiso φ h0 hΦ
  obtain ⟨objIso, _, _, hlc⟩ := h2 M' relativeA q' hhol X α hiso objIso0 hpoint φ h0 hΦ hP hplane
  refine hcon ⟨objIso, h1 _ _ q' _ φ h0 hΦ ?_⟩
  rw [G34PaperModuliU4cSteps.forgetFrameFibreIso_eq_trans ι _ _ κ hκ obj _ q' hq' (fun m ↦ (hiso m).some) objIso]
  exact hlc

end G34PaperModuliA2W

end HodgeLean.Foundations.Program.G34Native

end

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cSteps.iso_trans_eq_trans_symm_trans
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cSteps.forgetFrameFibreIso_eq_trans
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.g34ReMarking_of_targets
