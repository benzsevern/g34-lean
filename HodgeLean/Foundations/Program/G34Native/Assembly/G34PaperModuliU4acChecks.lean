module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4acTarget
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4acSteps
public import HodgeLean.Foundations.Library.Families.ForgetFrameCoverBaseInstances
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cTransport
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Checks for A2-W's U4a and the steps of U4a and U4c (`G34PaperModuliU4acDefs`, `G34PaperModuliU4acSteps`)

Imports only modules without proof.
1. `no_polarisedAbelianScheme_level_zero` (independent concrete falsifier): over `ℂ` no polarized abelian scheme of
   positive relative dimension has level `0` (FLT's `P_span` at the unit section would give `Fin (2g) → Fin 0`).
2. `g34HolomorphicThetaPoint_conclusion_level_zero` (falsifier F-U4a-0): U4a's conclusion
   at `n = 0` fails at `origin`, for every `κ` and `q'`; this is why U4a carries the guard `3 ≤ n`.
3. `domain_simplyConnected`, `domain_locallyPathConnected` (independent): the hypotheses of Mathlib's lifting
   criterion used by the body `g34HolomorphicThetaPoint_of_targets` hold for `B`.
4. `g34HolomorphicThetaPoint_at_flt_moduli` (joint satisfiability): at `n = 3` and `g34FrameIndex`, the binders of
   U4a hold for FLT's moduli and the base's theta cover (`forgetFrameCover_baseInstances_at_flt_moduli_complex`), and
   U4a-1 with U4a-2 give a holomorphic lift there through `g34HolomorphicThetaPoint_of_targets`.
5. `markedComparison_ne_neg_of_locallyConstant` (falsifier for the conclusion of U4c-1 and U4c-2): a locally constant
   marked comparison of a normalized transport is the evaluation at every point of `B`, so never the negated
   evaluation where that is nonzero.
6. `no_objIso_of_isEmpty`: without the hypothesis `∀ m, Nonempty (X m ≅ (F).univ m)`
   no re-marking exists.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

namespace G34PaperModuliU4acChecks

open G34HModFamilyIso G34PaperModuliA2W

/-- **Independent concrete falsifier (level `0`).** Over `ℂ`, a polarized abelian scheme of relative dimension
`g > 0` with level `0` does not exist: FLT's `P_span` at the identity of `ℂ` and the unit section (which `0` kills)
gives `c : Fin (2 * g) → Fin 0`.
Source: FLT port at 6e837e75, `AlgebraicGeometry.PolarisedAbelianScheme` (field `P_span`; statement checked against
source); Mumford, *Abelian Varieties* (1970), §6 (the `n`-torsion of an abelian variety over an algebraically closed
field of characteristic prime to `n` is `(ℤ/n)^{2g}`; citation not checked against the text). -/
theorem no_polarisedAbelianScheme_level_zero {g d : ℕ} (hg : 0 < g) (X : PolarisedAbelianScheme g d 0 ℂ) :
    False := by
  obtain ⟨c, -⟩ := X.P_span ℂ (RingHom.id ℂ) (X.L.one _) (X.L.nsmul_zero _ _)
  exact Fin.elim0 (c ⟨0, by omega⟩)

/-- **Falsifier F-U4a-0.** At level `n = 0`, U4a's conclusion fails at `origin` for every `κ` and every `q'`: it
asks for a theta-type object of level `0` over `ℂ`. With binders that hold at empty moduli, the unguarded statement
at `n = 0` would therefore be false, so it carries the guard `3 ≤ n`. `no_polarisedAbelianScheme_level_zero`. -/
theorem g34HolomorphicThetaPoint_conclusion_level_zero {H Hθ M : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    (ι : Hθ ⟶ H) {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying 8 (g34N + 1) 0 (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) S →
        SchemeHomOver s πM}
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk πM) (q' : B → ComplexPoint (Over.mk (ι ≫ πH))) :
    ¬ ∀ m, ∃ X : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) 0
        (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) ℂ,
      (q' m).left ≫ κ.left = (pt ℂ (𝟙 _) X).1 ∧ Nonempty (Over.mk X.val.f ≅ ((F).univ m).X) := by
  intro h
  obtain ⟨X, -⟩ := h origin
  exact no_polarisedAbelianScheme_level_zero (by norm_num) X.val

/-- **Independent: `B` is simply connected.** `B` is contractible (`contractibleSpace_domain`). Source: Hatcher,
*Algebraic Topology* (2002), §1.1 (a contractible space is simply connected; citation not checked against the
text); Mathlib `SimplyConnectedSpace.ofContractible`. -/
theorem domain_simplyConnected : SimplyConnectedSpace B := by
  have := contractibleSpace_domain
  infer_instance

/-- **Independent: `B` is locally path connected.** `B` is open in `ℂ^16`. Source: Mathlib
`Topology.IsOpenEmbedding.locallyPathConnectedSpace` and `LocallyConvexSpace.toLocallyPathConnectedSpace`;
Hatcher, *Algebraic Topology* (2002), §1.3 (citation not checked against the text). -/
theorem domain_locallyPathConnected : LocallyPathConnectedSpace B :=
  (wtr_Domain 4).isOpen.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace

/-- **Joint satisfiability of U4a's binders, and U4a there from its steps.** At `n = 3` and the frame index
`g34FrameIndex`, FLT's framed fine moduli `H`, the base's theta cover `ι` and FLT's theta-type fine moduli `M` with
the base's forget-frame map `κ` satisfy every binder of U4a; given U4a-1 and U4a-2,
`g34HolomorphicThetaPoint_of_targets` gives a holomorphic `q'` to the cover classifying, through `κ`, the G34 fibres.

`Library.Families.forgetFrameCover_baseInstances_at_flt_moduli_complex`; `g34HolomorphicThetaPoint_of_targets`. -/
theorem g34HolomorphicThetaPoint_at_flt_moduli (hC : g34HolomorphicClassifyingMap_target 3 le_rfl)
    (hK : forgetFrame_analyticCovering_target (n := 3) g34Delta g34FrameIndex) :
    ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of ℂ)) (Hθ : Scheme.{0}) (ι : Hθ ⟶ H)
      (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of ℂ))
      (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
        PolarisedAbelianScheme.Satisfying 8 (g34N + 1) 3 (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) S →
          SchemeHomOver s πM)
      (κ : Over.mk (ι ≫ πH) ⟶ Over.mk πM) (_ : LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom)
      (_ : QuasiCompact (Over.mk (ι ≫ πH)).hom) (_ : IsSeparated (Over.mk (ι ≫ πH)).hom),
      IsClosedImmersion ι ∧ PolarisedAbelianScheme.Satisfying.IsFineModuli 8 (g34N + 1) 3
        (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) M πM pt ∧
      ∃ q' : B → ComplexPoint (Over.mk (ι ≫ πH)),
        an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q' ∧
        ∀ m, ∃ X : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) 3
            (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) ℂ,
          (q' m).left ≫ κ.left = (pt ℂ (𝟙 _) X).1 ∧ Nonempty (Over.mk X.val.f ≅ ((F).univ m).X) := by
  obtain ⟨H, πH, ptH, Hθ, ι, M, πM, pt, hH, hιc, -, -, -, h1, h2, h3, hιθ, hM, κ, hκ⟩ :=
    Library.Families.forgetFrameCover_baseInstances_at_flt_moduli_complex g34Delta g34Delta_prod g34FrameIndex
      (le_refl 3)
  have := h1
  have := h2
  have := h3
  exact ⟨H, πH, Hθ, ι, M, πM, pt, κ, h1, h2, h3, hιc, hM,
    g34HolomorphicThetaPoint_of_targets le_rfl g34FrameIndex hC hK hH ι hιc hιθ hM κ hκ⟩

/-- **Falsifier for the conclusion of U4c-1 and U4c-2.** If the marked comparison of a normalized transport is
locally constant on `B`, it is the evaluation at every `m` (as at `origin`, `B` being connected), so it is never the
negated evaluation `-(f l)` when `f l ≠ 0`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.354-360 (checked against
source); Mathlib `IsLocallyConstant.apply_eq_of_preconnectedSpace`; `markedComparison_origin`. -/
theorem markedComparison_ne_neg_of_locallyConstant (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total)
    (hφ : φ origin = Homeomorph.refl _) (hlc : IsLocallyConstant (markedComparison M relativeA q fibreIso φ))
    (m : B) (f : weil_period_Lattice (Fin 4 ⊕ Fin 4) →+ ℚ) (l : weil_period_Lattice (Fin 4 ⊕ Fin 4))
    (hfl : f l ≠ 0) :
    markedComparison M relativeA q fibreIso φ m f l ≠ -(f l) := by
  have := contractibleSpace_domain
  rw [hlc.apply_eq_of_preconnectedSpace m origin, markedComparison_origin M relativeA q fibreIso φ hφ f l]
  intro h
  exact hfl (by linarith)

/-- **Falsifier: without fibre isomorphisms there is no re-marking.** If some `X m₀` is not
isomorphic to the G34 fibre, no family `objIso` exists, whatever is asked of it; so U4c and U4c-2 are false without
their hypothesis `∀ m, Nonempty (X m ≅ (F).univ m)`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.354-360 (checked against source). -/
theorem no_objIso_of_isEmpty {X : B → Over (Spec (CommRingCat.of ℂ))} (m₀ : B)
    (h : IsEmpty (X m₀ ≅ ((F).univ m₀).X)) (P : (∀ m, X m ≅ ((F).univ m).X) → Prop) :
    ¬ ∃ objIso : ∀ m, X m ≅ ((F).univ m).X, P objIso :=
  fun ⟨objIso, _⟩ ↦ h.false (objIso m₀)

/- U4a (amended, with the guard) from U4a-1 and U4a-2, at every level `3 ≤ n` and the frame index
`g34FrameIndex`. -/
example (n : ℕ) (hn : 3 ≤ n) (hC : g34HolomorphicClassifyingMap_target n hn)
    (hK : forgetFrame_analyticCovering_target (n := n) g34Delta g34FrameIndex) :
    g34HolomorphicThetaPoint_target n hn g34FrameIndex :=
  g34HolomorphicThetaPoint_of_targets hn g34FrameIndex hC hK

/- U4c-1 (`comparisonLocallyConstant_of_transport_target`) with the base's U2 consumer: from one normalized
trivializing transport with locally constant marked comparison, the consumer proposition. -/
example (h1 : comparisonLocallyConstant_of_transport_target) (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total)
    (hφ : φ origin = Homeomorph.refl _)
    (Φ : B × ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      {x : B × ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) //
        Point.map (G34PDBridge.totalProj M relativeA) x.2 = q x.1})
    (hΦ : ∀ m y, (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl M relativeA (q m) (φ m y)))
    (hlc : IsLocallyConstant (markedComparison M relativeA q fibreIso φ)) :
    G34PDBridge.G34HModFamilyFibreIso M relativeA q fibreIso :=
  g34HModFamilyFibreIso_of_trivialization M relativeA q fibreIso φ Φ hΦ
    (hMarked_of_comparisonLocallyConstant M relativeA q fibreIso
      (h1 M relativeA q fibreIso φ hφ ⟨Φ, hΦ⟩ hlc) φ hφ ⟨Φ, hΦ⟩)

/-- **U4c-1 at the U2 consumer.** One locally constant marking suffices to construct the marked family
fibre comparison. -/
theorem g34HModFamilyFibreIso_of_one_locallyConstant_transport (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total)
    (hφ : φ origin = Homeomorph.refl _)
    (Φ : B × ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      {x : B × ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) //
        Point.map (G34PDBridge.totalProj M relativeA) x.2 = q x.1})
    (hΦ : ∀ m y, (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl M relativeA (q m) (φ m y)))
    (hlc : IsLocallyConstant (markedComparison M relativeA q fibreIso φ)) :
    G34PDBridge.G34HModFamilyFibreIso M relativeA q fibreIso :=
  g34HModFamilyFibreIso_of_trivialization M relativeA q fibreIso φ Φ hΦ
    (hMarked_of_comparisonLocallyConstant M relativeA q fibreIso
      (comparisonLocallyConstant_of_transport M relativeA q fibreIso φ hφ ⟨Φ, hΦ⟩ hlc) φ hφ ⟨Φ, hΦ⟩)

open scoped CategoryTheory.MonObj in
/-- At a compatible identity origin marking, U4c-2 supplies the comparison used by U4c-1.
Source: G34 v1.5, §6 lem:locus l.354–360 (checked against source); `reMarking_atTransport_target`. -/
theorem reMarking_of_compatibleIdentity_atTransport (h1 : comparisonLocallyConstant_of_transport_target) (h2 : reMarking_atTransport_target)
    (M : Over (Spec (CommRingCat.of ℂ))) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hq : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification M) q)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total)
    (hφ : φ origin = Homeomorph.refl _)
    (hΦ : ∃ Φ : B × ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
        {x : B × ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) //
          Point.map (G34PDBridge.totalProj M relativeA) x.2 = q x.1},
      ∀ m y, (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl M relativeA (q m) (φ m y)))
    (hpoint : Point.map (fibreIso origin ≪≫ Iso.refl _).hom 1 = 1)
    (hP : ∀ m : B, IsProjective (b1_complexFiber relativeA (q m)).total.hom)
    (hplane : ∀ m : B, G34PaperModuliU4cLocus.fixedHodgePlane m =
      G34PaperModuliU4cLocus.relativeHodgePlane M relativeA q (fibreIso origin ≪≫ Iso.refl _) φ m (hP m)) :
    ∃ objIso : ∀ m, ((F).univ m).X ≅ ((F).univ m).X,
      ComparisonLocallyConstant M relativeA q (fun m ↦ fibreIso m ≪≫ objIso m) := by
  obtain ⟨objIso, _, _, hlc⟩ := h2 M relativeA q hq (fun m ↦ ((F).univ m).X) fibreIso
    (fun _ ↦ ⟨Iso.refl _⟩) (Iso.refl _) hpoint φ hφ hΦ hP hplane
  exact ⟨objIso, h1 M relativeA q _ φ hφ hΦ hlc⟩

#print axioms g34HModFamilyFibreIso_of_one_locallyConstant_transport
#print axioms no_polarisedAbelianScheme_level_zero
#print axioms g34HolomorphicThetaPoint_conclusion_level_zero
#print axioms domain_simplyConnected
#print axioms domain_locallyPathConnected
#print axioms g34HolomorphicThetaPoint_at_flt_moduli
#print axioms markedComparison_ne_neg_of_locallyConstant
#print axioms no_objIso_of_isEmpty
#print axioms reMarking_of_compatibleIdentity_atTransport

end G34PaperModuliU4acChecks

end HodgeLean.Foundations.Program.G34Native

end
