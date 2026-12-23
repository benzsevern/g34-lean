module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Library.Hilbert.CTrimJointMapDefs

/-! # Bodies for C1.3 C3a: affine classifiers at the prescribed Weil pair

The rank transport of B4's A7 record to the frame rank of the marked fibres, the
projection of a framed base change to FLT's polarized pullback, and the two point
equalities of the Weil and ordinary fine moduli at the specialized Weil pair. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers
open HodgeLean.Foundations.Library.Families.WeilModuli
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap

namespace HodgeLean.Foundations.Program.G34Native.G34CTrimAffineClassifiersProofs

open G34PaperHmwc G34PaperModuliA2W G34PaperModuli

local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally g34Delta
local notation "Pair" => WeilPair O star 4 8 (g34N + 1)
local notation "spec(" a ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))
local notation "Retained(" q ", " s ")" => {w // q w s ≠ 0}

/-- A framed family at the frame rank `g34N`, read at any rank `N` equal to it.
Source: Lean 4 core, `Eq.rec` (the cast along `N = g34N`). -/
def g34_atChartRank {S : Type} [CommRing S] {N n : ℕ} (hN : N = g34N)
    (X : FramedPolarisedAbelianScheme 8 g34N n S) : FramedPolarisedAbelianScheme 8 N n S :=
  hN ▸ X

example {S : Type} [CommRing S] {n : ℕ} (X : FramedPolarisedAbelianScheme 8 g34N n S) :
    g34_atChartRank rfl X = X := rfl

/-- Proofs for the rank transport of B4's A7 record (adapter (a)). -/
theorem g34_chartRank_transport_aux {R R₀ W₀ : Type} [CommRing R] [CommRing R₀]
    [Algebra ℂ R] [Algebra ℂ R₀] {N n : ℕ} (hN : N = g34N)
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots N a₀ q q₀ w₀} {s : R₀}
    {q_s : Retained(q₀, s) → Localization.Away s →ₐ[ℂ] ℂ}
    {F_S : FramedPolarisedAbelianScheme 8 N n (Localization.Away s)}
    (D : MarkedFibres n) (m : Retained(q₀, s) → wtr_Domain 4)
    (C : A7MarkedEmbeddedFibres A₃ s q_s F_S (fun w ↦ g34_atChartRank hN (D.obj (m w))))
    (hmarks : ∀ j, orderedMark F_S j ≫ C.model.hom ≫ C.J.subschemeι = C.η j)
    (hbase : ∀ w, FramedBaseChangeAlong (q_s w).toRingHom F_S (g34_atChartRank hN (D.obj (m w)))
      ((C.e w).hom ≫ pullback.fst F_S.f (spec(q_s w)))) :
    ∃ (A₃' : A3MarkedPivots g34N a₀ q q₀ w₀)
      (F_S' : FramedPolarisedAbelianScheme 8 g34N n (Localization.Away s))
      (C' : A7MarkedEmbeddedFibres A₃' s q_s F_S' (fun w ↦ D.obj (m w))),
      (∀ j, orderedMark F_S' j ≫ C'.model.hom ≫ C'.J.subschemeι = C'.η j) ∧
      ∀ w, FramedBaseChangeAlong (q_s w).toRingHom F_S' (D.obj (m w))
        ((C'.e w).hom ≫ pullback.fst F_S'.f (spec(q_s w))) := by
  subst hN
  exact ⟨A₃, F_S, C, hmarks, hbase⟩

/-- A framed base change projects to FLT's polarized pullback: the cartesian square,
group law and level clauses of the polarized part, with the global line isomorphism
of the section clause.
Source: FLT at 6e837e75 (2026), Definition `PolarisedAbelianScheme.IsPullback`;
`FramedBaseChangeAlong` (C1.3 joint-map interface). -/
theorem isPullback_of_framedBaseChangeAlong {S T : Type} [CommRing S] [CommRing T] {N n : ℕ}
    {φ : S →+* T} {F_S : FramedPolarisedAbelianScheme 8 N n S}
    {F_T : FramedPolarisedAbelianScheme 8 N n T} {j : F_T.A ⟶ F_S.A}
    (h : FramedBaseChangeAlong φ F_S F_T j) :
    PolarisedAbelianScheme.IsPullback φ F_S.toPolarisedAbelianScheme
      F_T.toPolarisedAbelianScheme := by
  obtain ⟨hsq, hmul, hlevel, _⟩ := h.polarized
  obtain ⟨e, _⟩ := h.sections
  exact ⟨j, hsq, hmul, hlevel, ⟨e⟩⟩

/-- An evaluation of the coefficient algebra is a section of its structure map.
Source: Mathlib v4.36.0, `AlgebraicGeometry.Spec.map_id` and `CategoryTheory.Over.w`. -/
theorem coefficientSpecMap_comp_hom {B : Type} [CommRing B] [Algebra ℂ B] (q : B →ₐ[ℂ] ℂ) :
    (coefficientSpecMap q).left ≫ (coefficientSpec B).hom = 𝟙 (Spec (CommRingCat.of ℂ)) := by
  rw [Over.w (coefficientSpecMap q)]
  change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
  rw [show CommRingCat.ofHom (algebraMap ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) from rfl, Spec.map_id]

/-- Proofs for the affine classifiers at the prescribed Weil pair. -/
theorem g34_cTrim_affineClassifiers_aux {n : ℕ} {Mo : OrdinaryModel n} (K : WeilModel Mo)
    (D : MarkedFibres n) {B : Type} [CommRing B] [Algebra ℂ B]
    (F_B : FramedPolarisedAbelianScheme 8 g34N n B)
    (hThetaB : Theta B F_B.toPolarisedAbelianScheme)
    (action_B : WeilStructure O star 4 F_B.toPolarisedAbelianScheme)
    {U : Type} (m : U → wtr_Domain 4) (q_B : U → B →ₐ[ℂ] ℂ)
    (k : ∀ w, (D.obj (m w)).A ⟶ F_B.A)
    (hk : ∀ w, FramedBaseChangeAlong (q_B w).toRingHom F_B (D.obj (m w)) (k w))
    (hact : ∀ w x, (D.w (m w)).act x ≫ k w = k w ≫ action_B.act x) :
    ∃ u : Pair n Theta B,
      u.1.val = F_B.toPolarisedAbelianScheme ∧
      ∀ w,
        (K.ptK ℂ (𝟙 _) (objPair D.obj D.thetaType D.w (m w))).1 =
            (coefficientSpecMap (q_B w)).left ≫ (K.ptK B (coefficientSpec B).hom u).1 ∧
          (Mo.pt ℂ (𝟙 _) (objPair D.obj D.thetaType D.w (m w)).1).1 =
            (coefficientSpecMap (q_B w)).left ≫ (Mo.pt B (coefficientSpec B).hom u.1).1 := by
  refine ⟨⟨⟨F_B.toPolarisedAbelianScheme, hThetaB⟩, action_B⟩, rfl, fun w ↦ ⟨?_, ?_⟩⟩
  · exact K.fine.pt_pullback B ℂ (q_B w).toRingHom (coefficientSpec B).hom (𝟙 _)
      (coefficientSpecMap_comp_hom (q_B w)) _ (objPair D.obj D.thetaType D.w (m w))
      ⟨k w, (hk w).polarized, hact w⟩
  · exact Mo.fine.pt_pullback B ℂ (q_B w).toRingHom (coefficientSpec B).hom (𝟙 _)
      (coefficientSpecMap_comp_hom (q_B w)) _ (objPair D.obj D.thetaType D.w (m w)).1
      (isPullback_of_framedBaseChangeAlong (hk w))

#print axioms g34_chartRank_transport_aux
#print axioms isPullback_of_framedBaseChangeAlong
#print axioms coefficientSpecMap_comp_hom
#print axioms g34_cTrim_affineClassifiers_aux

end HodgeLean.Foundations.Program.G34Native.G34CTrimAffineClassifiersProofs
