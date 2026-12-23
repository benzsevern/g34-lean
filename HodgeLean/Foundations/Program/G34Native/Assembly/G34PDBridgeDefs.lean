module

public import HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps
public import HodgeLean.Foundations.Program.G34Native.Assembly.Top
public import HodgeLean.Foundations.Program.G34Native.Assembly.TopBettiDefs
public import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberHodgeDimensions

/-! # P-d bridge: the G34 units and the H inputs as named propositions

Statements used by `G34PDBridge` (`Assembly/G34PDBridge.lean`):
- PD4 (`G34PD4LatticeHomeomorph`, `G34PD4LatticeCylinderMark`) and PD6 (`G34PD6FrameCoherent`);
- H-mod's continuous family form of `fibreIso`;
- the one added hypothesis `G34PDSlotRealization` (H-hilb / P-b slot families), with its data
  `G34PDSlotAmbient`;
- PD7 (`G34PD7CycleClassLocallyConstant`: row 47 from row 48 and the H values), which the bridge
  derives.

DEPARTS: paper compares no fibres, since its flat universal subschemes 𝒵_l ⊂ 𝒜 ×_ℳ T̃ lie over ℳ
itself (`lem:locus` l.359); here, because the base is `B` and not ℳ, PD7 needs H-mod's continuous
family form of `fibreIso`, the proposition `G34HModFamilyFibreIso` (a homeomorphism over `B`
between `B × ℝ¹⁶/ℤ¹⁶` and `B ×_{M(ℂ)} A(ℂ)` that carries the lattice marking), kept as the
premise `hHMod` inside `G34PD7CycleClassLocallyConstant`; its supply from H-mod is not.

Assembly instrument: the propositions are hypotheses of the bridge; nothing here asserts them.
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

/-- The real torus `ℝ¹⁶/ℤ¹⁶` of the lattice model of the G34 fibres. Source: Birkenhake–Lange,
Complex Abelian Varieties, 2nd ed. (2004), §1.1 (citation not checked against the text). -/
abbrev G34Torus : Type := Fin 16 → UnitAddCircle

/-- The Weil degree of every G34 fibre is `4`.
Source: `weil_member_hodge_dimensions`. -/
theorem weilDegree_eq (m : B) : f1_weilDegree ((F).univ m) = 4 :=
  (weil_member_hodge_dimensions ((F).univ m) ((F).member m).polarized).2.1

/-- `topBettiMark` read in degree `2 · 4`.
Source: `topBettiMark`, `HQ.castEquiv`, `weilDegree_eq`. -/
def mark8 (m : B) : HQ ((F).univ m).X (2 * 4) ≃ₗ[ℚ] topBettiL.fiber m :=
  (HQ.castEquiv ((F).univ m).X (congrArg (2 * ·) (weilDegree_eq m).symm)).trans (topBettiMark m)

/-- Recasting the degree of a slot class.
Source: `HQ.castEquiv`. -/
theorem castEquiv_slotClass (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] [IsNoetherian X.left] {d d' : ℕ} (h : d = d')
    (h' : 2 * d = 2 * d') (J : X.left.IdealSheafData) :
    HQ.castEquiv X h' (slotClass X d J) = slotClass X d' J := by
  subst h
  rfl

/-- `mark8` of a slot class is `topBettiMark` of the restricted Hilbert class.
Source: `castEquiv_slotClass`, `Top.restrictedHilbertClass`. -/
theorem mark8_slotClass (m : B) (J : ((F).univ m).X.left.IdealSheafData) :
    mark8 m (slotClass ((F).univ m).X 4 J) =
      topBettiMark m (Top.restrictedHilbertClass ((F).univ m).X (f1_weilDegree ((F).univ m)) J) := by
  rw [mark8, LinearEquiv.trans_apply,
    castEquiv_slotClass ((F).univ m).X (weilDegree_eq m).symm]
  rfl

/-- **PD4, first statement (`g34_latticeHomeomorph`).** Homeomorphisms `Θ m` of the complex points
of the G34 fibres with `ℝ¹⁶/ℤ¹⁶`, carrying the lattice marking: `Θ_m⁻¹ ∘ Θ_{m'}` is compatible in
degree one with the fixed dual local system. Source: Birkenhake–Lange, Complex Abelian Varieties,
2nd ed. (2004), §1.1 (citation not checked against the text). -/
def G34PD4LatticeHomeomorph : Prop :=
  ∃ Θ : ∀ m : B, ComplexPoint ((F).univ m).X ≃ₜ G34Torus,
    ∀ {m m' : B} (γ : Path.Homotopic.Quotient m m') (v : HQ ((F).univ m).X 1),
      topBettiDegreeOneMark m'
          (HodgeLean.Topology.RationalSheafComparison.sheafPullback
            (homeoHom ((Θ m').trans (Θ m).symm)) 1 v) =
        (FixedDual).transport γ (topBettiDegreeOneMark m v)

/-- **PD4, second statement (`g34_latticeCylinder_hmark`).** A continuous map
`f : X_{m'}(ℂ) ⟶ X_m(ℂ)` compatible in degree one with the fixed dual local system along `γ` is
compatible with the degree-`2 · 4` marking along `γ` (cup–wedge naturality on the sheaf side).
Source: `TopBetti.ingredients_periods`, `TopBetti.ingredients_transport`, `weilCupWedgeMarking`. -/
def G34PD4LatticeCylinderMark : Prop :=
  ∀ {m m' : B} (γ : Path.Homotopic.Quotient m m') (f : pts ((F).univ m').X ⟶ pts ((F).univ m).X),
    (∀ v : HQ ((F).univ m).X 1,
      topBettiDegreeOneMark m' (HodgeLean.Topology.RationalSheafComparison.sheafPullback f 1 v) =
        (FixedDual).transport γ (topBettiDegreeOneMark m v)) →
    ∀ v : HQ ((F).univ m).X (2 * 4),
      topBettiL.transport γ (mark8 m v) =
        mark8 m' (HodgeLean.Topology.RationalSheafComparison.sheafPullback f (2 * 4) v)

/-- **PD6 (`topBetti_frame_coherent`).** A frame of `topBettiL` given by transport to `origin`
along every path is coherent with transport.

`exists_transportFrame`. -/
def G34PD6FrameCoherent : Prop :=
  ∀ frame : ∀ m : B, topBettiL.fiber m ≃ₗ[ℚ] topBettiL.fiber origin,
    (∀ m (path : Path.Homotopic.Quotient m origin), frame m = topBettiL.transport path) →
    ∀ {m m' : B} (γ : Path.Homotopic.Quotient m m'),
      (topBettiL.transport γ).trans (frame m') = frame m

/-- The structure map of the total space `A` to `M`, on `Over.mk` objects.
Source: `RelativeAbelianScheme.total`. -/
abbrev totalProj (M : Over (Spec (CommRingCat.of ℂ))) (relativeA : RelativeAbelianScheme M.left) :
    Over.mk (relativeA.total.hom ≫ M.hom) ⟶ Over.mk M.hom :=
  Over.homMk relativeA.total.hom rfl

/-- The inclusion of the complex points of the fibre `A_σ` into those of `A`.
Source: `b1_complexFiberPointMap`. -/
def fibreIncl (M : Over (Spec (CommRingCat.of ℂ))) (relativeA : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (P : ComplexPoint (b1_complexFiber relativeA σ).total) :
    ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) :=
  Over.homMk (b1_complexFiberPointMap relativeA σ P).left
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ M.hom) (Over.w (b1_complexFiberPointMap relativeA σ P))).trans (Over.w σ)))

/-- **H-mod output required by P-d: continuous family form of `fibreIso`**. A homeomorphism over `B`
between `B × ℝ¹⁶/ℤ¹⁶` and `B ×_{M(ℂ)} A(ℂ)` whose fibre at `m` is `fibreIso m` on complex points
after a homeomorphism `θ m : ℝ¹⁶/ℤ¹⁶ ≃ₜ X_m(ℂ)`, and which carries the lattice marking:
`θ_m ∘ θ_{m'}⁻¹` is compatible in degree one with the fixed dual local system along every path.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.1 (citation not checked
against the text). -/
def G34HModFamilyFibreIso (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X) : Prop :=
  ∃ (θ : ∀ m : B, G34Torus ≃ₜ ComplexPoint ((F).univ m).X)
    (Ψ : B × G34Torus ≃ₜ {x : B × ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) //
      Point.map (totalProj M relativeA) x.2 = q x.1}),
    (∀ m x, (Ψ (m, x)).1 = (m, fibreIncl M relativeA (q m) (Point.map (fibreIso m).inv (θ m x)))) ∧
    ∀ {m m' : B} (γ : Path.Homotopic.Quotient m m') (v : HQ ((F).univ m).X 1),
      topBettiDegreeOneMark m'
          (HodgeLean.Topology.RationalSheafComparison.sheafPullback
            (homeoHom ((θ m').symm.trans (θ m))) 1 v) =
        (FixedDual).transport γ (topBettiDegreeOneMark m v)

/-- The slot ambient of one slot family `J` over `π : P → B`: a smooth `S` over `M`
(`g : S ⟶ M.left`), the ambient `Z = A ×_M S` with its projection to `S`, a closed `K ⊂ Z` flat
over `S` with image cycle of codimension `≥ 4`, a continuous `σ : P → S(ℂ)` over `q ∘ π`, and
isomorphisms `φ p : X_{π p} ≅ Z_{σ p}` over `ℂ` compatible with `fibreIso` such that `J p` is the
fibre ideal `K.comap (φ p ≫ fibre inclusion)`. The finiteness instances of `Z` are fields.
Hartshorne, Algebraic Geometry, III.9 (citation not checked against the text). -/
structure G34PDSlotAmbient (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    {P : Type} [TopologicalSpace P] (π : P → B)
    (J : ∀ p, ((F).univ (π p)).X.left.IdealSheafData) where
  /-- The smooth parameter scheme (the resolution `H̃_P`). -/
  S : Scheme.{0}
  /-- Its map to the moduli scheme. -/
  g : S ⟶ M.left
  [smoothBase : Smooth (g ≫ M.hom)]
  [noetherianTotal : IsNoetherian (pullback relativeA.total.hom g)]
  [smoothSnd : Smooth (pullback.snd relativeA.total.hom g)]
  [smoothTotal : Smooth (pullback.snd relativeA.total.hom g ≫ g ≫ M.hom)]
  [quasiCompactTotal : QuasiCompact (pullback.snd relativeA.total.hom g ≫ g ≫ M.hom)]
  [separatedTotal : IsSeparated (pullback.snd relativeA.total.hom g ≫ g ≫ M.hom)]
  /-- The flat closed subscheme (pulled back universal family). -/
  K : (pullback relativeA.total.hom g).IdealSheafData
  flat : Flat (K.subschemeι ≫ pullback.snd relativeA.total.hom g)
  codim : ∀ ξ ∈ (a3b3_imageCycle K.subschemeι inferInstance).support,
    ((4 : ℕ) : ℕ∞) ≤ Order.coheight ξ
  /-- The parameter map. -/
  σ : P → ComplexPoint (Over.mk (g ≫ M.hom))
  continuous_σ : Continuous σ
  σ_over : ∀ p, Point.map (Over.homMk g rfl : Over.mk (g ≫ M.hom) ⟶ Over.mk M.hom) (σ p) = q (π p)
  /-- The fibre identifications. -/
  φ : ∀ p, ((F).univ (π p)).X.left ≅ pullback (pullback.snd relativeA.total.hom g) (σ p).left
  φ_over : ∀ p, ((φ p).hom ≫ pullback.fst _ (σ p).left) ≫
    (pullback.snd relativeA.total.hom g ≫ g ≫ M.hom) = ((F).univ (π p)).X.hom
  φ_fibreIso : ∀ p, (φ p).hom ≫ pullback.fst _ (σ p).left ≫ pullback.fst relativeA.total.hom g =
    (fibreIso (π p)).inv.left ≫ pullback.fst relativeA.total.hom (q (π p)).left
  ideal : ∀ p, J p = K.comap ((φ p).hom ≫ pullback.fst _ (σ p).left)

/-- **The one added hypothesis: slot realization, supplied by H-hilb /
P-b.** Every slot family `p ↦ cycleIdeal i p j` is pulled back from a flat family over a
resolution of the relative Hilbert scheme (`G34PDSlotAmbient`). Without it `cycleIdeal` is free in
`g34_actual_theoremA_of_open''` and row 47 fails for a jumping slot
(`G34PDBridgeChecks.jumping_slot_not_locallyConstant`). -/
def G34PDSlotRealization (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    {cycleIndex : Type} {cycleSpace : cycleIndex → Type} [∀ i, TopologicalSpace (cycleSpace i)]
    (cycleProjection : ∀ i, cycleSpace i → B) (wordLength : cycleIndex → ℕ)
    (cycleIdeal : ∀ i (p : cycleSpace i), Fin (wordLength i) →
      ((F).univ (cycleProjection i p)).X.left.IdealSheafData) : Prop :=
  ∀ i (j : Fin (wordLength i)),
    Nonempty (G34PDSlotAmbient M relativeA q fibreIso (cycleProjection i)
      (fun p ↦ cycleIdeal i p j))

/-- Points of the ambient at the complex points of a fibre, through `fibreIso`.
Source: `Point.map`, `pullback.condition`. -/
theorem slot_point_eq (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    {P : Type} [TopologicalSpace P] (π : P → B) (J : ∀ p, ((F).univ (π p)).X.left.IdealSheafData)
    (A : G34PDSlotAmbient M relativeA q fibreIso π J) (p : P) (w : ComplexPoint ((F).univ (π p)).X) :
    Point.map (Over.homMk (pullback.fst relativeA.total.hom A.g)
        (pullbackFst_over relativeA.total.hom A.g M.hom) :
          Over.mk (pullback.snd relativeA.total.hom A.g ≫ A.g ≫ M.hom) ⟶
            Over.mk (relativeA.total.hom ≫ M.hom))
        (pointMap ((F).univ (π p)).X _ ((A.φ p).hom ≫ pullback.fst _ (A.σ p).left) (A.φ_over p) w) =
      fibreIncl M relativeA (q (π p)) (Point.map (fibreIso (π p)).inv w) ∧
    Point.map (Over.homMk (pullback.snd relativeA.total.hom A.g) rfl :
        Over.mk (pullback.snd relativeA.total.hom A.g ≫ A.g ≫ M.hom) ⟶ Over.mk (A.g ≫ M.hom))
        (pointMap ((F).univ (π p)).X _ ((A.φ p).hom ≫ pullback.fst _ (A.σ p).left) (A.φ_over p) w) =
      A.σ p := by
  constructor
  · apply Over.OverMorphism.ext
    change w.left ≫ ((A.φ p).hom ≫ pullback.fst _ (A.σ p).left) ≫
        pullback.fst relativeA.total.hom A.g =
      (w.left ≫ (fibreIso (π p)).inv.left) ≫ pullback.fst relativeA.total.hom (q (π p)).left
    simp only [Category.assoc]
    rw [A.φ_fibreIso p]
    exact (Category.assoc _ _ _).symm
  · apply Over.OverMorphism.ext
    have hw : w.left ≫ ((F).univ (π p)).X.hom = 𝟙 _ := by simpa using Over.w w
    have hσ : (A.σ p).left ≫ (A.g ≫ M.hom) = 𝟙 _ := by simpa using Over.w (A.σ p)
    have hsnd : (A.φ p).hom ≫ pullback.snd (pullback.snd relativeA.total.hom A.g) (A.σ p).left =
        ((F).univ (π p)).X.hom := by
      rw [← A.φ_over p, ← Category.comp_id (pullback.snd _ (A.σ p).left), ← hσ]
      simp only [Category.assoc]
      rw [← pullback.condition_assoc]
    change w.left ≫ ((A.φ p).hom ≫ pullback.fst _ (A.σ p).left) ≫
        pullback.snd relativeA.total.hom A.g = (A.σ p).left
    rw [Category.assoc, pullback.condition, ← Category.assoc (A.φ p).hom, hsnd,
      ← Category.assoc, hw, Category.id_comp]

/-- **PD7 (T4, `g34_cycleClass_locallyConstant`).** Row 47 at the common choice: for cycle data with row 48
(`hCycleClass`, verbatim from `g34_actual_theoremA_of_open''`), H-mod's family comparison and the slot realization,
every `cycleClass i` is locally constant. Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §6, proof of Lemma 6.1 (lem:locus),
second paragraph (TeX l.359; checked against source); binder text in `Assembly/TopOfOpen.lean`. -/
def G34PD7CycleClassLocallyConstant : Prop :=
  ∀ (M : Over (Spec (CommRingCat.of ℂ))) (relativeA : RelativeAbelianScheme M.left)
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
    (_hCycleHolomorphic : ∀ i,
      ContMDiff 𝓘(ℂ, Fin (cycleDim i) → ℂ) 𝓘(ℂ, E) ω (cycleProjection i))
    (_hHMod : G34HModFamilyFibreIso M relativeA q fibreIso)
    (_hSlot : G34PDSlotRealization M relativeA q fibreIso cycleProjection wordLength cycleIdeal)
    (_hCycleClass : ∀ (frame : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ]
        topBettiL.fiber origin),
      (∀ m (path : Path.Homotopic.Quotient m origin),
        frame m = (topBettiMark m).trans (topBettiL.transport path)) →
      ∀ i p, cycleClass i p = frame (cycleProjection i p)
        (∑ j : Fin (wordLength i),
          let A := (F).univ (cycleProjection i p)
          Top.restrictedHilbertClass A.X (f1_weilDegree A) (cycleIdeal i p j))),
    ∀ i, IsLocallyConstant (cycleClass i)


end G34PDBridge

end HodgeLean.Foundations.Program.G34Native
