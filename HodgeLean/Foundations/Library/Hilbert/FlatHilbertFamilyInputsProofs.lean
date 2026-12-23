module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianHilbertLocusDefs
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatPolynomialLocus
public import HodgeLean.Foundations.Library.Hilbert.NoetherianApproximation
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective
import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd

/-! # Proofs for two general inputs on flat Hilbert families (H-hilb unit U5)

Standard sources Hartshorne III Thm 9.9 (the Hilbert polynomial is locally constant in a
flat projective family) and EGA IV₃ §8 and §11.2 (Noetherian approximation of finitely presented
flat families), neither citation checked against the text.

One proof: constancy of the geometric Hilbert polynomial of a flat finitely presented
family in `ℙⁿ` over a connected base. (Noetherian approximation of a flat family with fixed Hilbert
polynomial over an affine base is derived from it in `FlatHilbertFamilyInputs`.)

The body is derived from the polynomial locus over affine locally Noetherian bases
(`projectiveFlattening_flatPolynomialLocus`) and the Noetherian approximation
`embeddedFlat_noetherianApproximation`: on an affine open of the base the family is pulled back
from an affine locally Noetherian base, where the locus with polynomial `P` is open and closed, so
the set of points all of whose geometric fibres have polynomial `P` is open and closed in the
connected base; it contains the image of the given test scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace FlatHilbertFamilyInputsProofs

open HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatPolynomialLocusProofs
  (exists_geometricPoint_over fibreSectionsMatch_comap)

/-- A geometric point of `T` whose closed point lands in an open `W` factors through `W`, onto the
given point of `W`. -/
theorem geometricPoint_lift_open {T : Over (Spec ↧ℂ)} (W : T.left.Opens)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ} (u : Over.mk s ⟶ T)
    (w : W.toScheme) (hu : u.left (IsLocalRing.closedPoint K) = W.ι w) :
    ∃ uW : Over.mk s ⟶ Over.mk (W.ι ≫ T.hom),
      uW ≫ (Over.homMk W.ι rfl : Over.mk (W.ι ≫ T.hom) ⟶ T) = u ∧
        ∀ z, uW.left z = w := by
  have hr : Set.range u.left ⊆ Set.range W.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim (α := Spec (CommRingCat.of K)) z (IsLocalRing.closedPoint K), hu]
    exact ⟨w, rfl⟩
  refine ⟨Over.homMk (IsOpenImmersion.lift W.ι u.left hr) ?_, ?_, fun z => ?_⟩
  · change IsOpenImmersion.lift W.ι u.left hr ≫ W.ι ≫ T.hom = s
    rw [IsOpenImmersion.lift_fac_assoc]
    exact Over.w u
  · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac W.ι u.left hr)
  · apply W.ι.isOpenEmbedding.injective
    have hz : (IsOpenImmersion.lift W.ι u.left hr ≫ W.ι) z = u.left z := by
      rw [IsOpenImmersion.lift_fac]
    have hpt : u.left z = W.ι w := by
      rw [Subsingleton.elim (α := Spec (CommRingCat.of K)) z (IsLocalRing.closedPoint K)]
      exact hu
    exact hz.trans hpt

#print axioms geometricPoint_lift_open

/-- Fibre tests through a model: if the family over `TW` is pulled back from `I0` along `g` and
from `J` along `ιW`, then a fibre test of `I0` along `uW ≫ g` is the fibre test of `J` along the
composite point. -/
theorem fibreSectionsMatch_model {n : ℕ} {P : Polynomial ℚ} {T TW S0 : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (I0 : (Product (degreeProjectiveSpace n) S0).IdealSheafData)
    (ιW : TW ⟶ T) (g : TW ⟶ S0)
    (hI0J : I0.comap (productMap (degreeProjectiveSpace n) g) =
      J.comap (productMap (degreeProjectiveSpace n) ιW))
    {K : Type} [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ}
    (uW : Over.mk s ⟶ TW) (u : Over.mk s ⟶ T) (huW : uW ≫ ιW = u)
    (K'' : Type) [Field K''] {s'' : Spec (CommRingCat.of K'') ⟶ Spec ↧ℂ}
    (u'' : Over.mk s'' ⟶ Over.mk s) :
    projectiveFibreSectionsMatch n (I0.comap (productMap (degreeProjectiveSpace n) (uW ≫ g)))
        K'' u'' P ↔
      projectiveFibreSectionsMatch n J K'' (u'' ≫ u) P := by
  rw [fibreSectionsMatch_comap, ← Category.assoc, ← fibreSectionsMatch_comap I0 g, hI0J,
    fibreSectionsMatch_comap J ιW, Category.assoc, huW]

#print axioms fibreSectionsMatch_model

/-- Proof of `hasGeometricHilbertPolynomial_of_connected`. -/
theorem hasGeometricHilbertPolynomial_of_connected_aux (n : ℕ) (P : Polynomial ℚ)
    (T : Over (Spec ↧ℂ)) [ConnectedSpace T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom))
    (hfp : LocallyOfFinitePresentation
      (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom))
    (T' : Over (Spec ↧ℂ)) [Nonempty T'.left] (t : T' ⟶ T)
    (h' : HasGeometricHilbertPolynomial (degreeProjectiveSpace n) T' (projectiveDegreeTwist n) P
      (J.comap (productMap (degreeProjectiveSpace n) t))) :
    HasGeometricHilbertPolynomial (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J := by
  classical
  let X := degreeProjectiveSpace n
  -- `E`: the points all of whose geometric fibres pass the test.
  let E : Set T.left := {y | ∀ (K : Type) [Field K] [IsAlgClosed K]
    (s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ) (u : Over.mk s ⟶ T),
      u.left (IsLocalRing.closedPoint K) = y → projectiveFibreSectionsMatch n J K u P}
  -- `C y`: some geometric point over `y` passes the test after every further geometric point.
  let C : T.left → Prop := fun y => ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K)
    (s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ) (u : Over.mk s ⟶ T),
      u.left (IsLocalRing.closedPoint K) = y ∧
        ∀ (K'' : Type) [Field K''] [IsAlgClosed K''] (s'' : Spec (CommRingCat.of K'') ⟶ Spec ↧ℂ)
          (u'' : Over.mk s'' ⟶ Over.mk s), projectiveFibreSectionsMatch n J K'' (u'' ≫ u) P
  have hEC : ∀ y ∈ E, C y := by
    intro y hy
    obtain ⟨K, _, _, s, u, hu⟩ := exists_geometricPoint_over T y
    refine ⟨K, inferInstance, inferInstance, s, u, hu, ?_⟩
    intro K'' _ _ s'' u''
    refine hy K'' s'' (u'' ≫ u) ?_
    show u.left (u''.left (IsLocalRing.closedPoint K'')) = y
    rw [Subsingleton.elim (α := Spec (CommRingCat.of K)) (u''.left (IsLocalRing.closedPoint K''))
        (IsLocalRing.closedPoint K)]
    exact hu
  -- Local models over affine opens of the base.
  have hloc : ∀ x : T.left, ∃ O : Set T.left, IsOpen O ∧ x ∈ O ∧
      ((∀ y ∈ O, y ∈ E) ∨ (∀ y ∈ O, ¬ C y)) := by
    intro x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
      T.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let W : T.left.Opens := W
    let TW : Over (Spec ↧ℂ) := Over.mk (W.ι ≫ T.hom)
    haveI : IsAffine TW.left := (hW : IsAffineOpen W)
    let ιW : TW ⟶ T := Over.homMk W.ι rfl
    let JW := J.comap (productMap X ιW)
    have sq := HodgeLean.Foundations.Curves.Picard.Families.ideal_parameter_square X ιW J
    have hflatW := MorphismProperty.of_isPullback (P := @Flat) sq hflat
    have hfpW := MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq hfp
    haveI : IsProjective X.hom :=
      HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
    haveI : IsProjective (pullback.snd X.hom TW.hom) :=
      HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
    haveI : IsProper (pullback.snd X.hom TW.hom) := IsProjective.isProper
    obtain ⟨S0, aS, nS, g, I0, hI0flat, -, hI0J⟩ :=
      embeddedFlat_noetherianApproximation n TW JW hflatW hfpW
        (inferInstanceAs (QuasiCompact (JW.subschemeι ≫ pullback.snd X.hom TW.hom)))
        (inferInstanceAs (QuasiSeparated (JW.subschemeι ≫ pullback.snd X.hom TW.hom)))
    haveI := aS
    haveI := nS
    obtain ⟨U0, -, hU0c, hU0⟩ := projectiveFlattening_flatPolynomialLocus n P S0 I0 hI0flat
    have hxr : x ∈ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      exact hxW
    obtain ⟨w, hw⟩ := hxr
    by_cases hgw : g.left w ∈ (U0 : Set S0.left)
    · refine ⟨W.ι '' (g.left ⁻¹' (U0 : Set S0.left)),
        W.ι.isOpenEmbedding.isOpenMap _ (U0.isOpen.preimage g.left.continuous),
        ⟨w, hgw, hw⟩, Or.inl ?_⟩
      rintro _ ⟨w', hw', rfl⟩ K _ _ s u hu
      obtain ⟨uW, huW, hval⟩ := geometricPoint_lift_open W K u w' hu
      have hH := (hU0 (Over.mk s) (uW ≫ g)).mpr (by
        rintro _ ⟨z, rfl⟩
        show g.left (uW.left z) ∈ (U0 : Set S0.left)
        rw [hval]
        exact hw')
      have hm := (fibreSectionsMatch_model J I0 ιW g hI0J uW u huW K (𝟙 _)).mp (hH K s (𝟙 _))
      rwa [Category.id_comp] at hm
    · refine ⟨W.ι '' (g.left ⁻¹' (U0 : Set S0.left)ᶜ),
        W.ι.isOpenEmbedding.isOpenMap _ (hU0c.isOpen_compl.preimage g.left.continuous),
        ⟨w, hgw, hw⟩, Or.inr ?_⟩
      rintro _ ⟨w', hw', rfl⟩ ⟨K, _, _, s, u, hu, hall⟩
      obtain ⟨uW, huW, hval⟩ := geometricPoint_lift_open W K u w' hu
      have hH : HasGeometricHilbertPolynomial X (Over.mk s) (projectiveDegreeTwist n) P
          (I0.comap (productMap X (uW ≫ g))) := by
        intro K'' _ _ s'' u''
        exact (fibreSectionsMatch_model J I0 ιW g hI0J uW u huW K'' u'').mpr (hall K'' s'' u'')
      have hpt : g.left (uW.left (IsLocalRing.closedPoint K)) ∈ (U0 : Set S0.left) :=
        (hU0 (Over.mk s) (uW ≫ g)).mp hH ⟨IsLocalRing.closedPoint K, rfl⟩
      exact hw' ((congrArg (fun a => g.left a ∈ (U0 : Set S0.left)) (hval _)).mp hpt)
  have hEopen : IsOpen E := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨O, hO, hxO, h1 | h2⟩ := hloc x
    · exact ⟨O, h1, hO, hxO⟩
    · exact absurd (hEC x hx) (h2 x hxO)
  have hEclosed : IsClosed E := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨O, hO, hxO, h1 | h2⟩ := hloc x
    · exact absurd (h1 x hxO) hx
    · refine ⟨O, ?_, hO, hxO⟩
      intro y hy hyE
      exact h2 y hy (hEC y hyE)
  -- The image of a point of the nonempty test scheme lies in `E`.
  obtain ⟨y'⟩ := (inferInstance : Nonempty T'.left)
  have hC : C (t.left y') := by
    obtain ⟨K, _, _, s, v, hv⟩ := exists_geometricPoint_over T' y'
    refine ⟨K, inferInstance, inferInstance, s, v ≫ t, ?_, ?_⟩
    · show t.left (v.left (IsLocalRing.closedPoint K)) = t.left y'
      rw [hv]
    · intro K'' _ _ s'' u''
      rw [← Category.assoc]
      exact (fibreSectionsMatch_comap J t K'' (u'' ≫ v)).mp (h' K'' s'' (u'' ≫ v))
  have hx0 : t.left y' ∈ E := by
    obtain ⟨O, -, hxO, h1 | h2⟩ := hloc (t.left y')
    · exact h1 _ hxO
    · exact absurd hC (h2 _ hxO)
  have hE : E = Set.univ := by
    rcases isClopen_iff.mp ⟨hEclosed, hEopen⟩ with h | h
    · exact absurd hx0 (by rw [h]; exact Set.notMem_empty _)
    · exact h
  intro K _ _ s u
  have hu : u.left (IsLocalRing.closedPoint K) ∈ E := by
    rw [hE]
    exact Set.mem_univ _
  exact hu K s u rfl

#print axioms hasGeometricHilbertPolynomial_of_connected_aux

end FlatHilbertFamilyInputsProofs

end HodgeLean.Foundations.Library.Hilbert
