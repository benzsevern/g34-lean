module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2GenericSliceParameters
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2FlatDimension

@[expose] public section

/-! # Reformulated bridge of A3-B4a: a dense locus of smooth points of top dimension

Let `f : X ⟶ Y` be injective on complex points and `e` a holomorphic chart of `Y(ℂ)` into
`ℂʳ × ℂᶜ` whose normal coordinate vanishes exactly on the image of `f`. Given a closed set `B` of
`X` containing no generic point, the image points over which `X` is, near the point, a smooth
scheme of relative dimension `r` mapped by an immersion that is an open embedding, avoiding `B`,
are dense in the image. Their complement has tangential coordinates in a null set: the images of
`B`, of the singular locus of `X_red` and of the smooth pieces of lower dimension, all of
dimension below `r` near the chart. Source: Hartshorne, *Algebraic Geometry*, Theorem I.5.3;
Grauert–Remmert, *Coherent Analytic Sheaves*, §5.4. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry IsLocalRing Topology TopologicalSpace

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A dense locus of smooth points of top dimension. -/
theorem a3b4g_good_locus_dense
    (X Y : Over (Spec (CommRingCat.of ℂ))) [IsNoetherian X.left]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (f : X ⟶ Y) (hf : Function.Injective (Point.map f)) {r c : ℕ}
    (e : OpenPartialHomeomorph (ComplexPoint Y) ((Fin r → ℂ) × (Fin c → ℂ)))
    (he : a3b4_IsHolChart Y.hom e)
    (hS : ∀ y ∈ e.source, y ∈ Set.range (Point.map f) ↔ (e y).2 = 0)
    (B : Set X.left) (hB : IsClosed B)
    (hBgen : ∀ x ∈ B, closure {x} ∉ irreducibleComponents X.left) :
    ∃ G : Set (ComplexPoint Y), G ⊆ e.source ∩ Set.range (Point.map f) ∧
      e.source ∩ Set.range (Point.map f) ⊆ closure G ∧
      ∀ y ∈ G, ∃ (P : Over (Spec (CommRingCat.of ℂ))) (_ : SmoothOfRelativeDimension r P.hom)
        (_ : LocallyOfFiniteType P.hom) (ψ : P ⟶ X) (_ : IsImmersion ψ.left)
        (_ : IsOpenEmbedding ψ.left.base) (xP : ComplexPoint P),
        Point.map f (Point.map ψ xP) = y ∧ (Point.map ψ xP).underlying ∉ B := by
  classical
  have hflat : ∀ x : ComplexPoint X, Point.map f x ∈ e.source → (e (Point.map f x)).2 = 0 :=
    fun x hx => (hS _ hx).mp ⟨x, rfl⟩
  obtain ⟨V, hV, hdim⟩ := a3b4g_flat_chart_region X Y f hf e he hflat
  let Xv := ComplexPoint.openScheme X V
  let ιV : Xv ⟶ X := ComplexPoint.openInclusion X V
  letI : NoetherianSpace Xv.left := V.ι.isOpenEmbedding.isInducing.noetherianSpace
  letI : LocallyOfFiniteType Xv.hom := inferInstanceAs (LocallyOfFiniteType (V.ι ≫ X.hom))
  letI : CompactSpace Xv.left := inferInstance
  letI : QuasiCompact Xv.hom := inferInstance
  letI : IsSeparated Xv.hom := inferInstanceAs (IsSeparated (V.ι ≫ X.hom))
  letI : IsLocallyNoetherian Xv.left := LocallyOfFiniteType.isLocallyNoetherian Xv.hom
  letI : IsNoetherian Xv.left := {}
  let S : Closeds Xv.left := ⊤
  have hdimS : topologicalKrullDim (reducedClosedSubscheme S) ≤ (r : ℕ) := by
    rw [a3b4a_gysin_reduced_closed_dimension_eq]
    exact (topologicalKrullDim_subspace_le _ _).trans hdim
  -- the exceptional closed set
  let Bv : Closeds Xv.left := ⟨V.ι ⁻¹' B, hB.preimage V.ι.continuous⟩
  have hBv : ∀ ξ ∈ genericPoints Xv.left, ξ ∉ Bv := by
    intro ξ hξ hξB
    exact hBgen _ hξB (a3b4g_genericPoint_of_open V ξ hξ)
  have hdimBv := a3b4a_gysin_boundary_dimension_lt_of_generic_avoidance Bv r hdim hBv
  let QB := Over.mk (reducedClosedSubschemeι Bv ≫ Xv.hom)
  let kB : QB ⟶ Xv := Over.homMk (reducedClosedSubschemeι Bv) rfl
  letI : NoetherianSpace QB.left :=
    (reducedClosedSubschemeι Bv).isClosedEmbedding.isInducing.noetherianSpace
  letI : LocallyOfFiniteType QB.hom :=
    inferInstanceAs (LocallyOfFiniteType (reducedClosedSubschemeι Bv ≫ Xv.hom))
  letI : QuasiCompact QB.hom := inferInstance
  letI : IsSeparated QB.hom := inferInstanceAs (IsSeparated (reducedClosedSubschemeι Bv ≫ Xv.hom))
  letI : IsLocallyNoetherian QB.left := LocallyOfFiniteType.isLocallyNoetherian QB.hom
  letI : IsNoetherian QB.left := {}
  letI : IsImmersion kB.left := inferInstanceAs (IsImmersion (reducedClosedSubschemeι Bv))
  let DB := (fun z => (e (Point.map (kB ≫ ιV ≫ f) z)).1) ''
    (Point.map (kB ≫ ιV ≫ f) ⁻¹' e.source)
  have hDB : MeasureTheory.volume DB = 0 :=
    a3b4a_gysin_algebraic_source_parameter_image_null QB Y (kB ≫ ιV ≫ f) r c hdimBv e he
  -- the singular remainder
  let R := reducedClosedSingularRemainder Xv.hom S
  have hdimR := a3b4a_gysin_support_remainder_dimension_lt Xv.hom S r hdimS
  let QR := Over.mk (reducedClosedSubschemeι R ≫ Xv.hom)
  let kR : QR ⟶ Xv := Over.homMk (reducedClosedSubschemeι R) rfl
  letI : NoetherianSpace QR.left :=
    (reducedClosedSubschemeι R).isClosedEmbedding.isInducing.noetherianSpace
  letI : LocallyOfFiniteType QR.hom :=
    inferInstanceAs (LocallyOfFiniteType (reducedClosedSubschemeι R ≫ Xv.hom))
  letI : QuasiCompact QR.hom := inferInstance
  letI : IsSeparated QR.hom := inferInstanceAs (IsSeparated (reducedClosedSubschemeι R ≫ Xv.hom))
  letI : IsLocallyNoetherian QR.left := LocallyOfFiniteType.isLocallyNoetherian QR.hom
  letI : IsNoetherian QR.left := {}
  letI : IsImmersion kR.left := inferInstanceAs (IsImmersion (reducedClosedSubschemeι R))
  let DR := (fun z => (e (Point.map (kR ≫ ιV ≫ f) z)).1) ''
    (Point.map (kR ≫ ιV ≫ f) ⁻¹' e.source)
  have hDR : MeasureTheory.volume DR = 0 :=
    a3b4a_gysin_algebraic_source_parameter_image_null QR Y (kR ≫ ιV ≫ f) r c hdimR e he
  -- the smooth piece
  let A := Over.mk (reducedClosedSmoothPieceι Xv.hom S ≫ Xv.hom)
  let fA : A ⟶ Xv := Over.homMk (reducedClosedSmoothPieceι Xv.hom S) rfl
  letI : NoetherianSpace (reducedClosedSubscheme S) :=
    (reducedClosedSubschemeι S).isClosedEmbedding.isInducing.noetherianSpace
  letI : NoetherianSpace A.left :=
    (reducedClosedStructureMap Xv.hom S).smoothLocus.ι.isOpenEmbedding.isInducing.noetherianSpace
  letI : Smooth A.hom :=
    inferInstanceAs (Smooth (reducedClosedSmoothPieceι Xv.hom S ≫ Xv.hom))
  letI : LocallyOfFiniteType A.hom :=
    inferInstanceAs (LocallyOfFiniteType (reducedClosedSmoothPieceι Xv.hom S ≫ Xv.hom))
  letI : CompactSpace A.left := inferInstance
  letI : QuasiCompact A.hom := inferInstance
  letI : IsSeparated A.hom :=
    inferInstanceAs (IsSeparated (reducedClosedSmoothPieceι Xv.hom S ≫ Xv.hom))
  letI : IsImmersion fA.left := inferInstanceAs (IsImmersion (reducedClosedSmoothPieceι Xv.hom S))
  have hAdim : topologicalKrullDim A.left < (r + 1 : ℕ) :=
    ((reducedClosedStructureMap Xv.hom S).smoothLocus.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
      hdimS).trans_lt (by exact_mod_cast Nat.lt_succ_self r)
  obtain ⟨UA, d, hUA, J, hcover⟩ := a3b4a_gysin_smooth_finite_affine_dimension_cover A (r + 1) hAdim
  have hred : IsOpenEmbedding (reducedClosedSubschemeι S).base := by
    have hsurj : Function.Surjective (reducedClosedSubschemeι S).base := by
      intro z
      have hz : z ∈ Set.range (reducedClosedSubschemeι S) := by
        rw [range_reducedClosedSubschemeι]
        trivial
      exact hz
    exact (isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(reducedClosedSubschemeι S).isClosedEmbedding.isEmbedding, hsurj⟩).isOpenEmbedding
  -- the low dimensional pieces
  have hpiece : ∀ x : A.left, ∃ N : Set (Fin r → ℂ), MeasureTheory.volume N = 0 ∧
      (d x ≠ r → ∀ xP : ComplexPoint (ComplexPoint.openScheme A (UA x)),
        Point.map (ComplexPoint.openInclusion A (UA x) ≫ fA ≫ ιV ≫ f) xP ∈ e.source →
        (e (Point.map (ComplexPoint.openInclusion A (UA x) ≫ fA ≫ ιV ≫ f) xP)).1 ∈ N) := by
    intro x
    let Pj := ComplexPoint.openScheme A (UA x)
    letI : IsAffine Pj.left := (hUA x).1
    letI : LocallyOfFiniteType Pj.hom := inferInstanceAs (LocallyOfFiniteType ((UA x).ι ≫ A.hom))
    letI : QuasiCompact Pj.hom := inferInstance
    letI : IsSeparated Pj.hom := inferInstance
    by_cases hd : d x = r
    · exact ⟨∅, MeasureTheory.measure_empty, fun h => absurd hd h⟩
    · letI : SmoothOfRelativeDimension (d x) Pj.hom := (hUA x).2.2.2
      have hlt : d x < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp (hUA x).2.2.1) hd
      exact ⟨_, a3b4a_gysin_smooth_source_parameter_image_null Pj Y (d x) r c
        (ComplexPoint.openInclusion A (UA x) ≫ fA ≫ ιV ≫ f) e he hlt,
        fun _ xP hxP => ⟨xP, hxP, rfl⟩⟩
  choose N hN hNprop using hpiece
  let D : Set (Fin r → ℂ) := DB ∪ DR ∪ ⋃ x ∈ J, N x
  have hD : MeasureTheory.volume D = 0 := by
    refine MeasureTheory.measure_union_null (MeasureTheory.measure_union_null hDB hDR) ?_
    exact (MeasureTheory.measure_biUnion_null_iff J.countable_toSet).mpr (fun x _ => hN x)
  let G : Set (ComplexPoint Y) :=
    {y | y ∈ e.source ∧ y ∈ Set.range (Point.map f) ∧ (e y).1 ∉ D}
  refine ⟨G, fun y hy => ⟨hy.1, hy.2.1⟩, ?_, ?_⟩
  · -- density
    rintro y ⟨hy, hyS⟩
    rw [mem_closure_iff]
    intro O hO hyO
    let O' : Set (Fin r → ℂ) := (fun u => (u, (0 : Fin c → ℂ))) ⁻¹' (e.target ∩ e.symm ⁻¹' O)
    have hO' : IsOpen O' :=
      (e.isOpen_inter_preimage_symm hO).preimage (continuous_id.prodMk continuous_const)
    have hey : e y = ((e y).1, 0) := Prod.ext rfl ((hS y hy).mp hyS)
    have hyO' : (e y).1 ∈ O' := by
      change ((e y).1, (0 : Fin c → ℂ)) ∈ e.target ∩ e.symm ⁻¹' O
      rw [← hey]
      exact ⟨e.map_source hy, by rw [Set.mem_preimage, e.left_inv hy]; exact hyO⟩
    have hpos : 0 < MeasureTheory.volume O' := hO'.measure_pos _ ⟨_, hyO'⟩
    have hnot : ¬ O' ⊆ D := fun hsub =>
      (MeasureTheory.measure_mono_null hsub hD ▸ hpos).ne' rfl
    obtain ⟨u, huO, huD⟩ := Set.not_subset.mp hnot
    obtain ⟨hut, huO⟩ := huO
    refine ⟨e.symm (u, 0), huO, e.map_target hut, ?_, ?_⟩
    · exact (hS _ (e.map_target hut)).mpr (by rw [e.right_inv hut])
    · rw [e.right_inv hut]
      exact huD
  · -- goodness
    rintro y ⟨hy, ⟨w, rfl⟩, hyD⟩
    have hwV : w.underlying ∈ V := hV w hy
    let wv := (ComplexPoint.openHomeomorph X V).symm ⟨w, hwV⟩
    have hwv : Point.map ιV wv = w :=
      congrArg Subtype.val ((ComplexPoint.openHomeomorph X V).apply_symm_apply ⟨w, hwV⟩)
    have hwvu : V.ι wv.underlying = w.underlying := by
      rw [← hwv]
      rfl
    have hnotB : w.underlying ∉ B := by
      intro hwB
      have hrange : wv ∈ Set.range (Point.map kB) := by
        rw [ComplexPoint.range_map_of_isImmersion_of_comm Xv QB kB]
        change wv.underlying ∈ Set.range (reducedClosedSubschemeι Bv)
        rw [range_reducedClosedSubschemeι]
        change V.ι wv.underlying ∈ B
        rw [hwvu]
        exact hwB
      obtain ⟨z, hz⟩ := hrange
      have hm : Point.map (kB ≫ ιV ≫ f) z = Point.map f w := by
        change Point.map f (Point.map ιV (Point.map kB z)) = _
        rw [hz, hwv]
      exact hyD (Or.inl (Or.inl ⟨z, by rw [Set.mem_preimage, hm]; exact hy, by
        change (e (Point.map (kB ≫ ιV ≫ f) z)).1 = _
        rw [hm]⟩))
    have hnotR : wv.underlying ∉ R := by
      intro hwR
      have hrange : wv ∈ Set.range (Point.map kR) := by
        rw [ComplexPoint.range_map_of_isImmersion_of_comm Xv QR kR]
        change wv.underlying ∈ Set.range (reducedClosedSubschemeι R)
        rw [range_reducedClosedSubschemeι]
        exact hwR
      obtain ⟨z, hz⟩ := hrange
      have hm : Point.map (kR ≫ ιV ≫ f) z = Point.map f w := by
        change Point.map f (Point.map ιV (Point.map kR z)) = _
        rw [hz, hwv]
      exact hyD (Or.inl (Or.inr ⟨z, by rw [Set.mem_preimage, hm]; exact hy, by
        change (e (Point.map (kR ≫ ιV ≫ f) z)).1 = _
        rw [hm]⟩))
    have hrangeA : wv ∈ Set.range (Point.map fA) := by
      rw [ComplexPoint.range_map_of_isImmersion_of_comm Xv A fA]
      change wv.underlying ∈ Set.range (reducedClosedSmoothPieceι Xv.hom S)
      rw [reducedClosedSmoothPiece_range]
      exact ⟨trivial, hnotR⟩
    obtain ⟨xA, hxA⟩ := hrangeA
    obtain ⟨x, hxJ, hxU⟩ := hcover xA.underlying
    let Pj := ComplexPoint.openScheme A (UA x)
    let xP := (ComplexPoint.openHomeomorph A (UA x)).symm ⟨xA, hxU⟩
    have hxP : Point.map (ComplexPoint.openInclusion A (UA x)) xP = xA :=
      congrArg Subtype.val ((ComplexPoint.openHomeomorph A (UA x)).apply_symm_apply ⟨xA, hxU⟩)
    let ψ : Pj ⟶ X := ComplexPoint.openInclusion A (UA x) ≫ fA ≫ ιV
    have hψw : Point.map ψ xP = w := by
      change Point.map ιV (Point.map fA (Point.map (ComplexPoint.openInclusion A (UA x)) xP)) = w
      rw [hxP, hxA, hwv]
    have hdx : d x = r := by
      by_contra hne
      apply hyD
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxJ, ?_⟩)
      have h := hNprop x hne xP (by
        change Point.map f (Point.map ψ xP) ∈ e.source
        rw [hψw]
        exact hy)
      change (e (Point.map f (Point.map ψ xP))).1 ∈ N x at h
      rwa [hψw] at h
    letI : IsAffine Pj.left := (hUA x).1
    letI : LocallyOfFiniteType Pj.hom := inferInstanceAs (LocallyOfFiniteType ((UA x).ι ≫ A.hom))
    letI : SmoothOfRelativeDimension r Pj.hom := hdx ▸ (hUA x).2.2.2
    letI : IsImmersion ψ.left :=
      inferInstanceAs (IsImmersion ((UA x).ι ≫ reducedClosedSmoothPieceι Xv.hom S ≫ V.ι))
    have hψ : IsOpenEmbedding ψ.left.base :=
      V.ι.isOpenEmbedding.comp (hred.comp
        ((reducedClosedStructureMap Xv.hom S).smoothLocus.ι.isOpenEmbedding.comp
          (UA x).ι.isOpenEmbedding))
    refine ⟨Pj, inferInstance, inferInstance, ψ, inferInstance, hψ, xP, by rw [hψw], ?_⟩
    rw [hψw]
    exact hnotB

end HodgeLean.Adapters
