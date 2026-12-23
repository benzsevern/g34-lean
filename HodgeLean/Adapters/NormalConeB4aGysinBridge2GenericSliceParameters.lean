module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2PieceGeneration
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2GoodOpen
public import HodgeLean.Adapters.NormalConeB4aGysinAlgebraicProjectionNull
public import HodgeLean.Adapters.NormalConeB4aGysinBoundaryDimension
public import HodgeLean.Adapters.NormalConeB4aGysinSupportRemainderDimension
public import HodgeLean.Adapters.NormalConeB4aGysinReducedClosedDimension
public import HodgeLean.Adapters.NormalConeB4aGysinSmoothFiniteCover
public import HodgeLean.Adapters.NormalConeB4aGysinSmoothProjectionNull
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open

@[expose] public section

/-! # Reformulated bridge of A3-B4a: generic slice parameters on a closed subscheme

For a closed subscheme `K ⊆ Z`, a holomorphic chart `Φ` of `Z(ℂ)` whose first coordinates are
regular functions `g`, and an open `V ⊆ K` of dimension at most `n` containing every point of `K`
over the chart, there is a null set of parameters outside which every point `w` of `K` over the
chart avoids a given closed set with no generic point, has `dim 𝒪_{K,w} = n`, and `g − a`
generates the maximal ideal of `𝒪_{K,w}` modulo the nilradical.
Source: Grauert–Remmert, *Coherent Analytic Sheaves*, §5.4; Sard's theorem; Serre, *GAGA*, §2. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry IsLocalRing Topology TopologicalSpace

/-- A point of a scheme maximal for the specialization order is the generic point of an
irreducible component. -/
theorem a3b4g_mem_genericPoints_of_isMax {K : Scheme.{0}} (x : K) (hx : IsMax x) :
    x ∈ genericPoints K := by
  refine ⟨isIrreducible_singleton.closure, fun C hC hsub => ?_⟩
  have hgen := hC.closure.isGenericPoint_genericPoint_closure
  rw [closure_closure] at hgen
  have hxC : x ∈ closure ({hC.closure.genericPoint} : Set K) := by
    rw [hgen.def]
    exact subset_closure (hsub (subset_closure rfl))
  have hle : x ≤ hC.closure.genericPoint := by
    rw [Scheme.le_iff_specializes]
    exact specializes_iff_mem_closure.mpr hxC
  have hge := hx hle
  rw [Scheme.le_iff_specializes] at hge
  intro z hz
  have hzc : z ∈ closure ({hC.closure.genericPoint} : Set K) := by
    rw [hgen.def]
    exact subset_closure hz
  exact (specializes_iff_closure_subset.mp hge) hzc

/-- Generic points of an open subscheme are generic points of the scheme. -/
theorem a3b4g_genericPoint_of_open {K : Scheme.{0}} (V : K.Opens) (ξ : V.toScheme)
    (hξ : ξ ∈ genericPoints V.toScheme) : V.ι ξ ∈ genericPoints K := by
  apply a3b4g_mem_genericPoints_of_isMax
  have hmax := a3b4g_isMax_of_mem_genericPoints ξ hξ
  intro y hy
  rw [Scheme.le_iff_specializes] at hy ⊢
  have hyV : y ∈ V := hy.mem_open V.2 ξ.2
  have hy' : (⟨y, hyV⟩ : V.toScheme) ⤳ ξ :=
    V.ι.isOpenEmbedding.isInducing.specializes_iff.mp
      (show V.ι (⟨y, hyV⟩ : V.toScheme) ⤳ V.ι ξ from hy)
  have hge := hmax (show ξ ≤ (⟨y, hyV⟩ : V.toScheme) from hy')
  exact (show ξ ⤳ (⟨y, hyV⟩ : V.toScheme) from hge).map V.ι.continuous

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Generic slice parameters on a closed subscheme over a chart region of dimension at most `n`.
Source: Grauert–Remmert, *Coherent Analytic Sheaves*, §5.4; Sard's theorem; Serre, *GAGA*, §2. -/
theorem a3b4g_generic_slice_parameters
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) {n c : ℕ}
    (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin n → ℂ) × (Fin c → ℂ)))
    (hΦ : a3b4_IsHolChart q Φ) (U : Z.Opens) (g : Fin n → Γ(Z, U))
    (hΦU : Φ.source ⊆ Point.overOpen (X := Over.mk q) U)
    (hΦg : ∀ z ∈ Φ.source, ∀ j, (Φ z).1 j = Point.evaluate (X := Over.mk q) U (g j) z)
    (V : K.Opens) (hdim : topologicalKrullDim V.toScheme ≤ (n : ℕ))
    (hV : ∀ w : ComplexPoint (Over.mk (i ≫ q)),
      Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ Over.mk q) w ∈ Φ.source →
        w.underlying ∈ V)
    (B : Set K) (hB : IsClosed B) (hBgen : ∀ x ∈ B, closure {x} ∉ irreducibleComponents K) :
    ∃ N : Set (Fin n → ℂ), MeasureTheory.volume N = 0 ∧
      ∀ w : ComplexPoint (Over.mk (i ≫ q)),
        Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ Over.mk q) w ∈ Φ.source →
        (Φ (Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ Over.mk q) w)).1 ∉ N →
        w.underlying ∉ B ∧ ringKrullDim (K.presheaf.stalk w.underlying) = n ∧
        ∀ hw : i.base w.underlying ∈ U,
          a3b4g_sliceIdeal q i U g
            (Φ (Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ Over.mk q) w)).1
            w.underlying hw ⊔ nilradical (K.presheaf.stalk w.underlying) =
          maximalIdeal (K.presheaf.stalk w.underlying) := by
  classical
  haveI : IsClosedImmersion i := hi
  letI : LocallyOfFiniteType (Over.mk q).hom := ‹LocallyOfFiniteType q›
  letI : QuasiCompact (Over.mk q).hom := ‹QuasiCompact q›
  letI : IsSeparated (Over.mk q).hom := ‹IsSeparated q›
  haveI : IsLocallyNoetherian K := LocallyOfFiniteType.isLocallyNoetherian i
  haveI : CompactSpace K := (quasiCompact_iff_compactSpace i).1 inferInstance
  haveI : IsNoetherian K := {}
  let X : Over (Spec (CommRingCat.of ℂ)) := Over.mk (i ≫ q)
  letI : LocallyOfFiniteType X.hom := inferInstanceAs (LocallyOfFiniteType (i ≫ q))
  letI : QuasiCompact X.hom := inferInstanceAs (QuasiCompact (i ≫ q))
  letI : IsSeparated X.hom := inferInstanceAs (IsSeparated (i ≫ q))
  let φ : X ⟶ Over.mk q := Over.homMk i rfl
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
  have hdimS : topologicalKrullDim (reducedClosedSubscheme S) ≤ (n : ℕ) := by
    rw [a3b4a_gysin_reduced_closed_dimension_eq]
    exact (topologicalKrullDim_subspace_le _ _).trans hdim
  -- the exceptional closed set
  let Bv : Closeds Xv.left := ⟨V.ι ⁻¹' B, hB.preimage V.ι.continuous⟩
  have hBv : ∀ ξ ∈ genericPoints Xv.left, ξ ∉ Bv := by
    intro ξ hξ hξB
    exact hBgen _ hξB (a3b4g_genericPoint_of_open V ξ hξ)
  have hdimBv := a3b4a_gysin_boundary_dimension_lt_of_generic_avoidance Bv n hdim hBv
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
  let DB := (fun r => (Φ (Point.map (kB ≫ ιV ≫ φ) r)).1) ''
    (Point.map (kB ≫ ιV ≫ φ) ⁻¹' Φ.source)
  have hDB : MeasureTheory.volume DB = 0 :=
    a3b4a_gysin_algebraic_source_parameter_image_null QB (Over.mk q) (kB ≫ ιV ≫ φ) n c
      hdimBv Φ hΦ
  -- the singular remainder
  let R := reducedClosedSingularRemainder Xv.hom S
  have hdimR := a3b4a_gysin_support_remainder_dimension_lt Xv.hom S n hdimS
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
  let DR := (fun r => (Φ (Point.map (kR ≫ ιV ≫ φ) r)).1) ''
    (Point.map (kR ≫ ιV ≫ φ) ⁻¹' Φ.source)
  have hDR : MeasureTheory.volume DR = 0 :=
    a3b4a_gysin_algebraic_source_parameter_image_null QR (Over.mk q) (kR ≫ ιV ≫ φ) n c
      hdimR Φ hΦ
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
  have hAdim : topologicalKrullDim A.left < (n + 1 : ℕ) :=
    ((reducedClosedStructureMap Xv.hom S).smoothLocus.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
      hdimS).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  obtain ⟨UA, d, hUA, J, hcover⟩ := a3b4a_gysin_smooth_finite_affine_dimension_cover A (n + 1) hAdim
  have hred : IsOpenEmbedding (reducedClosedSubschemeι S).base := by
    have hsurj : Function.Surjective (reducedClosedSubschemeι S).base := by
      intro z
      have hz : z ∈ Set.range (reducedClosedSubschemeι S) := by
        rw [range_reducedClosedSubschemeι]
        trivial
      exact hz
    exact (isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(reducedClosedSubschemeι S).isClosedEmbedding.isEmbedding, hsurj⟩).isOpenEmbedding
  have hpiece : ∀ x : A.left, ∃ N : Set (Fin n → ℂ), MeasureTheory.volume N = 0 ∧
      ∀ xP : ComplexPoint (ComplexPoint.openScheme A (UA x)),
        Point.map φ (Point.map (ComplexPoint.openInclusion A (UA x) ≫ fA ≫ ιV) xP) ∈ Φ.source →
        (Φ (Point.map φ (Point.map (ComplexPoint.openInclusion A (UA x) ≫ fA ≫ ιV) xP))).1 ∉ N →
        ringKrullDim (K.presheaf.stalk
          (Point.map (ComplexPoint.openInclusion A (UA x) ≫ fA ≫ ιV) xP).underlying) = n ∧
        ∀ hw : i.base (Point.map (ComplexPoint.openInclusion A (UA x) ≫ fA ≫ ιV) xP).underlying ∈ U,
          a3b4g_sliceIdeal q i U g
            (Φ (Point.map φ (Point.map (ComplexPoint.openInclusion A (UA x) ≫ fA ≫ ιV) xP))).1
            (Point.map (ComplexPoint.openInclusion A (UA x) ≫ fA ≫ ιV) xP).underlying hw ⊔
            nilradical (K.presheaf.stalk
              (Point.map (ComplexPoint.openInclusion A (UA x) ≫ fA ≫ ιV) xP).underlying) =
          maximalIdeal (K.presheaf.stalk
            (Point.map (ComplexPoint.openInclusion A (UA x) ≫ fA ≫ ιV) xP).underlying) := by
    intro x
    let Pj := ComplexPoint.openScheme A (UA x)
    letI : IsAffine Pj.left := (hUA x).1
    letI : LocallyOfFiniteType Pj.hom := inferInstanceAs (LocallyOfFiniteType ((UA x).ι ≫ A.hom))
    letI : QuasiCompact Pj.hom := inferInstance
    letI : IsSeparated Pj.hom := inferInstance
    let ψ : Pj ⟶ X := ComplexPoint.openInclusion A (UA x) ≫ fA ≫ ιV
    by_cases hd : d x = n
    · letI : SmoothOfRelativeDimension n Pj.hom := hd ▸ (hUA x).2.2.2
      letI : IsImmersion ψ.left :=
        inferInstanceAs (IsImmersion ((UA x).ι ≫ reducedClosedSmoothPieceι Xv.hom S ≫ V.ι))
      have hψ : IsOpenEmbedding ψ.left.base :=
        V.ι.isOpenEmbedding.comp (hred.comp
          ((reducedClosedStructureMap Xv.hom S).smoothLocus.ι.isOpenEmbedding.comp
            (UA x).ι.isOpenEmbedding))
      exact a3b4g_piece_generic_slice i Pj ψ hψ Φ hΦ U g hΦU hΦg
    · letI : SmoothOfRelativeDimension (d x) Pj.hom := (hUA x).2.2.2
      have hlt : d x < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (hUA x).2.2.1) hd
      refine ⟨_, a3b4a_gysin_smooth_source_parameter_image_null Pj (Over.mk q) (d x) n c
        (ψ ≫ φ) Φ hΦ hlt, fun xP hxP hnot => absurd ⟨xP, hxP, rfl⟩ hnot⟩
  choose N hN hNprop using hpiece
  refine ⟨DB ∪ DR ∪ ⋃ x ∈ J, N x, ?_, ?_⟩
  · refine MeasureTheory.measure_union_null (MeasureTheory.measure_union_null hDB hDR) ?_
    exact (MeasureTheory.measure_biUnion_null_iff J.countable_toSet).mpr (fun x _ => hN x)
  intro w hw ha
  have hwV : w.underlying ∈ V := hV w hw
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
    obtain ⟨r, hr⟩ := hrange
    have hm : Point.map (kB ≫ ιV ≫ φ) r = Point.map φ w := by
      change Point.map φ (Point.map ιV (Point.map kB r)) = _
      rw [hr, hwv]
    exact ha (Or.inl (Or.inl ⟨r, by rw [Set.mem_preimage, hm]; exact hw, by
      change (Φ (Point.map (kB ≫ ιV ≫ φ) r)).1 = _
      rw [hm]⟩))
  have hnotR : wv.underlying ∉ R := by
    intro hwR
    have hrange : wv ∈ Set.range (Point.map kR) := by
      rw [ComplexPoint.range_map_of_isImmersion_of_comm Xv QR kR]
      change wv.underlying ∈ Set.range (reducedClosedSubschemeι R)
      rw [range_reducedClosedSubschemeι]
      exact hwR
    obtain ⟨r, hr⟩ := hrange
    have hm : Point.map (kR ≫ ιV ≫ φ) r = Point.map φ w := by
      change Point.map φ (Point.map ιV (Point.map kR r)) = _
      rw [hr, hwv]
    exact ha (Or.inl (Or.inr ⟨r, by rw [Set.mem_preimage, hm]; exact hw, by
      change (Φ (Point.map (kR ≫ ιV ≫ φ) r)).1 = _
      rw [hm]⟩))
  have hrangeA : wv ∈ Set.range (Point.map fA) := by
    rw [ComplexPoint.range_map_of_isImmersion_of_comm Xv A fA]
    change wv.underlying ∈ Set.range (reducedClosedSmoothPieceι Xv.hom S)
    rw [reducedClosedSmoothPiece_range]
    exact ⟨trivial, hnotR⟩
  obtain ⟨xA, hxA⟩ := hrangeA
  obtain ⟨x, hxJ, hxU⟩ := hcover xA.underlying
  let xP := (ComplexPoint.openHomeomorph A (UA x)).symm ⟨xA, hxU⟩
  have hxP : Point.map (ComplexPoint.openInclusion A (UA x)) xP = xA :=
    congrArg Subtype.val ((ComplexPoint.openHomeomorph A (UA x)).apply_symm_apply ⟨xA, hxU⟩)
  have hψw : Point.map (ComplexPoint.openInclusion A (UA x) ≫ fA ≫ ιV) xP = w := by
    change Point.map ιV (Point.map fA (Point.map (ComplexPoint.openInclusion A (UA x)) xP)) = w
    rw [hxP, hxA, hwv]
  have haN : (Φ (Point.map φ w)).1 ∉ N x := fun h =>
    ha (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxJ, h⟩))
  rw [← hψw] at hw haN ⊢
  rw [← hψw] at hnotB
  obtain ⟨hdimw, hslice⟩ := hNprop x xP hw haN
  exact ⟨hnotB, hdimw, hslice⟩

end HodgeLean.Adapters
