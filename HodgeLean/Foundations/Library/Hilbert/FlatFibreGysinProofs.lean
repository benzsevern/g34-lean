module

public import HodgeLean.Foundations.Library.Hilbert.FlatFibreGysinDefs
public import HodgeLean.Foundations.Library.AlgebraicGeometry.ComplexTopology.Basis
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bImage
public import HodgeLean.Adapters.NormalConeB4aClassOpenHolomorphic

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Library.Hilbert
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular HodgeLean.Adapters
open HodgeLean.Foundations.Analytic Topology

set_option maxHeartbeats 400000

theorem f4_openImmersion_isHolFun_aux {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    [IsNoetherian Z] [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q] (U : Z.Opens)
    (W : Set (ComplexPoint (Over.mk q))) (hWo : IsOpen W)
    (hW : W ⊆ Set.range (a3b4_anMap (q' := q) U.ι rfl)) (g : W → ℂ) :
    haveI := flatFibre_open_isNoetherian U
    haveI : LocallyOfFiniteType (Over.mk q).hom := ‹LocallyOfFiniteType q›
    haveI : QuasiCompact (Over.mk q).hom := ‹QuasiCompact q›
    haveI : IsSeparated (Over.mk q).hom := ‹IsSeparated q›
    haveI : LocallyOfFiniteType (Over.mk (U.ι ≫ q)).hom :=
      inferInstanceAs (LocallyOfFiniteType (U.ι ≫ q))
    haveI : QuasiCompact (Over.mk (U.ι ≫ q)).hom := inferInstanceAs (QuasiCompact (U.ι ≫ q))
    haveI : IsSeparated (Over.mk (U.ι ≫ q)).hom := inferInstanceAs (IsSeparated (U.ι ≫ q))
    (f4_analytification (Over.mk (U.ι ≫ q))).IsHolFun
        (fun y : (a3b4_anMap (q' := q) U.ι rfl) ⁻¹' W => g ⟨_, y.2⟩) →
      (f4_analytification (Over.mk q)).IsHolFun g := by
  intro hg
  haveI : LocallyOfFiniteType (Over.mk q).hom := ‹LocallyOfFiniteType q›
  haveI : QuasiCompact (Over.mk q).hom := ‹QuasiCompact q›
  haveI : IsSeparated (Over.mk q).hom := ‹IsSeparated q›
  haveI : LocallyOfFiniteType (ComplexPoint.openScheme (Over.mk q) U).hom :=
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ q))
  haveI : QuasiCompact (ComplexPoint.openScheme (Over.mk q) U).hom :=
    inferInstanceAs (QuasiCompact (U.ι ≫ q))
  haveI : IsSeparated (ComplexPoint.openScheme (Over.mk q) U).hom :=
    inferInstanceAs (IsSeparated (U.ι ≫ q))
  refine a3b4a_classHolomorphic_of_openInclusion (Over.mk q) U hWo ?_ g hg
  intro x hx
  obtain ⟨y, rfl⟩ := hW hx
  change (Point.map (ComplexPoint.openInclusion (Over.mk q) U) y).underlying ∈ U
  rw [Point.underlying_map]
  exact y.underlying.property

namespace FlatFibreGysinProofs

/-- An open embedding preserves and reflects generic points of irreducible components. -/
theorem openEmbedding_mem_genericPoints_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Y → X} (hf : IsOpenEmbedding f) (y : Y) :
    f y ∈ genericPoints X ↔ y ∈ genericPoints Y := by
  have hcl : closure ({y} : Set Y) = f ⁻¹' closure {f y} := by
    rw [hf.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
  constructor
  · intro hx
    change closure {y} ∈ irreducibleComponents Y
    rw [hcl]
    exact preimage_mem_irreducibleComponents hx hf ⟨f y, subset_closure rfl, y, rfl⟩
  · intro hy
    change closure {y} ∈ irreducibleComponents Y at hy
    change closure {f y} ∈ irreducibleComponents X
    refine ⟨isIrreducible_singleton.closure, fun u hu hsub => ?_⟩
    have hu' : IsIrreducible (closure u) := hu.closure
    have hyu : f y ∈ closure u := subset_closure (hsub (subset_closure rfl))
    have hpre : IsIrreducible (f ⁻¹' closure u) := hu'.preimage hf ⟨f y, hyu, y, rfl⟩
    have hle : closure ({y} : Set Y) ⊆ f ⁻¹' closure u := by
      rw [hcl]
      exact Set.preimage_mono (hsub.trans subset_closure)
    have hge : f ⁻¹' closure u ⊆ closure {y} := hy.2 hpre hle
    calc u ⊆ closure u := subset_closure
      _ ⊆ closure (f '' (f ⁻¹' closure u)) := by
        rw [Set.image_preimage_eq_inter_range]
        exact subset_closure_inter_of_isPreirreducible_of_isOpen hu'.2 hf.isOpen_range
          ⟨f y, hyu, y, rfl⟩
      _ ⊆ closure {f y} := by
        rw [hcl] at hge
        refine closure_minimal ?_ isClosed_closure
        rintro _ ⟨z, hz, rfl⟩
        exact hge hz

/-- The ideal cycle is transported along an open immersion of closed subschemes over an injective
map of ambient schemes, provided every point of the target subscheme lying over the image of the
map comes from the source subscheme. -/
theorem idealCycle_transfer_open {Y₁ Y₂ : Scheme.{0}} (J₁ : Y₁.IdealSheafData)
    (J₂ : Y₂.IdealSheafData) (φ : Y₂ ⟶ Y₁) (hφ : Function.Injective φ)
    (s : J₂.subscheme ⟶ J₁.subscheme) [IsOpenImmersion s]
    (hs : s ≫ J₁.subschemeι = J₂.subschemeι ≫ φ)
    (hrange : ∀ y, J₁.subschemeι y ∈ Set.range φ → y ∈ Set.range s)
    (hc₁ : (irreducibleComponents J₁.subscheme).Finite)
    (hl₁ : ∀ y ∈ genericPoints J₁.subscheme,
      Module.length (J₁.subscheme.presheaf.stalk y) (J₁.subscheme.presheaf.stalk y) ≠ ⊤)
    (hc₂ : (irreducibleComponents J₂.subscheme).Finite)
    (hl₂ : ∀ y ∈ genericPoints J₂.subscheme,
      Module.length (J₂.subscheme.presheaf.stalk y) (J₂.subscheme.presheaf.stalk y) ≠ ⊤)
    (w : Y₂) : a3b2_idealCycle J₁ hc₁ hl₁ (φ w) = a3b2_idealCycle J₂ hc₂ hl₂ w := by
  have hpt : ∀ y, J₁.subschemeι (s y) = φ (J₂.subschemeι y) := fun y => by
    rw [← Scheme.Hom.comp_apply, hs, Scheme.Hom.comp_apply]
  have hgen : ∀ y, s y ∈ genericPoints J₁.subscheme ↔ y ∈ genericPoints J₂.subscheme :=
    fun y => openEmbedding_mem_genericPoints_iff s.isOpenEmbedding y
  by_cases hw : ∃ y ∈ genericPoints J₂.subscheme, J₂.subschemeι y = w
  · obtain ⟨y, hy, rfl⟩ := hw
    rw [← hpt, a3b2_idealCycle_apply J₁ hc₁ hl₁ ⟨s y, (hgen y).2 hy⟩,
      a3b2_idealCycle_apply J₂ hc₂ hl₂ ⟨y, hy⟩]
    congr 1
    apply Nat.cast_injective (R := ℕ∞)
    rw [a3b2_genericLength, a3b2_genericLength, ENat.natCast_lift, ENat.natCast_lift]
    exact a3b2_length_eq_of_ringEquiv (asIso (s.stalkMap y)).commRingCatIsoToRingEquiv
  · push_neg at hw
    rw [a3b2_idealCycle_apply_eq_zero J₂ hc₂ hl₂ w hw]
    refine a3b2_idealCycle_apply_eq_zero J₁ hc₁ hl₁ _ fun y hy h => ?_
    obtain ⟨y', rfl⟩ := hrange y ⟨w, h.symm⟩
    rw [hpt] at h
    rw [hgen] at hy
    exact hw _ hy (hφ h)

end FlatFibreGysinProofs

theorem imageCycle_restrict_open_apply_aux {Z K : Scheme.{0}} [IsNoetherian Z] (U : Z.Opens)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (w : (U : Scheme.{0})) :
    a3b3_imageCycle (pullback.snd i U.ι) (flatFibre_open_isNoetherian U) w =
      a3b3_imageCycle i inferInstance (U.ι w) := by
  haveI := hi
  have e₁ : i.toImage ≫ i.ker.subschemeι = i := i.toImage_imageι
  have e₂ : (pullback.snd i U.ι).toImage ≫ (pullback.snd i U.ι).ker.subschemeι =
      pullback.snd i U.ι := (pullback.snd i U.ι).toImage_imageι
  let s := inv (pullback.snd i U.ι).toImage ≫ pullback.fst i U.ι ≫ i.toImage
  have hs : s ≫ i.ker.subschemeι = (pullback.snd i U.ι).ker.subschemeι ≫ U.ι := by
    have e₂' : (pullback.snd i U.ι).ker.subschemeι =
        inv (pullback.snd i U.ι).toImage ≫ pullback.snd i U.ι := by
      exact (IsIso.eq_inv_comp _).mpr e₂
    simp only [s, Category.assoc, e₁, e₂', pullback.condition]
  unfold a3b3_imageCycle
  refine (FlatFibreGysinProofs.idealCycle_transfer_open i.ker (pullback.snd i U.ι).ker U.ι
    U.ι.isOpenEmbedding.injective s hs ?_ _ _ _ _ w).symm
  intro y ⟨u, hu⟩
  obtain ⟨k, rfl⟩ : ∃ k, i.toImage k = y :=
    ⟨inv i.toImage y, by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
  have hk : i k = U.ι u := by
    rw [hu, ← Scheme.Hom.comp_apply, e₁]
  obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback k u hk
  refine ⟨(pullback.snd i U.ι).toImage z, ?_⟩
  simp only [s, Scheme.Hom.comp_apply]
  rw [← Scheme.Hom.comp_apply _ (inv _), IsIso.hom_inv_id]
  change i.toImage (pullback.fst i U.ι z) = _
  rw [hz1]

theorem smoothBase_exists_open_relDim_aux {S : Scheme.{0}} (qS : S ⟶ Spec (CommRingCat.of ℂ))
    [Smooth qS] (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) :
    ∃ (V : S.Opens) (s' : Spec (CommRingCat.of ℂ) ⟶ V) (n : ℕ),
      s' ≫ V.ι = s ∧ SmoothOfRelativeDimension n (V.ι ≫ qS) := by
  obtain ⟨U, hU, V, hV, hx, e, hstd⟩ := Smooth.exists_isStandardSmooth qS
    (s (IsLocalRing.closedPoint ℂ))
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := hstd
  letI := (qS.appLE U V e).hom.toAlgebra
  have hrel : (qS.appLE U V e).hom.IsStandardSmoothOfRelativeDimension P.dimension :=
    ⟨_, _, _, ‹_›, P, rfl⟩
  have hrange : Set.range s ⊆ Set.range V.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim p (IsLocalRing.closedPoint ℂ)]
    exact hx
  refine ⟨V, IsOpenImmersion.lift V.ι s hrange, P.dimension, IsOpenImmersion.lift_fac _ _ _, ?_⟩
  haveI : IsAffine (V : Scheme.{0}) := hV
  have e₂ : (⊤ : (V : Scheme.{0}).Opens) ≤ V.ι ⁻¹ᵁ V := fun y _ => y.2
  haveI hiso : IsIso (V.ι.appLE V ⊤ e₂) := by
    rw [Scheme.Opens.ι_appLE]
    have h : (homOfLE (Set.image_subset_iff.mpr e₂) : V.ι ''ᵁ ⊤ ⟶ V) =
        eqToHom (Scheme.Opens.ι_image_top V) := Subsingleton.elim _ _
    rw [h, eqToHom_op]
    exact Functor.map_isIso _ _
  refine ⟨fun v => ⟨U, hU, ⊤, isAffineOpen_top _, trivial, fun y _ => e y.2, ?_⟩⟩
  rw [← Scheme.Hom.appLE_comp_appLE V.ι qS U V ⊤ e e₂, CommRingCat.hom_comp]
  have hP := RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := P.dimension)
  exact (hP.cancel_right_isIso _ _).mpr hrel

theorem smoothBase_exists_line_coordinate_aux {S : Scheme.{0}}
    (qS : S ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ) [SmoothOfRelativeDimension (n + 1) qS]
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) :
    ∃ (V : S.Opens) (s' : Spec (CommRingCat.of ℂ) ⟶ V) (t : (V : Scheme.{0}) ⟶ a3b2_line ℂ),
      s' ≫ V.ι = s ∧ t ≫ a3b2_lineToBase ℂ = V.ι ≫ qS ∧ SmoothOfRelativeDimension n t := by
  obtain ⟨U, hU, V, hV, hx, e, hrel⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n + 1) (f := qS)
      (s (IsLocalRing.closedPoint ℂ))
  obtain rfl : U = ⊤ := eq_top_iff.mpr fun p _ => by
    rw [Subsingleton.elim p (qS (s (IsLocalRing.closedPoint ℂ)))]
    exact e hx
  have hP := RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n + 1)
  let ρ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
  have hrel' : ((qS.appLE ⊤ V e).hom.comp ρ.hom).IsStandardSmoothOfRelativeDimension (n + 1) :=
    (hP.cancel_left_isIso ρ (qS.appLE ⊤ V e)).mpr hrel
  obtain ⟨g, hg, hget⟩ := hrel'.exists_etale_mvPolynomial
  let E : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) (Polynomial ℂ) :=
    (MvPolynomial.renameEquiv ℂ (finSuccEquiv n)).trans (MvPolynomial.optionEquivRight ℂ (Fin n))
  let π : Polynomial ℂ →+* MvPolynomial (Fin (n + 1)) ℂ :=
    E.symm.toRingEquiv.toRingHom.comp
      (algebraMap (Polynomial ℂ) (MvPolynomial (Fin n) (Polynomial ℂ)))
  have hπ : π.comp Polynomial.C = MvPolynomial.C := RingHom.ext fun a => E.symm.commutes a
  have hrange : Set.range s ⊆ Set.range V.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim p (IsLocalRing.closedPoint ℂ)]
    exact hx
  refine ⟨V, IsOpenImmersion.lift V.ι s hrange,
    hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (g.comp π)), IsOpenImmersion.lift_fac _ _ _,
    ?_, ?_⟩
  · have hring : CommRingCat.ofHom Polynomial.C ≫ CommRingCat.ofHom (g.comp π) =
        ρ ≫ qS.appLE ⊤ V e := by
      ext1
      change (g.comp π).comp Polynomial.C = (qS.appLE ⊤ V e).hom.comp ρ.hom
      rw [RingHom.comp_assoc, hπ, hg]
    unfold a3b2_lineToBase
    rw [Category.assoc, ← Spec.map_comp, hring, Spec.map_comp, ← Scheme.isoSpec_Spec_inv,
      ← IsAffineOpen.fromSpec_top, IsAffineOpen.SpecMap_appLE_fromSpec qS (isAffineOpen_top _) hV e,
      IsAffineOpen.isoSpec_hom_fromSpec_assoc hV]
  · haveI : Etale (Spec.map (CommRingCat.ofHom g)) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hget
    haveI : SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom π)) := by
      rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
      apply RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n))
      exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)).1 _
        E.symm.toRingEquiv
        ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mpr inferInstance)
    have hsplit : Spec.map (CommRingCat.ofHom (g.comp π)) =
        Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom π) := by
      rw [← Spec.map_comp]
      rfl
    rw [hsplit, ← Category.assoc]
    haveI h0 : SmoothOfRelativeDimension 0 (hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g)) :=
      inferInstance
    have h := smoothOfRelativeDimension_comp (n := 0) (m := n)
      (f := hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g)) (Spec.map (CommRingCat.ofHom π))
    rwa [zero_add] at h

theorem etaleBase_section_isOpenImmersion_aux {S : Scheme.{0}}
    (qS : S ⟶ Spec (CommRingCat.of ℂ)) [SmoothOfRelativeDimension 0 qS]
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) : IsOpenImmersion s := by
  haveI : Etale qS := (Etale.iff_smoothOfRelativeDimension_zero qS).mpr inferInstance
  haveI : Etale (s ≫ qS) := by rw [hs]; infer_instance
  haveI : Etale s := Etale.of_comp s qS
  haveI : Mono s := mono_of_mono_fac hs
  exact IsOpenImmersion.of_flat_of_mono s

theorem lineFibre_coheight_aux
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) :
    ∀ ξ ∈ (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s)
      (a3b4a_fibre_isNoetherian h s)).support, (c : ℕ∞) ≤ Order.coheight ξ := by
  haveI := hi
  haveI : Smooth q := a3b4a_gysin_ambient_smooth h hq
  haveI : Smooth (pullback.fst h (a3b2_point ℂ s) ≫ q) := by
    rw [← a3b4a_fibre_snd h hq s]
    infer_instance
  haveI := a3b4a_gysin_fibreMap_isClosedImmersion i h hK hiK s
  intro ξ hξ
  obtain ⟨κ, rfl⟩ : ξ ∈ Set.range (a3b4a_fibreMap i h hK hiK s) :=
    (a3b4b_imageCycle_support_of_isClosedImmersion _ (a3b4a_fibre_isNoetherian h s) ξ).mp
      (Set.mem_iUnion₂.mpr ⟨ξ, hξ, subset_closure rfl⟩)
  have hFZ : a3b4a_fibreMap i h hK hiK s ≫ pullback.fst h (a3b2_point ℂ s) =
      pullback.fst hK (a3b2_point ℂ s) ≫ i := by
    unfold a3b4a_fibreMap
    simp only [pullback.map, pullback.lift_fst]
  set k := pullback.fst hK (a3b2_point ℂ s) κ with hkdef
  have hk : hK k = a3b2_point ℂ s (pullback.snd hK (a3b2_point ℂ s) κ) := by
    rw [hkdef, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  -- the generic point of the line is a proper generalization of `hK k`
  have hgen_ne : genericPoint (a3b2_line ℂ) ≠ hK k := by
    have hp : a3b2_point ℂ s = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom s)) := rfl
    rw [hk, genericPoint_eq_bot_of_affine]
    generalize pullback.snd hK (a3b2_point ℂ s) κ = p
    rw [hp, Spec.map_apply]
    intro he
    have hmem : (Polynomial.X - Polynomial.C s : Polynomial ℂ) ∈
        (PrimeSpectrum.comap (CommRingCat.ofHom (Polynomial.evalRingHom s)).hom p).asIdeal := by
      change Polynomial.evalRingHom s (Polynomial.X - Polynomial.C s) ∈ p.asIdeal
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self]
      exact Ideal.zero_mem _
    rw [← he] at hmem
    exact Polynomial.X_sub_C_ne_zero s hmem
  obtain ⟨k', hk'k, hk'⟩ := Flat.generalizingMap hK (genericPoint_specializes (hK k))
  have hk'ne : k' ≠ k := fun he => hgen_ne (by rw [← hk', he])
  -- a component of `K` through `k'`
  obtain ⟨ζ, hζ, hζk'⟩ := Set.mem_iUnion₂.mp
    ((a3b4b_imageCycle_support_of_isClosedImmersion i inferInstance (i k')).mpr ⟨k', rfl⟩)
  have hζspec : ζ ⤳ i k := (specializes_iff_mem_closure.mpr hζk').trans (hk'k.map i.continuous)
  have hζne : ζ ≠ i k := by
    intro he
    have h1 : i k ⤳ i k' := he ▸ specializes_iff_mem_closure.mpr hζk'
    exact hk'ne (i.isClosedEmbedding.injective
      ((hk'k.map i.continuous).antisymm h1).eq)
  have hlt : i k < ζ := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hζspec)
    fun h' => hζne (hζspec.antisymm (Scheme.le_iff_specializes.mp h')).eq
  have hcZ : (c : ℕ∞) + 1 ≤ Order.coheight (i k) :=
    (add_le_add (hc ζ hζ) le_rfl).trans (Order.coheight_add_one_le hlt)
  -- the fibre drops the dimension by one
  have hcod := (a3b4g_fibre_codim_one h hq s (a3b4a_fibreMap i h hK hiK s κ)).1
  have hpt : pullback.fst h (a3b2_point ℂ s) (a3b4a_fibreMap i h hK hiK s κ) = i k := by
    rw [← Scheme.Hom.comp_apply, hFZ, Scheme.Hom.comp_apply]
  rw [hpt, ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, ← WithBot.coe_one,
    ← WithBot.coe_add, WithBot.coe_inj] at hcod
  rw [← hcod] at hcZ
  exact (WithTop.add_le_add_iff_right WithTop.one_ne_top).mp hcZ

namespace FlatFibreGysinProofs

theorem coheight_open_eq {Z : Scheme.{0}} (U : Z.Opens) (w : (U : Scheme.{0})) :
    Order.coheight w = Order.coheight (U.ι w) := by
  have hle : ∀ a b : (U : Scheme.{0}), U.ι a ≤ U.ι b ↔ a ≤ b := fun a b =>
    U.ι.isOpenEmbedding.isInducing.specializes_iff
  have hlt : ∀ a b : (U : Scheme.{0}), U.ι a < U.ι b ↔ a < b := fun a b => by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle, hle]
  refine Order.coheight_eq_of_strictMono U.ι (fun a b hab => (hlt a b).2 hab) ?_ w
  intro a b hab
  have hsp : b ⤳ U.ι a := hab.le
  obtain ⟨a', rfl⟩ : b ∈ Set.range U.ι :=
    hsp.mem_open U.ι.isOpenEmbedding.isOpen_range ⟨a, rfl⟩
  exact ⟨a', (hlt a a').1 hab, rfl⟩

theorem imageCycle_iso_comp {A B N : Scheme.{0}} [IsNoetherian N] (e : A ≅ B) (m : B ⟶ N) :
    a3b3_imageCycle (e.hom ≫ m) inferInstance = a3b3_imageCycle m inferInstance := by
  unfold a3b3_imageCycle
  generalize_proofs h1 h2 h3 h4
  revert h1 h2
  rw [Scheme.Hom.ker_comp_of_isIso e.hom m]
  intro h1 h2
  rfl

theorem isCycleClass_congr_cycle {Z Z' : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    {q' : Z' ⟶ Spec (CommRingCat.of ℂ)} [LocallyOfFiniteType q'] [QuasiCompact q']
    [IsSeparated q'] (f : a3b4_an q' ⟶ a3b4_an q) (S : Set (a3b4_an q)) (c : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q) Sᶜ) (2 * c))
    (γ γ' : AlgebraicCycle Z' ℚ) (e : γ = γ')
    (H : ∃ hS, a3b4_IsCycleClass q' γ c
      (relativeCohomologyMap ℚ (2 * c) (a3b4_supportPairMap f _ S hS) β)) :
    ∃ hS, a3b4_IsCycleClass q' γ' c
      (relativeCohomologyMap ℚ (2 * c) (a3b4_supportPairMap f _ S hS) β) := by
  subst e
  exact H

theorem anMap_comp_eq {Z Z' Z'' : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    {q' : Z' ⟶ Spec (CommRingCat.of ℂ)} {q'' : Z'' ⟶ Spec (CommRingCat.of ℂ)}
    (g : Z ⟶ Z') (g' : Z' ⟶ Z'') (gg : Z ⟶ Z'') (e : g ≫ g' = gg) (h : g ≫ q' = q)
    (h' : g' ≫ q'' = q') (h'' : gg ≫ q'' = q) :
    a3b4_anMap g h ≫ a3b4_anMap g' h' = a3b4_anMap gg h'' := by
  subst e
  exact TopCat.ext fun z => a3b4a_anMap_comp g g' h h' h'' z

theorem supportPairMap_comp_eq {T T' T'' : TopCat.{0}} (f : T ⟶ T') (g : T' ⟶ T'')
    (fg : T ⟶ T'') (e : f ≫ g = fg) (S : Set T) (S' : Set T') (S'' : Set T'')
    (h1 : ∀ x, f x ∈ S' → x ∈ S) (h2 : ∀ x, g x ∈ S'' → x ∈ S')
    (h3 : ∀ x, fg x ∈ S'' → x ∈ S) :
    a3b4_supportPairMap f S S' h1 ≫ a3b4_supportPairMap g S' S'' h2 =
      a3b4_supportPairMap fg S S'' h3 := by
  subst e
  apply MorphismProperty.Arrow.Hom.ext
  · ext y
    rfl
  · ext y
    rfl

theorem open_mem_supportClosure_iff {Z : Scheme.{0}} (U : Z.Opens) (γ : AlgebraicCycle Z ℚ)
    (γU : AlgebraicCycle U ℚ) (hγ : ∀ w, γU w = γ (U.ι w)) (w : (U : Scheme.{0})) :
    U.ι w ∈ ⋃ ξ ∈ γ.support, closure {ξ} ↔ w ∈ ⋃ ξ ∈ γU.support, closure {ξ} := by
  simp only [Set.mem_iUnion, exists_prop, Function.mem_support]
  constructor
  · rintro ⟨ξ, hξ, hw⟩
    have hsp : ξ ⤳ U.ι w := specializes_iff_mem_closure.mpr hw
    obtain ⟨ξ0, rfl⟩ : ξ ∈ Set.range U.ι :=
      hsp.mem_open U.ι.isOpenEmbedding.isOpen_range ⟨w, rfl⟩
    refine ⟨ξ0, by rwa [hγ], ?_⟩
    rw [← specializes_iff_mem_closure]
    exact U.ι.isOpenEmbedding.isInducing.specializes_iff.mp hsp
  · rintro ⟨ξ0, hξ0, hw⟩
    refine ⟨U.ι ξ0, by rwa [← hγ], ?_⟩
    rw [← specializes_iff_mem_closure] at hw ⊢
    exact U.ι.isOpenEmbedding.isInducing.specializes_iff.mpr hw

theorem open_anMap_isOpenEmbedding {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    (U : Z.Opens) : IsOpenEmbedding (a3b4_anMap (q' := q) U.ι rfl) := by
  haveI : IsOpenImmersion
      (Over.homMk U.ι rfl : Over.mk (U.ι ≫ q) ⟶ Over.mk q).left :=
    inferInstanceAs (IsOpenImmersion U.ι)
  exact HodgeLean.Foundations.ComplexTopology.openImmersion_points
    (Over.homMk U.ι rfl : Over.mk (U.ι ≫ q) ⟶ Over.mk q)

theorem open_anMap_mem_cycleSupport {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    (U : Z.Opens) (γ : AlgebraicCycle Z ℚ) (γU : AlgebraicCycle U ℚ)
    (hγ : ∀ w, γU w = γ (U.ι w)) (x : ComplexPoint (Over.mk (U.ι ≫ q))) :
    a3b4_anMap (q' := q) U.ι rfl x ∈ a3b4_cycleSupport q γ ↔
      x ∈ a3b4_cycleSupport (U.ι ≫ q) γU :=
  open_mem_supportClosure_iff U γ γU hγ (Point.underlying x)

theorem open_anMap_multiplicityCond {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    (U : Z.Opens) (γ : AlgebraicCycle Z ℚ) (γU : AlgebraicCycle U ℚ)
    (hγ : ∀ w, γU w = γ (U.ι w)) (x : ComplexPoint (Over.mk (U.ι ≫ q))) (ξ0 : (U : Scheme.{0})) :
    (∃ V : Set (ComplexPoint (Over.mk q)), IsOpen V ∧ a3b4_anMap (q' := q) U.ι rfl x ∈ V ∧
        V ∩ a3b4_cycleSupport q γ ⊆ Point.underlying ⁻¹' closure {U.ι ξ0}) ↔
      ∃ V : Set (ComplexPoint (Over.mk (U.ι ≫ q))), IsOpen V ∧ x ∈ V ∧
        V ∩ a3b4_cycleSupport (U.ι ≫ q) γU ⊆ Point.underlying ⁻¹' closure {ξ0} := by
  have hemb := open_anMap_isOpenEmbedding (q := q) U
  have hsupp := open_anMap_mem_cycleSupport (q := q) U γ γU hγ
  constructor
  · rintro ⟨V, hV, hx, hsub⟩
    refine ⟨a3b4_anMap (q' := q) U.ι rfl ⁻¹' V, hV.preimage hemb.continuous, hx,
      fun y hy => ?_⟩
    have h1 := hsub ⟨hy.1, (hsupp y).2 hy.2⟩
    change U.ι (Point.underlying y) ∈ closure {U.ι ξ0} at h1
    change Point.underlying y ∈ closure {ξ0}
    rw [← specializes_iff_mem_closure] at h1 ⊢
    exact U.ι.isOpenEmbedding.isInducing.specializes_iff.mp h1
  · rintro ⟨V, hV, hx, hsub⟩
    refine ⟨a3b4_anMap (q' := q) U.ι rfl '' V, hemb.isOpenMap V hV, ⟨x, hx, rfl⟩, ?_⟩
    rintro y ⟨⟨y0, hy0, rfl⟩, hyS⟩
    have h1 := hsub ⟨hy0, (hsupp y0).1 hyS⟩
    change Point.underlying y0 ∈ closure {ξ0} at h1
    change U.ι (Point.underlying y0) ∈ closure {U.ι ξ0}
    rw [← specializes_iff_mem_closure] at h1 ⊢
    exact U.ι.isOpenEmbedding.isInducing.specializes_iff.mpr h1

theorem open_anMap_multiplicity {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    [QuasiCompact q] (U : Z.Opens) [QuasiCompact (U.ι ≫ q)] (γ : AlgebraicCycle Z ℚ)
    (γU : AlgebraicCycle U ℚ) (hγ : ∀ w, γU w = γ (U.ι w))
    (x : ComplexPoint (Over.mk (U.ι ≫ q))) (hx : x ∈ a3b4_cycleSupport (U.ι ≫ q) γU) :
    a3b4_multiplicity q γ (a3b4_anMap (q' := q) U.ι rfl x) =
      a3b4_multiplicity (U.ι ≫ q) γU x := by
  classical
  have hcond := open_anMap_multiplicityCond (q := q) U γ γU hγ x
  have hsupp := open_anMap_mem_cycleSupport (q := q) U γ γU hγ
  unfold a3b4_multiplicity
  symm
  refine Finset.sum_bij_ne_zero (fun ξ0 _ _ => U.ι ξ0) ?_ ?_ ?_ ?_
  · intro ξ0 hξ0 _
    simp only [Set.Finite.mem_toFinset, Function.mem_support] at hξ0 ⊢
    rwa [← hγ]
  · intro a _ _ b _ _ hab
    exact U.ι.isOpenEmbedding.injective hab
  · intro ξ hξ hne
    have hc : ∃ V : Set (ComplexPoint (Over.mk q)), IsOpen V ∧
        a3b4_anMap (q' := q) U.ι rfl x ∈ V ∧
          V ∩ a3b4_cycleSupport q γ ⊆ Point.underlying ⁻¹' closure {ξ} := by
      by_contra hc
      exact hne (if_neg hc)
    obtain ⟨V, _, hxV, hsub⟩ := hc
    have hmem := hsub ⟨hxV, (hsupp x).2 hx⟩
    change U.ι (Point.underlying x) ∈ closure {ξ} at hmem
    have hsp : ξ ⤳ U.ι (Point.underlying x) := specializes_iff_mem_closure.mpr hmem
    obtain ⟨ξ0, rfl⟩ : ξ ∈ Set.range U.ι :=
      hsp.mem_open U.ι.isOpenEmbedding.isOpen_range ⟨_, rfl⟩
    simp only [Set.Finite.mem_toFinset, Function.mem_support] at hξ
    refine ⟨ξ0, ?_, ?_, rfl⟩
    · simp only [Set.Finite.mem_toFinset, Function.mem_support]
      rwa [hγ]
    · rw [hγ]
      rwa [if_congr ((hcond ξ0).symm) rfl rfl]
  · intro ξ0 _ _
    rw [hγ]
    exact if_congr (hcond ξ0).symm rfl rfl

end FlatFibreGysinProofs

theorem a3b4_IsCycleClass_restrict_open_aux
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (U : Z.Opens) (i : K ⟶ Z) (hi : IsClosedImmersion i) (c : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β) :
    haveI := flatFibre_open_isNoetherian U
    ∃ hS, a3b4_IsCycleClass (U.ι ≫ q)
      (a3b3_imageCycle (pullback.snd i U.ι) (flatFibre_open_isNoetherian U)) c
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap (a3b4_anMap (q' := q) U.ι rfl) _ _ hS) β) := by
  haveI := flatFibre_open_isNoetherian U
  set γ := a3b3_imageCycle i inferInstance
  set γU := a3b3_imageCycle (pullback.snd i U.ι) (flatFibre_open_isNoetherian U)
  have hγ : ∀ w, γU w = γ (U.ι w) := imageCycle_restrict_open_apply_aux U i hi
  set f := a3b4_anMap (q' := q) U.ι rfl
  have hemb : IsOpenEmbedding f := FlatFibreGysinProofs.open_anMap_isOpenEmbedding U
  have hsupp : ∀ x, f x ∈ a3b4_cycleSupport q γ ↔ x ∈ a3b4_cycleSupport (U.ι ≫ q) γU :=
    FlatFibreGysinProofs.open_anMap_mem_cycleSupport U γ γU hγ
  refine ⟨fun x hx => (hsupp x).1 hx, ?_⟩
  intro r e hS x hxe hxS hhol
  haveI : Nonempty (ComplexPoint (Over.mk (U.ι ≫ q))) := ⟨x⟩
  set F := hemb.toOpenPartialHomeomorph f
  set e' := F.symm.trans e
  have hFl : ∀ y, F.symm (f y) = y := fun y =>
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv f hemb
  have he'f : ∀ y, e' (f y) = e y := fun y => by
    change e (F.symm (f y)) = e y
    rw [hFl]
  have hsrc : ∀ y, y ∈ e'.source ↔ y ∈ Set.range f ∧ F.symm y ∈ e.source := fun y => by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
    rfl
  have hset : e.source = f ⁻¹' e'.source := by
    ext y
    rw [Set.mem_preimage, hsrc, hFl]
    exact ⟨fun h => ⟨⟨y, rfl⟩, h⟩, fun h => h.2⟩
  have hS' : ∀ y ∈ e'.source, y ∈ a3b4_cycleSupport q γ ↔ (e' y).2 = 0 := by
    intro y hy
    obtain ⟨⟨y0, rfl⟩, hy0⟩ := (hsrc y).1 hy
    rw [hFl] at hy0
    rw [hsupp, he'f]
    exact hS y0 hy0
  have hxe' : f x ∈ e'.source := by
    rw [hset] at hxe
    exact hxe
  have hW'sub : e'.source ⊆ Set.range f := fun y hy => ((hsrc y).1 hy).1
  have hhol' : a3b4_IsHolChart q e' := by
    constructor
    · intro j
      refine f4_openImmersion_isHolFun_aux U e'.source e'.open_source hW'sub
        (fun y => (e' y).1 j) ?_
      have h1 := a3b4a_isHolFun_congr_set _ hset (fun y : e.source => (e y).1 j) (hhol.1 j)
      convert h1 using 1
      funext y
      exact congrArg (fun v => v.1 j) (he'f y.1)
    · intro j
      refine f4_openImmersion_isHolFun_aux U e'.source e'.open_source hW'sub
        (fun y => (e' y).2 j) ?_
      have h1 := a3b4a_isHolFun_congr_set _ hset (fun y : e.source => (e y).2 j) (hhol.2 j)
      convert h1 using 1
      funext y
      exact congrArg (fun v => v.2 j) (he'f y.1)
  obtain ⟨W', hW', hW'o, hxW', heq⟩ := hβ r e' hS' (f x) hxe' ((hsupp x).2 hxS) hhol'
  have hW : f ⁻¹' W' ⊆ e.source := fun y hy => by
    rw [hset]
    exact hW' hy
  have hF : ∀ y ∈ f ⁻¹' W', (e' (f.hom y)).2 = (e y).2 := fun y _ => by
    change (e' (f y)).2 = (e y).2
    rw [he'f]
  obtain ⟨h', hthom⟩ := a3b4a_thomNaturality_of e e' (a3b4_cycleSupport (U.ι ≫ q) γU)
    (a3b4_cycleSupport q γ) hS hS' f.hom (f ⁻¹' W') W' hW hW' (fun y hy => hy) hF
  refine ⟨f ⁻¹' W', hW, hW'o.preimage hemb.continuous, hxW', ?_⟩
  have hcomp : a3b4_neighborhoodPairMap (f ⁻¹' W') (a3b4_cycleSupport (U.ι ≫ q) γU) ≫
      a3b4_supportPairMap f _ _ (fun x hx => (hsupp x).1 hx) =
      a3b4a_restrictPairMap f.hom (f ⁻¹' W') (a3b4_cycleSupport (U.ι ≫ q) γU) W'
        (a3b4_cycleSupport q γ) (fun y hy => hy) h' ≫
        a3b4_neighborhoodPairMap W' (a3b4_cycleSupport q γ) := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext y
      rfl
    · ext y
      rfl
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomp, relativeCohomologyMap_comp,
    LinearMap.comp_apply, heq, map_smul, hthom,
    FlatFibreGysinProofs.open_anMap_multiplicity U γ γU hγ x hxS]

namespace FlatFibreGysinProofs

/-- The fibre conclusion does not depend on the chosen fibre square. -/
theorem fibreClass_of_isPullback {Z K S : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    [IsNoetherian Z] [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ S) (i : K ⟶ Z) (hK : K ⟶ S) (c : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (s : Spec (CommRingCat.of ℂ) ⟶ S)
    {Z₁ K₁ : Scheme.{0}} [IsNoetherian Z₁] (p₁ : Z₁ ⟶ Z) (h₁ : Z₁ ⟶ Spec (CommRingCat.of ℂ))
    (H₁ : IsPullback p₁ h₁ h s) (pK₁ : K₁ ⟶ K) (hK₁ : K₁ ⟶ Spec (CommRingCat.of ℂ))
    (HK₁ : IsPullback pK₁ hK₁ hK s) (k₁ : K₁ ⟶ Z₁) (hk₁ : k₁ ≫ p₁ = pK₁ ≫ i)
    (hk₁' : k₁ ≫ h₁ = hK₁) (q₁ : Z₁ ⟶ Spec (CommRingCat.of ℂ)) (hq₁ : p₁ ≫ q = q₁)
    [LocallyOfFiniteType q₁] [QuasiCompact q₁] [IsSeparated q₁]
    {Z₂ K₂ : Scheme.{0}} [IsNoetherian Z₂] (p₂ : Z₂ ⟶ Z) (h₂ : Z₂ ⟶ Spec (CommRingCat.of ℂ))
    (H₂ : IsPullback p₂ h₂ h s) (pK₂ : K₂ ⟶ K) (hK₂ : K₂ ⟶ Spec (CommRingCat.of ℂ))
    (HK₂ : IsPullback pK₂ hK₂ hK s) (k₂ : K₂ ⟶ Z₂) (hk₂ : k₂ ≫ p₂ = pK₂ ≫ i)
    (hk₂' : k₂ ≫ h₂ = hK₂) (q₂ : Z₂ ⟶ Spec (CommRingCat.of ℂ)) (hq₂ : p₂ ≫ q = q₂)
    [LocallyOfFiniteType q₂] [QuasiCompact q₂] [IsSeparated q₂]
    (H : ∃ hS, a3b4_IsCycleClass q₁ (a3b3_imageCycle k₁ inferInstance) c
      (relativeCohomologyMap ℚ (2 * c) (a3b4_supportPairMap (a3b4_anMap p₁ hq₁) _ _ hS) β)) :
    ∃ hS, a3b4_IsCycleClass q₂ (a3b3_imageCycle k₂ inferInstance) c
      (relativeCohomologyMap ℚ (2 * c) (a3b4_supportPairMap (a3b4_anMap p₂ hq₂) _ _ hS) β) := by
  let φ : Z₂ ≅ Z₁ := H₂.isoIsPullback _ _ H₁
  let ψ : K₂ ≅ K₁ := HK₂.isoIsPullback _ _ HK₁
  have hφp : φ.hom ≫ p₁ = p₂ := H₂.isoIsPullback_hom_fst _ _ H₁
  have hφh : φ.hom ≫ h₁ = h₂ := H₂.isoIsPullback_hom_snd _ _ H₁
  have hψp : ψ.hom ≫ pK₁ = pK₂ := HK₂.isoIsPullback_hom_fst _ _ HK₁
  have hψh : ψ.hom ≫ hK₁ = hK₂ := HK₂.isoIsPullback_hom_snd _ _ HK₁
  have hφ : φ.hom ≫ q₁ = q₂ := by rw [← hq₁, ← Category.assoc, hφp, hq₂]
  have hkφ : k₂ ≫ φ.hom = ψ.hom ≫ k₁ := by
    apply H₁.hom_ext
    · rw [Category.assoc, hφp, hk₂, Category.assoc, hk₁, ← Category.assoc, hψp]
    · rw [Category.assoc, hφh, hk₂', Category.assoc, hk₁', hψh]
  have hcyc : a3b3_imageCycle k₁ inferInstance = a3b3_imageCycle (k₂ ≫ φ.hom) inferInstance := by
    rw [hkφ, imageCycle_iso_comp]
  obtain ⟨hS₁, hc₁⟩ := isCycleClass_congr_cycle (a3b4_anMap p₁ hq₁) _ c β _ _ hcyc H
  obtain ⟨hφS, hT⟩ := a3b4a_transport φ hφ k₂ c _ hc₁
  have hmap : a3b4_anMap (q' := q₁) φ.hom hφ ≫ a3b4_anMap (q' := q) p₁ hq₁ =
      a3b4_anMap (q' := q) p₂ hq₂ := anMap_comp_eq _ _ _ hφp _ _ _
  have hS₂ : ∀ x, a3b4_anMap (q' := q) p₂ hq₂ x ∈
      a3b4_cycleSupport q (a3b3_imageCycle i inferInstance) →
      x ∈ a3b4_cycleSupport q₂ (a3b3_imageCycle k₂ inferInstance) := by
    intro x hx
    rw [← hmap] at hx
    exact hφS x (hS₁ _ hx)
  refine ⟨hS₂, ?_⟩
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp,
    supportPairMap_comp_eq _ _ _ hmap _ _ _ hφS hS₁ hS₂] at hT
  exact hT

/-- The fibre conclusion of the smooth-base statement at a complex point `s`.
Source: conclusion of `fibreGysin_of_flat_smoothBase` (`FlatFibreGysin.lean`); Fulton,
*Intersection Theory*, second edition (1998), §10.1, citation not checked against the text. -/
def FibreGysinConclusion {Z K S : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    [IsNoetherian Z] [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ S) (qS : S ⟶ Spec (CommRingCat.of ℂ)) (i : K ⟶ Z) (hK : K ⟶ S)
    (hiK : i ≫ h = hK) (c : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) : Prop :=
  haveI := flatFibre_point_locallyOfFiniteType qS s hs
  haveI := flatFibre_point_quasiCompact s
  haveI := flatFibre_point_isSeparated qS s hs
  ∃ hS, a3b4_IsCycleClass (pullback.fst h s ≫ q)
    (a3b3_imageCycle (flatFibreMap i h hK hiK s) (flatFibre_isNoetherian h qS s hs)) c
    (relativeCohomologyMap ℚ (2 * c)
      (a3b4_supportPairMap (a3b4_anMap (q' := q) (pullback.fst h s) rfl) _ _ hS) β)

theorem flatFibreMap_isPullback {K Z S : Scheme.{0}} (i : K ⟶ Z) (h : Z ⟶ S) (hK : K ⟶ S)
    (hiK : i ≫ h = hK) (s : Spec (CommRingCat.of ℂ) ⟶ S) :
    IsPullback (pullback.fst hK s) (flatFibreMap i h hK hiK s) i (pullback.fst h s) := by
  have hk₂ : flatFibreMap i h hK hiK s ≫ pullback.fst h s = pullback.fst hK s ≫ i := by
    rw [flatFibreMap, pullback.lift_fst]
  have hk₂' : flatFibreMap i h hK hiK s ≫ pullback.snd h s = pullback.snd hK s := by
    rw [flatFibreMap, pullback.lift_snd, Category.comp_id]
  refine IsPullback.of_bot ?_ hk₂.symm (IsPullback.of_hasPullback h s)
  rw [hk₂', hiK]
  exact IsPullback.of_hasPullback hK s

/-- Étale base: over a base étale over `ℂ` the fibre over `s` is an open subscheme. -/
theorem fibreGysin_of_etaleBase {Z K S : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    [IsNoetherian Z] [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ S) (qS : S ⟶ Spec (CommRingCat.of ℂ)) [SmoothOfRelativeDimension 0 qS]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ S) (hiK : i ≫ h = hK) (c : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) :
    FibreGysinConclusion h qS i hK hiK c β s hs := by
  haveI := etaleBase_section_isOpenImmersion_aux qS s hs
  unfold FibreGysinConclusion
  haveI := flatFibre_point_locallyOfFiniteType qS s hs
  haveI := flatFibre_point_quasiCompact s
  haveI := flatFibre_point_isSeparated qS s hs
  haveI := flatFibre_isNoetherian h qS s hs
  set u := pullback.fst h s
  set U := u.opensRange
  haveI := flatFibre_open_isNoetherian U
  set e : pullback h s ≅ U := u.isoOpensRange
  have heU : e.hom ≫ U.ι = u := Scheme.Hom.isoOpensRange_hom_ι u
  obtain ⟨hSU, hβU⟩ := a3b4_IsCycleClass_restrict_open_aux U i hi c β hβ
  have sqB : IsPullback u e.hom (𝟙 Z) U.ι :=
    IsPullback.of_vert_isIso_mono ⟨by rw [Category.comp_id, heU]⟩
  have sqA : IsPullback (pullback.fst hK s) (flatFibreMap i h hK hiK s ≫ e.hom) i U.ι := by
    have := (flatFibreMap_isPullback i h hK hiK s).paste_vert sqB
    rwa [Category.comp_id] at this
  let ψ := sqA.isoIsPullback _ _ (IsPullback.of_hasPullback i U.ι)
  have hψ : ψ.hom ≫ pullback.snd i U.ι = flatFibreMap i h hK hiK s ≫ e.hom :=
    sqA.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback i U.ι)
  have hcyc : a3b3_imageCycle (pullback.snd i U.ι) (flatFibre_open_isNoetherian U) =
      a3b3_imageCycle (flatFibreMap i h hK hiK s ≫ e.hom) inferInstance := by
    rw [← hψ, imageCycle_iso_comp]
  obtain ⟨hS', hc'⟩ := isCycleClass_congr_cycle (a3b4_anMap (q' := q) U.ι rfl) _ c β _ _ hcyc
    ⟨hSU, hβU⟩
  have hφ : e.hom ≫ (U.ι ≫ q) = u ≫ q := by rw [← Category.assoc, heU]
  obtain ⟨hφS, hT⟩ := a3b4a_transport e hφ (flatFibreMap i h hK hiK s) c _ hc'
  have hmap : a3b4_anMap (q' := U.ι ≫ q) e.hom hφ ≫ a3b4_anMap (q' := q) U.ι rfl =
      a3b4_anMap (q' := q) u rfl := anMap_comp_eq _ _ _ heU _ _ _
  have hS₂ : ∀ x, a3b4_anMap (q' := q) u rfl x ∈
      a3b4_cycleSupport q (a3b3_imageCycle i inferInstance) →
      x ∈ a3b4_cycleSupport (u ≫ q) (a3b3_imageCycle (flatFibreMap i h hK hiK s)
        (flatFibre_isNoetherian h qS s hs)) := by
    intro x hx
    rw [← hmap] at hx
    exact hφS x (hS' _ hx)
  refine ⟨hS₂, ?_⟩
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp,
    supportPairMap_comp_eq _ _ _ hmap _ _ _ hφS hS' hS₂] at hT
  exact hT

theorem line_point_section (c : ℂ) : a3b2_point ℂ c ≫ a3b2_lineToBase ℂ = 𝟙 _ := by
  rw [a3b2_point, a3b2_lineToBase, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp

theorem line_point_eq (p : Spec (CommRingCat.of ℂ) ⟶ a3b2_line ℂ)
    (hp : p ≫ a3b2_lineToBase ℂ = 𝟙 _) : ∃ c : ℂ, p = a3b2_point ℂ c := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = p := ⟨Spec.preimage p, Spec.map_preimage p⟩
  refine ⟨φ.hom Polynomial.X, ?_⟩
  have hC : CommRingCat.ofHom Polynomial.C ≫ φ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id]
    exact hp
  rw [a3b2_point]
  congr 1
  ext1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · have := congrArg (fun g : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => g.hom a) hC
    simpa using this
  · simp

theorem pullbackMap_isPullback {X Y B P : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ B) (p : P ⟶ B) :
    IsPullback (pullback.fst (f ≫ g) p)
      (pullback.map (f ≫ g) p g p f (𝟙 _) (𝟙 _) (by simp) (by simp)) f (pullback.fst g p) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback g p)
  rw [pullback.lift_snd, Category.comp_id]
  exact IsPullback.of_hasPullback (f ≫ g) p

/-- Line-coordinate step: given a coordinate `t : S ⟶ 𝔸¹` over `ℂ` that is smooth of relative
dimension `n`, the fibre conclusion over `s` follows from the statement in relative dimension
`n`, applied to the fibre of the family over `t = t(s)`. -/
theorem fibreGysin_of_lineCoordinate (n : ℕ)
    (IH : ∀ {Z K S : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
      [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
      (h : Z ⟶ S) [Smooth h] (qS : S ⟶ Spec (CommRingCat.of ℂ))
      [SmoothOfRelativeDimension n qS] (_ : h ≫ qS = q)
      (i : K ⟶ Z) (_ : IsClosedImmersion i) (hK : K ⟶ S) (hiK : i ≫ h = hK)
      (_ : Flat hK) (c : ℕ)
      (_ : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
      (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
        (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
      (_ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β)
      (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _),
      FibreGysinConclusion h qS i hK hiK c β s hs)
    {Z K S : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ S) [Smooth h] (qS : S ⟶ Spec (CommRingCat.of ℂ)) (hq : h ≫ qS = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ S) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _)
    (t : S ⟶ a3b2_line ℂ) (ht : t ≫ a3b2_lineToBase ℂ = qS) [SmoothOfRelativeDimension n t] :
    FibreGysinConclusion h qS i hK hiK c β s hs := by
  haveI : Smooth t := SmoothOfRelativeDimension.smooth n t
  haveI := hflat
  obtain ⟨c0, hc0⟩ := line_point_eq (s ≫ t) (by rw [Category.assoc, ht, hs])
  have hqt : (h ≫ t) ≫ a3b2_lineToBase ℂ = q := by rw [Category.assoc, ht, hq]
  have hiKt : i ≫ h ≫ t = hK ≫ t := by rw [← Category.assoc, hiK]
  obtain ⟨hSL, hβL⟩ := a3b4a_hypersurfaceGysin (h ≫ t) hqt i hi (hK ≫ t) hiKt inferInstance c hc
    β hβ c0
  haveI := a3b4a_fibre_isNoetherian (h ≫ t) c0
  let hc' := pullback.map (h ≫ t) (a3b2_point ℂ c0) t (a3b2_point ℂ c0) h (𝟙 _) (𝟙 _)
    (by simp) (by simp)
  let hKc := pullback.map (hK ≫ t) (a3b2_point ℂ c0) t (a3b2_point ℂ c0) hK (𝟙 _) (𝟙 _)
    (by simp) (by simp)
  let ic := a3b4a_fibreMap i (h ≫ t) (hK ≫ t) hiKt c0
  have hiKc : ic ≫ hc' = hKc := by
    apply pullback.hom_ext
    · simp [ic, hc', hKc, a3b4a_fibreMap, hiK]
    · simp [ic, hc', hKc, a3b4a_fibreMap]
  have sqZ : IsPullback (pullback.fst (h ≫ t) (a3b2_point ℂ c0)) hc' h
      (pullback.fst t (a3b2_point ℂ c0)) := pullbackMap_isPullback h t (a3b2_point ℂ c0)
  have sqK : IsPullback (pullback.fst (hK ≫ t) (a3b2_point ℂ c0)) hKc hK
      (pullback.fst t (a3b2_point ℂ c0)) := pullbackMap_isPullback hK t (a3b2_point ℂ c0)
  haveI : Smooth hc' := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Smooth) sqZ inferInstance
  have hflatc : Flat hKc := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Flat) sqK hflat
  have hic : IsClosedImmersion ic := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsClosedImmersion)
    (flatFibreMap_isPullback i (h ≫ t) (hK ≫ t) hiKt (a3b2_point ℂ c0)) hi
  have hqc : hc' ≫ pullback.snd t (a3b2_point ℂ c0) =
      pullback.fst (h ≫ t) (a3b2_point ℂ c0) ≫ q := by
    rw [← hqt, ← Category.assoc, pullback.condition, Category.assoc, line_point_section,
      Category.comp_id]
    simp [hc']
  have hcc := lineFibre_coheight_aux (h ≫ t) hqt i hi (hK ≫ t) hiKt inferInstance c hc c0
  let sc : Spec (CommRingCat.of ℂ) ⟶ pullback t (a3b2_point ℂ c0) :=
    pullback.lift s (𝟙 _) (by rw [hc0, Category.id_comp])
  have hsc : sc ≫ pullback.snd t (a3b2_point ℂ c0) = 𝟙 _ := pullback.lift_snd _ _ _
  have hscs : sc ≫ pullback.fst t (a3b2_point ℂ c0) = s := pullback.lift_fst _ _ _
  have H := IH hc' (pullback.snd t (a3b2_point ℂ c0)) hqc ic hic hKc hiKc hflatc c hcc _ hβL
    sc hsc
  unfold FibreGysinConclusion at H ⊢
  haveI := flatFibre_point_locallyOfFiniteType (pullback.snd t (a3b2_point ℂ c0)) sc hsc
  haveI := flatFibre_point_quasiCompact sc
  haveI := flatFibre_point_isSeparated (pullback.snd t (a3b2_point ℂ c0)) sc hsc
  haveI := flatFibre_point_locallyOfFiniteType qS s hs
  haveI := flatFibre_point_quasiCompact s
  haveI := flatFibre_point_isSeparated qS s hs
  haveI := flatFibre_isNoetherian hc' (pullback.snd t (a3b2_point ℂ c0)) sc hsc
  haveI := flatFibre_isNoetherian h qS s hs
  obtain ⟨hS1, hT1⟩ := H
  set pZ := pullback.fst (h ≫ t) (a3b2_point ℂ c0)
  set pK := pullback.fst (hK ≫ t) (a3b2_point ℂ c0)
  have H₁ : IsPullback (pullback.fst hc' sc ≫ pZ) (pullback.snd hc' sc) h s := by
    have := (IsPullback.of_hasPullback hc' sc).paste_horiz sqZ
    rwa [hscs] at this
  have HK₁ : IsPullback (pullback.fst hKc sc ≫ pK) (pullback.snd hKc sc) hK s := by
    have := (IsPullback.of_hasPullback hKc sc).paste_horiz sqK
    rwa [hscs] at this
  have hk₁ : flatFibreMap ic hc' hKc hiKc sc ≫ (pullback.fst hc' sc ≫ pZ) =
      (pullback.fst hKc sc ≫ pK) ≫ i := by
    rw [flatFibreMap, ← Category.assoc, pullback.lift_fst]
    simp only [Category.assoc]
    exact congrArg (pullback.fst hKc sc ≫ ·) (pullback.lift_fst _ _ _)
  have hk₁' : flatFibreMap ic hc' hKc hiKc sc ≫ pullback.snd hc' sc = pullback.snd hKc sc := by
    rw [flatFibreMap, pullback.lift_snd, Category.comp_id]
  have hk₂ : flatFibreMap i h hK hiK s ≫ pullback.fst h s = pullback.fst hK s ≫ i := by
    rw [flatFibreMap, pullback.lift_fst]
  have hk₂' : flatFibreMap i h hK hiK s ≫ pullback.snd h s = pullback.snd hK s := by
    rw [flatFibreMap, pullback.lift_snd, Category.comp_id]
  have hq₁ : (pullback.fst hc' sc ≫ pZ) ≫ q = pullback.fst hc' sc ≫ (pZ ≫ q) :=
    Category.assoc _ _ _
  have hmap : a3b4_anMap (q' := pZ ≫ q) (pullback.fst hc' sc) rfl ≫
      a3b4_anMap (q' := q) pZ rfl = a3b4_anMap (q' := q) (pullback.fst hc' sc ≫ pZ) hq₁ :=
    anMap_comp_eq _ _ _ rfl _ _ _
  have hS1' : ∀ x, a3b4_anMap (q' := q) (pullback.fst hc' sc ≫ pZ) hq₁ x ∈
      a3b4_cycleSupport q (a3b3_imageCycle i inferInstance) →
      x ∈ a3b4_cycleSupport (pullback.fst hc' sc ≫ pZ ≫ q)
        (a3b3_imageCycle (flatFibreMap ic hc' hKc hiKc sc) inferInstance) := by
    intro x hx
    rw [← hmap] at hx
    exact hS1 x (hSL _ hx)
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp,
    supportPairMap_comp_eq _ _ _ hmap _ _ _ hS1 hSL hS1'] at hT1
  exact fibreClass_of_isPullback h i hK c β s
    (pullback.fst hc' sc ≫ pZ) (pullback.snd hc' sc) H₁
    (pullback.fst hKc sc ≫ pK) (pullback.snd hKc sc) HK₁
    (flatFibreMap ic hc' hKc hiKc sc) hk₁ hk₁' _ hq₁
    (pullback.fst h s) (pullback.snd h s) (IsPullback.of_hasPullback h s)
    (pullback.fst hK s) (pullback.snd hK s) (IsPullback.of_hasPullback hK s)
    (flatFibreMap i h hK hiK s) hk₂ hk₂' _ rfl ⟨hS1', hT1⟩

/-- Open base step: the fibre conclusion over `s` follows from the fibre conclusion for the
restriction of the family to an open neighbourhood `V` of `s` in the base. -/
theorem fibreGysin_of_openBase {Z K S : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    [IsNoetherian Z] [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ S) (qS : S ⟶ Spec (CommRingCat.of ℂ))
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ S) (hiK : i ≫ h = hK) (c : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) (V : S.Opens)
    (s' : Spec (CommRingCat.of ℂ) ⟶ V) (hsV : s' ≫ V.ι = s)
    (hres : haveI := flatFibre_open_isNoetherian (h ⁻¹ᵁ V)
      ∀ βV : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an ((h ⁻¹ᵁ V).ι ≫ q))
          (a3b4_cycleSupport ((h ⁻¹ᵁ V).ι ≫ q)
            (a3b3_imageCycle (pullback.snd i (h ⁻¹ᵁ V).ι) inferInstance))ᶜ) (2 * c),
        a3b4_IsCycleClass ((h ⁻¹ᵁ V).ι ≫ q)
          (a3b3_imageCycle (pullback.snd i (h ⁻¹ᵁ V).ι) inferInstance) c βV →
        FibreGysinConclusion (h ∣_ V) (V.ι ≫ qS) (pullback.snd i (h ⁻¹ᵁ V).ι)
          (pullback.snd i (h ⁻¹ᵁ V).ι ≫ h ∣_ V) rfl c βV s'
          (by rw [← Category.assoc, hsV, hs])) :
    FibreGysinConclusion h qS i hK hiK c β s hs := by
  haveI := flatFibre_open_isNoetherian (h ⁻¹ᵁ V)
  have hs' : s' ≫ (V.ι ≫ qS) = 𝟙 _ := by rw [← Category.assoc, hsV, hs]
  obtain ⟨hSV, hβV⟩ := a3b4_IsCycleClass_restrict_open_aux (h ⁻¹ᵁ V) i hi c β hβ
  have H := hres _ hβV
  unfold FibreGysinConclusion at H ⊢
  haveI := flatFibre_point_locallyOfFiniteType (V.ι ≫ qS) s' hs'
  haveI := flatFibre_point_quasiCompact s'
  haveI := flatFibre_point_isSeparated (V.ι ≫ qS) s' hs'
  haveI := flatFibre_point_locallyOfFiniteType qS s hs
  haveI := flatFibre_point_quasiCompact s
  haveI := flatFibre_point_isSeparated qS s hs
  haveI := flatFibre_isNoetherian (h ∣_ V) (V.ι ≫ qS) s' hs'
  haveI := flatFibre_isNoetherian h qS s hs
  obtain ⟨hS1, hT1⟩ := H
  set ι := (h ⁻¹ᵁ V).ι
  set kV := pullback.snd i ι
  set hKV := kV ≫ h ∣_ V
  -- the composite fibre square over `s`
  have HV : IsPullback ι (h ∣_ V) h V.ι := (isPullback_morphismRestrict h V).flip
  have HKV : IsPullback (pullback.fst i ι) hKV hK V.ι := by
    have := (IsPullback.of_hasPullback i ι).paste_vert HV
    rwa [hiK] at this
  have H₁ : IsPullback (pullback.fst (h ∣_ V) s' ≫ ι) (pullback.snd (h ∣_ V) s') h s := by
    have := (IsPullback.of_hasPullback (h ∣_ V) s').paste_horiz HV
    rwa [hsV] at this
  have HK₁ : IsPullback (pullback.fst hKV s' ≫ pullback.fst i ι) (pullback.snd hKV s') hK s := by
    have := (IsPullback.of_hasPullback hKV s').paste_horiz HKV
    rwa [hsV] at this
  have hk₁ : flatFibreMap kV (h ∣_ V) hKV rfl s' ≫ (pullback.fst (h ∣_ V) s' ≫ ι) =
      (pullback.fst hKV s' ≫ pullback.fst i ι) ≫ i := by
    rw [flatFibreMap, ← Category.assoc, pullback.lift_fst]
    simp only [Category.assoc]
    exact congrArg (pullback.fst hKV s' ≫ ·) pullback.condition.symm
  have hk₁' : flatFibreMap kV (h ∣_ V) hKV rfl s' ≫ pullback.snd (h ∣_ V) s' =
      pullback.snd hKV s' := by
    rw [flatFibreMap, pullback.lift_snd, Category.comp_id]
  have hk₂ : flatFibreMap i h hK hiK s ≫ pullback.fst h s = pullback.fst hK s ≫ i := by
    rw [flatFibreMap, pullback.lift_fst]
  have hk₂' : flatFibreMap i h hK hiK s ≫ pullback.snd h s = pullback.snd hK s := by
    rw [flatFibreMap, pullback.lift_snd, Category.comp_id]
  have hq₁ : (pullback.fst (h ∣_ V) s' ≫ ι) ≫ q = pullback.fst (h ∣_ V) s' ≫ (ι ≫ q) :=
    Category.assoc _ _ _
  have hmap : a3b4_anMap (q' := ι ≫ q) (pullback.fst (h ∣_ V) s') rfl ≫
      a3b4_anMap (q' := q) ι rfl = a3b4_anMap (q' := q) (pullback.fst (h ∣_ V) s' ≫ ι) hq₁ :=
    anMap_comp_eq _ _ _ rfl _ _ _
  have hS1' : ∀ x, a3b4_anMap (q' := q) (pullback.fst (h ∣_ V) s' ≫ ι) hq₁ x ∈
      a3b4_cycleSupport q (a3b3_imageCycle i inferInstance) →
      x ∈ a3b4_cycleSupport (pullback.fst (h ∣_ V) s' ≫ ι ≫ q)
        (a3b3_imageCycle (flatFibreMap kV (h ∣_ V) hKV rfl s') inferInstance) := by
    intro x hx
    rw [← hmap] at hx
    exact hS1 x (hSV _ hx)
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp,
    supportPairMap_comp_eq _ _ _ hmap _ _ _ hS1 hSV hS1'] at hT1
  exact fibreClass_of_isPullback h i hK c β s
    (pullback.fst (h ∣_ V) s' ≫ ι) (pullback.snd (h ∣_ V) s') H₁
    (pullback.fst hKV s' ≫ pullback.fst i ι) (pullback.snd hKV s') HK₁
    (flatFibreMap kV (h ∣_ V) hKV rfl s') hk₁ hk₁' _ hq₁
    (pullback.fst h s) (pullback.snd h s) (IsPullback.of_hasPullback h s)
    (pullback.fst hK s) (pullback.snd hK s) (IsPullback.of_hasPullback hK s)
    (flatFibreMap i h hK hiK s) hk₂ hk₂' _ rfl ⟨hS1', hT1⟩

/-- The restriction of the family to the preimage of an open `V` of the base keeps the
hypotheses of the fibre statement. -/
theorem restrictBase_facts {Z K S : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    [IsNoetherian Z] (h : Z ⟶ S) (qS : S ⟶ Spec (CommRingCat.of ℂ)) (hq : h ≫ qS = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ S) (hiK : i ≫ h = hK) (hflat : Flat hK)
    (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (V : S.Opens) :
    haveI := flatFibre_open_isNoetherian (h ⁻¹ᵁ V)
    h ∣_ V ≫ (V.ι ≫ qS) = (h ⁻¹ᵁ V).ι ≫ q ∧
      Flat (pullback.snd i (h ⁻¹ᵁ V).ι ≫ h ∣_ V) ∧
      ∀ ξ ∈ (a3b3_imageCycle (pullback.snd i (h ⁻¹ᵁ V).ι) inferInstance).support,
        (c : ℕ∞) ≤ Order.coheight ξ := by
  haveI := flatFibre_open_isNoetherian (h ⁻¹ᵁ V)
  refine ⟨by rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hq], ?_, ?_⟩
  · have HV : IsPullback (h ⁻¹ᵁ V).ι (h ∣_ V) h V.ι := (isPullback_morphismRestrict h V).flip
    have HKV : IsPullback (pullback.fst i (h ⁻¹ᵁ V).ι)
        (pullback.snd i (h ⁻¹ᵁ V).ι ≫ h ∣_ V) hK V.ι := by
      have := (IsPullback.of_hasPullback i (h ⁻¹ᵁ V).ι).paste_vert HV
      rwa [hiK] at this
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) HKV hflat
  · intro ξ hξ
    have hne : a3b3_imageCycle (pullback.snd i (h ⁻¹ᵁ V).ι) (flatFibre_open_isNoetherian _) ξ ≠ 0 :=
      hξ
    rw [imageCycle_restrict_open_apply_aux (h ⁻¹ᵁ V) i hi ξ] at hne
    rw [coheight_open_eq (h ⁻¹ᵁ V) ξ]
    exact hc _ hne

/-- The fibre statement for a base smooth of relative dimension `n` over `ℂ`, by induction on
`n`. -/
theorem fibreGysin_relDim (n : ℕ) :
    ∀ {Z K S : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
      [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
      (h : Z ⟶ S) [Smooth h] (qS : S ⟶ Spec (CommRingCat.of ℂ))
      [SmoothOfRelativeDimension n qS] (_ : h ≫ qS = q)
      (i : K ⟶ Z) (_ : IsClosedImmersion i) (hK : K ⟶ S) (hiK : i ≫ h = hK)
      (_ : Flat hK) (c : ℕ)
      (_ : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
      (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
        (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
      (_ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β)
      (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _),
      FibreGysinConclusion h qS i hK hiK c β s hs := by
  induction n with
  | zero =>
    intro Z K S q _ _ _ _ h _ qS _ _ i hi hK hiK _ c _ β hβ s hs
    exact fibreGysin_of_etaleBase h qS i hi hK hiK c β hβ s hs
  | succ n ih =>
    intro Z K S q _ _ _ _ h _ qS _ hq i hi hK hiK hflat c hc β hβ s hs
    obtain ⟨V, s', t, hsV, ht, hsm⟩ := smoothBase_exists_line_coordinate_aux qS n s hs
    haveI := hsm
    haveI := hi
    refine fibreGysin_of_openBase h qS i hi hK hiK c β hβ s hs V s' hsV ?_
    haveI := flatFibre_open_isNoetherian (h ⁻¹ᵁ V)
    intro βV hβV
    obtain ⟨hqV, hflatV, hcV⟩ := restrictBase_facts h qS hq i hi hK hiK hflat c hc V
    exact fibreGysin_of_lineCoordinate n ih (h ∣_ V) (V.ι ≫ qS) hqV
      (pullback.snd i (h ⁻¹ᵁ V).ι) inferInstance (pullback.snd i (h ⁻¹ᵁ V).ι ≫ h ∣_ V) rfl
      hflatV c hcV βV hβV s' (by rw [← Category.assoc, hsV, hs]) t ht

end FlatFibreGysinProofs

theorem fibreGysin_of_flat_smoothBase_aux
    {Z K S : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ S) [Smooth h] (qS : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth qS] (hq : h ≫ qS = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ S) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) :
    haveI := flatFibre_point_locallyOfFiniteType qS s hs
    haveI := flatFibre_point_quasiCompact s
    haveI := flatFibre_point_isSeparated qS s hs
    ∃ hS, a3b4_IsCycleClass (pullback.fst h s ≫ q)
      (a3b3_imageCycle (flatFibreMap i h hK hiK s) (flatFibre_isNoetherian h qS s hs)) c
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap (a3b4_anMap (q' := q) (pullback.fst h s) rfl) _ _ hS) β) := by
  obtain ⟨V, s', n, hsV, hsm⟩ := smoothBase_exists_open_relDim_aux qS s hs
  haveI := hsm
  haveI := hi
  refine FlatFibreGysinProofs.fibreGysin_of_openBase h qS i hi hK hiK c β hβ s hs V s' hsV ?_
  haveI := flatFibre_open_isNoetherian (h ⁻¹ᵁ V)
  intro βV hβV
  obtain ⟨hqV, hflatV, hcV⟩ :=
    FlatFibreGysinProofs.restrictBase_facts h qS hq i hi hK hiK hflat c hc V
  exact FlatFibreGysinProofs.fibreGysin_relDim n (h ∣_ V) (V.ι ≫ qS) hqV
    (pullback.snd i (h ⁻¹ᵁ V).ι) inferInstance (pullback.snd i (h ⁻¹ᵁ V).ι ≫ h ∣_ V) rfl
    hflatV c hcV βV hβV s' (by rw [← Category.assoc, hsV, hs])

end HodgeLean.Foundations.Library.Hilbert
