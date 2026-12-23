module

public import HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps
public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreCycle
public import HodgeLean.Foundations.Library.Hilbert.FlatFibreGysinProofs
public import HodgeLean.Foundations.Library.Hilbert.MixedCodimensionCycleClass
public import HodgeLean.Adapters.CycleClassDivisorProduct4

@[expose] public section

/-! # Proof targets for the supported fibre class of a flat family (P-d unit PD2)

Bodies of the three one-step statements of `FlatFamilySupportedFibreClass`, with the kernel
identities the assembly of T2 uses (namespace `FlatFamilySupportedFibreClassProofs`). The fibre
codimension body runs the relative-dimension induction of `FlatFibreGysinProofs.fibreGysin_relDim`
on the statement "every point of `Z_s` over `K` has coheight at least `c`" (`FibreRangeCoheight`);
the normalized-class body uses `MixedCodimensionCycleClass.normalized_eq_mixedWeightedClass`.
-/

noncomputable section
namespace HodgeLean.Foundations.Library.Hilbert
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular HodgeLean.Adapters
open HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps

universe u

namespace FlatFamilySupportedFibreClassProofs

/-- The fundamental cycle of a closed subscheme depends only on its ideal.
Source: definition of `HodgeLean.Adapters.a3b2_idealCycle`. -/
theorem idealCycle_congr {Y : Scheme.{u}} {I J : Y.IdealSheafData} (e : I = J)
    (hcI : (irreducibleComponents I.subscheme).Finite)
    (hlI : ∀ y ∈ genericPoints I.subscheme,
      Module.length (I.subscheme.presheaf.stalk y) (I.subscheme.presheaf.stalk y) ≠ ⊤)
    (hcJ : (irreducibleComponents J.subscheme).Finite)
    (hlJ : ∀ y ∈ genericPoints J.subscheme,
      Module.length (J.subscheme.presheaf.stalk y) (J.subscheme.presheaf.stalk y) ≠ ⊤) :
    a3b2_idealCycle I hcI hlI = a3b2_idealCycle J hcJ hlJ := by
  subst e
  rfl

/-- Two morphisms into a Noetherian scheme with the same kernel have the same image cycle.
Source: definition of `HodgeLean.Adapters.a3b3_imageCycle` (`a3b2_idealCycle` of the kernel). -/
theorem imageCycle_eq_of_ker_eq {A A' N : Scheme.{u}} (g : A ⟶ N) (g' : A' ⟶ N)
    (hN hN' : IsNoetherian N) (hker : g.ker = g'.ker) :
    a3b3_imageCycle g hN = a3b3_imageCycle g' hN' := by
  unfold a3b3_imageCycle
  exact idealCycle_congr hker _ _ _ _

/-- The image cycle of the inclusion of a closed subscheme is its fundamental cycle.
Source: Mathlib `Scheme.IdealSheafData.ker_subschemeι`; definition of `a3b3_imageCycle`. -/
theorem imageCycle_subschemeι {Y : Scheme.{u}} [IsNoetherian Y] (J : Y.IdealSheafData) :
    a3b3_imageCycle J.subschemeι inferInstance =
      a3b2_idealCycle J (a3b2_components_finite_of_isNoetherian J)
        (a3b2_length_ne_top_of_isLocallyNoetherian J) := by
  unfold a3b3_imageCycle
  exact idealCycle_congr (Scheme.IdealSheafData.ker_subschemeι J) _ _ _ _

/-- The fibre map `K_s ⟶ Z_s` of `K.subschemeι` has kernel `K.comap (pullback.fst h s)`.
Source: Mathlib `Scheme.IdealSheafData.ker_fst_of_isClosedImmersion`,
`Scheme.Hom.ker_comp_of_isIso`; the pullback square `FlatFibreGysinProofs.flatFibreMap_isPullback`
(same proof as `G34PDSupply.flatFibreMap_subschemeι_ker`, which lives in a Program module). -/
theorem flatFibreMap_subschemeι_ker {Z S : Scheme.{0}} (K : Z.IdealSheafData) (h : Z ⟶ S)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) :
    (flatFibreMap K.subschemeι h _ rfl s).ker = K.comap (pullback.fst h s) := by
  rw [← (FlatFibreGysinProofs.flatFibreMap_isPullback K.subschemeι h _ rfl
      s).flip.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι]

/-- Pulling an ideal back along an isomorphism and pushing the subscheme forward again recovers the
ideal: the kernel of `(I.comap e.hom).subschemeι ≫ e.hom` is `I`.
Source: Mathlib `Scheme.IdealSheafData.comapIso_hom_fst`, `pullback.condition`,
`Scheme.Hom.ker_comp_of_isIso`, `Scheme.IdealSheafData.ker_subschemeι`. -/
theorem ker_comap_subschemeι_comp_iso {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    ((I.comap e.hom).subschemeι ≫ e.hom).ker = I := by
  rw [← Scheme.IdealSheafData.comapIso_hom_fst I e.hom, Category.assoc, pullback.condition,
    Scheme.Hom.ker_comp_of_isIso, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_subschemeι]

/-- Open immersions preserve the coheight of points.
Source: `FlatFibreGysinProofs.coheight_open_eq` (same proof for any open immersion); Mathlib
`Order.coheight_eq_of_strictMono`. -/
theorem coheight_openImmersion {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] (w : X) :
    Order.coheight (f w) = Order.coheight w := by
  have hle : ∀ a b : X, f a ≤ f b ↔ a ≤ b := fun a b =>
    f.isOpenEmbedding.isInducing.specializes_iff
  have hlt : ∀ a b : X, f a < f b ↔ a < b := fun a b => by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle, hle]
  refine (Order.coheight_eq_of_strictMono f (fun a b hab => (hlt a b).2 hab) ?_ w).symm
  intro a b hab
  have hsp : b ⤳ f a := hab.le
  obtain ⟨a', rfl⟩ : b ∈ Set.range f :=
    hsp.mem_open f.isOpenEmbedding.isOpen_range ⟨a, rfl⟩
  exact ⟨a', (hlt a a').1 hab, rfl⟩

/-- Every component of the image cycle of a closed immersion has coheight at least `c` exactly when
every point of the image does.
Source: `a3b4b_imageCycle_support_of_isClosedImmersion`; Mathlib `Order.coheight_anti`. -/
theorem imageCycle_coheight_iff_range {A N : Scheme.{0}} (m : A ⟶ N) [IsClosedImmersion m]
    (hN : IsNoetherian N) (c : ℕ) :
    (∀ ξ ∈ (a3b3_imageCycle m hN).support, (c : ℕ∞) ≤ Order.coheight ξ) ↔
      ∀ x, (c : ℕ∞) ≤ Order.coheight (m x) := by
  constructor
  · intro H x
    obtain ⟨ξ, hξ, hx⟩ := Set.mem_iUnion₂.mp
      ((a3b4b_imageCycle_support_of_isClosedImmersion m hN (m x)).mpr ⟨x, rfl⟩)
    exact (H ξ hξ).trans (Order.coheight_anti
      (Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hx)))
  · intro H ξ hξ
    obtain ⟨x, rfl⟩ := (a3b4b_imageCycle_support_of_isClosedImmersion m hN ξ).mp
      (Set.mem_iUnion₂.mpr ⟨ξ, hξ, subset_closure rfl⟩)
    exact H x

/-- In a pullback square of schemes, a point whose image lies in the image of the opposite side is
in the image of the second projection.
Source: Mathlib `Scheme.Pullback.range_snd`, `IsPullback.isoPullback_inv_snd`. -/
theorem isPullback_mem_range_snd {P X Y B : Scheme.{0}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ B} {g : Y ⟶ B} (H : IsPullback fst snd f g) (y : Y) (hy : g y ∈ Set.range f) :
    y ∈ Set.range snd := by
  have hy' : y ∈ Set.range (pullback.snd f g) := by
    rw [Scheme.Pullback.range_snd]
    exact hy
  obtain ⟨p, rfl⟩ := hy'
  refine ⟨H.isoPullback.inv p, ?_⟩
  rw [← Scheme.Hom.comp_apply, H.isoPullback_inv_snd]

/-- Over the line, a point of the fibre `Z_s` lying over `K ⊆ Z` flat over `𝔸¹` has coheight at least
`c` when every point of `K` has coheight at least `c` in `Z`. Source: Hartshorne, *Algebraic
Geometry* (1977), III Proposition 9.5, citation not checked against the text;
`lineFibre_coheight_aux` (same argument), `a3b4g_fibre_codim_one`, Mathlib `Flat.generalizingMap`. -/
theorem lineFibre_rangeCoheight {Z K : Scheme.{0}} (h : Z ⟶ a3b2_line ℂ) [Smooth h]
    (i : K ⟶ Z) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK) (hflat : Flat hK) (c : ℕ)
    (hc : ∀ k, (c : ℕ∞) ≤ Order.coheight (i k)) (s : ℂ) (y : (pullback h (a3b2_point ℂ s) : Scheme.{0}))
    (hy : pullback.fst h (a3b2_point ℂ s) y ∈ Set.range i) : (c : ℕ∞) ≤ Order.coheight y := by
  have : Smooth (h ≫ a3b2_lineToBase ℂ) := a3b4a_gysin_ambient_smooth h rfl
  have : Smooth (pullback.fst h (a3b2_point ℂ s) ≫ (h ≫ a3b2_lineToBase ℂ)) := by
    rw [← a3b4a_fibre_snd h rfl s]
    infer_instance
  obtain ⟨k, hk⟩ := hy
  have hkpt : hK k = a3b2_point ℂ s (pullback.snd h (a3b2_point ℂ s) y) := by
    rw [← hiK, Scheme.Hom.comp_apply, hk, ← Scheme.Hom.comp_apply, pullback.condition,
      Scheme.Hom.comp_apply]
  have hgen_ne : genericPoint (a3b2_line ℂ) ≠ hK k := by
    have hp : a3b2_point ℂ s = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom s)) := rfl
    rw [hkpt, genericPoint_eq_bot_of_affine]
    generalize pullback.snd h (a3b2_point ℂ s) y = p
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
  have hne : i k' ≠ i k := fun he => hgen_ne (by
    rw [← hk', ← hiK, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, he])
  have hsp : i k' ⤳ i k := hk'k.map i.continuous
  have hlt : i k < i k' := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hsp)
    fun h' => hne (hsp.antisymm (Scheme.le_iff_specializes.mp h')).eq
  have hcZ : (c : ℕ∞) + 1 ≤ Order.coheight (i k) :=
    (add_le_add (hc k') le_rfl).trans (Order.coheight_add_one_le hlt)
  have hcod := (a3b4g_fibre_codim_one h rfl s y).1
  rw [← hk, ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, ← WithBot.coe_one,
    ← WithBot.coe_add, WithBot.coe_inj] at hcod
  rw [← hcod] at hcZ
  exact (WithTop.add_le_add_iff_right WithTop.one_ne_top).mp hcZ

/-- Every point of the fibre `Z_s` lying over `K` has coheight at least `c` in `Z_s`.
Source: conclusion of `flatFibre_imageCycle_coheight` in range form
(`imageCycle_coheight_iff_range`). -/
def FibreRangeCoheight {Z K S : Scheme.{0}} (h : Z ⟶ S) (i : K ⟶ Z) (c : ℕ)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) : Prop :=
  ∀ y : (pullback h s : Scheme.{0}), pullback.fst h s y ∈ Set.range i →
    (c : ℕ∞) ≤ Order.coheight y

/-- Étale base: the fibre over `s` is open in `Z`, so coheights are those in `Z`.
Source: `etaleBase_section_isOpenImmersion_aux`, `coheight_openImmersion`. -/
theorem fibreRangeCoheight_of_etaleBase {Z K S : Scheme.{0}} (h : Z ⟶ S)
    (qS : S ⟶ Spec (CommRingCat.of ℂ)) [SmoothOfRelativeDimension 0 qS] (i : K ⟶ Z) (c : ℕ)
    (hc : ∀ k, (c : ℕ∞) ≤ Order.coheight (i k)) (s : Spec (CommRingCat.of ℂ) ⟶ S)
    (hs : s ≫ qS = 𝟙 _) : FibreRangeCoheight h i c s := by
  have := etaleBase_section_isOpenImmersion_aux qS s hs
  intro y hy
  obtain ⟨k, hk⟩ := hy
  rw [← coheight_openImmersion (pullback.fst h s), ← hk]
  exact hc k

/-- The fibre statement may be checked on any scheme isomorphic to the fibre over `Z`.
Source: `coheight_openImmersion` (isomorphisms are open immersions). -/
theorem fibreRangeCoheight_of_iso {Z K S P : Scheme.{0}} (h : Z ⟶ S) (i : K ⟶ Z) (c : ℕ)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (ψ : P ≅ pullback h s) (fP : P ⟶ Z)
    (hfP : ψ.hom ≫ pullback.fst h s = fP)
    (H : ∀ y : P, fP y ∈ Set.range i → (c : ℕ∞) ≤ Order.coheight y) :
    FibreRangeCoheight h i c s := by
  intro y hy
  have hy' : ψ.hom (ψ.inv y) = y := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  rw [← hy', coheight_openImmersion ψ.hom]
  apply H
  rw [← hfP, Scheme.Hom.comp_apply, hy']
  exact hy

/-- Open base step: the fibre statement over `s` follows from the one for the restriction of the
family to an open neighbourhood `V` of `s`.
Source: `FlatFibreGysinProofs.fibreGysin_of_openBase` (same pullback squares). -/
theorem fibreRangeCoheight_of_openBase {Z K S : Scheme.{0}} (h : Z ⟶ S) (i : K ⟶ Z) (c : ℕ)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (V : S.Opens) (s' : Spec (CommRingCat.of ℂ) ⟶ V)
    (hsV : s' ≫ V.ι = s)
    (hres : FibreRangeCoheight (h ∣_ V) (pullback.snd i (h ⁻¹ᵁ V).ι) c s') :
    FibreRangeCoheight h i c s := by
  have HV : IsPullback (h ⁻¹ᵁ V).ι (h ∣_ V) h V.ι := (isPullback_morphismRestrict h V).flip
  have H₁ : IsPullback (pullback.fst (h ∣_ V) s' ≫ (h ⁻¹ᵁ V).ι) (pullback.snd (h ∣_ V) s')
      h s := by
    have := (IsPullback.of_hasPullback (h ∣_ V) s').paste_horiz HV
    rwa [hsV] at this
  refine fibreRangeCoheight_of_iso h i c s H₁.isoPullback _ H₁.isoPullback_hom_fst ?_
  intro y hy
  apply hres y
  apply isPullback_mem_range_snd (IsPullback.of_hasPullback i (h ⁻¹ᵁ V).ι)
  rw [← Scheme.Hom.comp_apply]
  exact hy

/-- Restricting the family to the preimage of an open `V` of the base keeps flatness and the
coheight bound.
Source: `FlatFibreGysinProofs.restrictBase_facts` (same argument). -/
theorem restrictBase_flat_coheight {Z K S : Scheme.{0}} (h : Z ⟶ S) (i : K ⟶ Z)
    (hK : K ⟶ S) (hiK : i ≫ h = hK) (hflat : Flat hK) (c : ℕ)
    (hc : ∀ k, (c : ℕ∞) ≤ Order.coheight (i k)) (V : S.Opens) :
    Flat (pullback.snd i (h ⁻¹ᵁ V).ι ≫ h ∣_ V) ∧
      ∀ w, (c : ℕ∞) ≤ Order.coheight (pullback.snd i (h ⁻¹ᵁ V).ι w) := by
  refine ⟨?_, fun w => ?_⟩
  · have HV : IsPullback (h ⁻¹ᵁ V).ι (h ∣_ V) h V.ι := (isPullback_morphismRestrict h V).flip
    have HKV : IsPullback (pullback.fst i (h ⁻¹ᵁ V).ι)
        (pullback.snd i (h ⁻¹ᵁ V).ι ≫ h ∣_ V) hK V.ι := by
      have := (IsPullback.of_hasPullback i (h ⁻¹ᵁ V).ι).paste_vert HV
      rwa [hiK] at this
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) HKV hflat
  · rw [← coheight_openImmersion (h ⁻¹ᵁ V).ι, ← Scheme.Hom.comp_apply, ← pullback.condition,
      Scheme.Hom.comp_apply]
    exact hc _

/-- Line-coordinate step: given `t : S ⟶ 𝔸¹` smooth of relative dimension `n`, the fibre statement
over `s` follows from relative dimension `n`, applied to the fibre of the family over `t = t(s)`.
Source: `FlatFibreGysinProofs.fibreGysin_of_lineCoordinate` (same pullback squares);
`lineFibre_rangeCoheight`. -/
theorem fibreRangeCoheight_of_lineCoordinate (n : ℕ)
    (IH : ∀ {Z K S : Scheme.{0}} (h : Z ⟶ S) [Smooth h] (qS : S ⟶ Spec (CommRingCat.of ℂ))
      [SmoothOfRelativeDimension n qS] (i : K ⟶ Z) (hK : K ⟶ S) (_ : i ≫ h = hK)
      (_ : Flat hK) (c : ℕ) (_ : ∀ k, (c : ℕ∞) ≤ Order.coheight (i k))
      (s : Spec (CommRingCat.of ℂ) ⟶ S) (_ : s ≫ qS = 𝟙 _), FibreRangeCoheight h i c s)
    {Z K S : Scheme.{0}} (h : Z ⟶ S) [Smooth h] (qS : S ⟶ Spec (CommRingCat.of ℂ))
    (i : K ⟶ Z) (hK : K ⟶ S) (hiK : i ≫ h = hK) (hflat : Flat hK) (c : ℕ)
    (hc : ∀ k, (c : ℕ∞) ≤ Order.coheight (i k)) (s : Spec (CommRingCat.of ℂ) ⟶ S)
    (hs : s ≫ qS = 𝟙 _) (t : S ⟶ a3b2_line ℂ) (ht : t ≫ a3b2_lineToBase ℂ = qS)
    [SmoothOfRelativeDimension n t] : FibreRangeCoheight h i c s := by
  have : Smooth t := SmoothOfRelativeDimension.smooth n t
  have := hflat
  obtain ⟨c0, hc0⟩ := FlatFibreGysinProofs.line_point_eq (s ≫ t) (by rw [Category.assoc, ht, hs])
  have hiKt : i ≫ h ≫ t = hK ≫ t := by rw [← Category.assoc, hiK]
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
      (pullback.fst t (a3b2_point ℂ c0)) :=
    FlatFibreGysinProofs.pullbackMap_isPullback h t (a3b2_point ℂ c0)
  have sqK : IsPullback (pullback.fst (hK ≫ t) (a3b2_point ℂ c0)) hKc hK
      (pullback.fst t (a3b2_point ℂ c0)) :=
    FlatFibreGysinProofs.pullbackMap_isPullback hK t (a3b2_point ℂ c0)
  have : Smooth hc' := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Smooth) sqZ inferInstance
  have hflatc : Flat hKc := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Flat) sqK hflat
  have hFZ : ic ≫ pullback.fst (h ≫ t) (a3b2_point ℂ c0) =
      pullback.fst (hK ≫ t) (a3b2_point ℂ c0) ≫ i := by
    simp only [ic, a3b4a_fibreMap, pullback.map, pullback.lift_fst]
  have hcc : ∀ w, (c : ℕ∞) ≤ Order.coheight (ic w) := fun w =>
    lineFibre_rangeCoheight (h ≫ t) i (hK ≫ t) hiKt inferInstance c hc c0 (ic w)
      ⟨pullback.fst (hK ≫ t) (a3b2_point ℂ c0) w, by
        rw [← Scheme.Hom.comp_apply, ← hFZ, Scheme.Hom.comp_apply]⟩
  let sc : Spec (CommRingCat.of ℂ) ⟶ pullback t (a3b2_point ℂ c0) :=
    pullback.lift s (𝟙 _) (by rw [hc0, Category.id_comp])
  have hsc : sc ≫ pullback.snd t (a3b2_point ℂ c0) = 𝟙 _ := pullback.lift_snd _ _ _
  have hscs : sc ≫ pullback.fst t (a3b2_point ℂ c0) = s := pullback.lift_fst _ _ _
  have H := IH hc' (pullback.snd t (a3b2_point ℂ c0)) ic hKc hiKc hflatc c hcc sc hsc
  have H₁ : IsPullback (pullback.fst hc' sc ≫ pullback.fst (h ≫ t) (a3b2_point ℂ c0))
      (pullback.snd hc' sc) h s := by
    have := (IsPullback.of_hasPullback hc' sc).paste_horiz sqZ
    rwa [hscs] at this
  refine fibreRangeCoheight_of_iso h i c s H₁.isoPullback _ H₁.isoPullback_hom_fst ?_
  intro y hy
  apply H y
  exact isPullback_mem_range_snd
    (FlatFibreGysinProofs.flatFibreMap_isPullback i (h ≫ t) (hK ≫ t) hiKt (a3b2_point ℂ c0))
    _ (by rw [← Scheme.Hom.comp_apply]; exact hy)

/-- The fibre statement over a base smooth of relative dimension `n` over `ℂ`, by induction on `n`.
Source: `FlatFibreGysinProofs.fibreGysin_relDim` (same induction). -/
theorem fibreRangeCoheight_relDim (n : ℕ) :
    ∀ {Z K S : Scheme.{0}} (h : Z ⟶ S) [Smooth h] (qS : S ⟶ Spec (CommRingCat.of ℂ))
      [SmoothOfRelativeDimension n qS] (i : K ⟶ Z) (hK : K ⟶ S) (_ : i ≫ h = hK)
      (_ : Flat hK) (c : ℕ) (_ : ∀ k, (c : ℕ∞) ≤ Order.coheight (i k))
      (s : Spec (CommRingCat.of ℂ) ⟶ S) (_ : s ≫ qS = 𝟙 _), FibreRangeCoheight h i c s := by
  induction n with
  | zero =>
    intro Z K S h _ qS _ i hK hiK _ c hc s hs
    exact fibreRangeCoheight_of_etaleBase h qS i c hc s hs
  | succ n ih =>
    intro Z K S h _ qS _ i hK hiK hflat c hc s hs
    obtain ⟨V, s', t, hsV, ht, hsm⟩ := smoothBase_exists_line_coordinate_aux qS n s hs
    have := hsm
    refine fibreRangeCoheight_of_openBase h i c s V s' hsV ?_
    obtain ⟨hflatV, hcV⟩ := restrictBase_flat_coheight h i hK hiK hflat c hc V
    exact fibreRangeCoheight_of_lineCoordinate n ih (h ∣_ V) (V.ι ≫ qS)
      (pullback.snd i (h ⁻¹ᵁ V).ι) _ rfl hflatV c hcV s'
      (by rw [← Category.assoc, hsV, hs]) t ht

/-- The fibre statement over a smooth complex base.
Source: `smoothBase_exists_open_relDim_aux`, `fibreRangeCoheight_relDim`; Matsumura, *Commutative
Ring Theory* (1986), Theorem 15.1, citation not checked against the text. -/
theorem fibreRangeCoheight_of_smoothBase {Z K S : Scheme.{0}} (h : Z ⟶ S) [Smooth h]
    (qS : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth qS] (i : K ⟶ Z) (hK : K ⟶ S)
    (hiK : i ≫ h = hK) (hflat : Flat hK) (c : ℕ) (hc : ∀ k, (c : ℕ∞) ≤ Order.coheight (i k))
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) : FibreRangeCoheight h i c s := by
  obtain ⟨V, s', n, hsV, hsm⟩ := smoothBase_exists_open_relDim_aux qS s hs
  have := hsm
  refine fibreRangeCoheight_of_openBase h i c s V s' hsV ?_
  obtain ⟨hflatV, hcV⟩ := restrictBase_flat_coheight h i hK hiK hflat c hc V
  exact fibreRangeCoheight_relDim n (h ∣_ V) (V.ι ≫ qS) (pullback.snd i (h ⁻¹ᵁ V).ι) _ rfl
    hflatV c hcV s' (by rw [← Category.assoc, hsV, hs])

/-- The comparison of a supported comparison class with support forgotten is the sheaf class with
support forgotten.
Source: `ccm16_supportedComparison_forget`; definition of `comparisonSing`. -/
theorem comparisonSing_forget_supportedComparison (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (S : TopologicalSpace.Closeds (ComplexPoint X))
    (n : ℕ) (u : TopCat.Sheaf.supportH.{0, 0} (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℚ)) n) :
    comparisonSing X n (AlgebraicTopology.Singular.forgetSupport ℚ (pts X) (S : Set (ComplexPoint X)) n
      (ccm16_supportedComparison X S n u)) = ComplexPoint.forgetSupport ℚ X S n u := by
  exact (congrArg (comparisonSing X n) (ccm16_supportedComparison_forget X S n u)).trans
    (LinearEquiv.symm_apply_apply _ _)

end FlatFamilySupportedFibreClassProofs

theorem imageCycle_fibre_eq_codimensionFundamentalCycle_aux {Y : Scheme.{u}} [IsNoetherian Y]
    (J : Y.IdealSheafData) (c : ℕ) (x : Y) :
    (codimensionFundamentalCycle J c x : ℚ) =
      if Order.coheight x = c then a3b3_imageCycle J.subschemeι inferInstance x else 0 := by
  split_ifs with hx
  · rw [FlatFamilySupportedFibreClassProofs.imageCycle_subschemeι]
    exact (codimensionFundamentalCycle_coefficients J c).2 x hx
  · have h0 : codimensionFundamentalCycle J c x = 0 := by
      by_contra hne
      exact hx ((codimensionFundamentalCycle J c).property x hne)
    rw [h0, Int.cast_zero]

theorem flatFibre_imageCycle_coheight_aux {Z S : Scheme.{0}} [IsNoetherian Z]
    (h : Z ⟶ S) [Smooth h] (qS : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth qS]
    (K : Z.IdealSheafData) (hflat : Flat (K.subschemeι ≫ h)) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle K.subschemeι inferInstance).support,
      (c : ℕ∞) ≤ Order.coheight ξ)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _)
    {X : Scheme.{0}} [IsNoetherian X] (φ : X ≅ pullback h s) :
    ∀ ξ ∈ (a3b3_imageCycle (K.comap (φ.hom ≫ pullback.fst h s)).subschemeι
        inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ := by
  have hc' := (FlatFamilySupportedFibreClassProofs.imageCycle_coheight_iff_range
    K.subschemeι inferInstance c).mp hc
  have H := FlatFamilySupportedFibreClassProofs.fibreRangeCoheight_of_smoothBase h qS
    K.subschemeι _ rfl hflat c hc' s hs
  rw [FlatFamilySupportedFibreClassProofs.imageCycle_coheight_iff_range]
  intro x
  rw [← FlatFamilySupportedFibreClassProofs.coheight_openImmersion φ.hom]
  apply H
  refine ⟨pullback.snd (φ.hom ≫ pullback.fst h s) K.subschemeι
    ((K.comapIso (φ.hom ≫ pullback.fst h s)).hom x), ?_⟩
  rw [← Scheme.Hom.comp_apply, ← pullback.condition, ← Scheme.Hom.comp_apply,
    Scheme.IdealSheafData.comapIso_hom_fst_assoc, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]

theorem normalizedClass_comparison_eq_cycleClassOnCycles_aux
    (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsNoetherian X.left] (γ : AlgebraicCycle X.left ℚ) (k : ℕ)
    (hγ : ∀ ξ ∈ γ.support, (k : ℕ∞) ≤ Order.coheight ξ)
    (β : CohomologyWithSupport ℚ (pts X) (a3b4_cycleSupport X.hom γ) (2 * k))
    (hβ : a3b4_IsCycleClass X.hom γ k β)
    (Γ : codimensionCycleSubgroup X.left k)
    (hΓ : ∀ x, Order.coheight x = k → (Γ x : ℚ) = γ x) :
    comparisonSing X (2 * k) (forgetSupport ℚ (pts X) (a3b4_cycleSupport X.hom γ) (2 * k) β) =
      cycleClassOnCyclesOfComponents
        (fun x hx ↦ AlgebraicGeometry.ComplexPoint.cycleComponentSheafClass X x hx) Γ := by
  let F : X.left →₀ ℤ := compactCycleToFinsupp ((codimensionCycleInclusion X.left k) Γ)
  let b : X.left →₀ ℚ := Finsupp.mapRange (fun n : ℤ => (n : ℚ)) Int.cast_zero F
  have hbF : ∀ x, b x = (F x : ℚ) := fun x => Finsupp.mapRange_apply
  have hF : ∀ x, F x = Γ x := fun x => rfl
  have hbv : ∀ x, Order.coheight x = k → b x = γ x := fun x hx => by
    rw [hbF, hF, hΓ x hx]
  have hb : ∀ x ∈ b.support, Order.coheight x = k := fun x hx => by
    have h1 : b x ≠ 0 := Finsupp.mem_support_iff.mp hx
    rw [hbF, hF, Int.cast_ne_zero] at h1
    exact Γ.2 x h1
  have hbγ : ∀ x ∈ b.support, x ∈ γ.support := fun x hx => by
    change γ x ≠ 0
    rw [← hbv x (hb x hx)]
    exact Finsupp.mem_support_iff.mp hx
  have hsupp : F.support = b.support := by
    ext x
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hbF, Int.cast_ne_zero]
  have hβeq := MixedCodimensionCycleClass.normalized_eq_mixedWeightedClass X γ k hγ b
    hb hbγ hbv β hβ
  rw [hβeq]
  refine (FlatFamilySupportedFibreClassProofs.comparisonSing_forget_supportedComparison X
    (MixedCodimensionCycleClass.cycleClosedSupport X γ) (2 * k) _).trans ?_
  refine (MixedCodimensionCycleClass.mixedWeightedClass_forget X γ b k hb hbγ).trans ?_
  show _ = (Finsupp.linearCombination ℤ (fun x => if hx : Order.coheight x = k then
    AlgebraicGeometry.ComplexPoint.cycleComponentSheafClass X x hx else 0)) F
  rw [Finsupp.linearCombination_apply, Finsupp.sum, hsupp, ← Finset.sum_attach b.support,
    Finset.univ_eq_attach]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [dite_eq_left (hb x x.2), hbF, Int.cast_smul_eq_zsmul]

end HodgeLean.Foundations.Library.Hilbert
