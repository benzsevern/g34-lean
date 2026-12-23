module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2GoodLocus
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2PointCoordinates
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2RegularWeights
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2FibreSlice
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2LineParameter
public import HodgeLean.Adapters.NormalConeB4aGysinSupport

@[expose] public section

/-! # Reformulated bridge of A3-B4a: good fibre coordinates on a dense locus

The proof of S2a. On the special fibre `K_s ⊂ Z_s`, the support points of `[K_s]` over which
`K_s` is near the point a smooth scheme of dimension `r`, away from the exceptional set of the
generic weights of `K_s`, are dense in the chart. At such a point the coordinates of a chart of
the smooth piece, lifted to `Z`, together with the family parameter `t − s`, form a regular
sequence on `𝒪_{K,w}` whose slice length is the multiplicity of `[K_s]`; modulo the radical of
`(t − s)` they generate the maximal ideal of the `r`-dimensional local ring of `(K_s)_red`.
Source: Fulton, *Intersection Theory*, Lemma A.7.1 and Example 7.1.10; Matsumura, *Commutative
Ring Theory*, Theorems 17.4 and 23.1; Hartshorne, *Algebraic Geometry*, Theorem I.5.3. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry IsLocalRing RingTheory.Sequence

/-- Germs of pullbacks along equal morphisms agree. -/
theorem a3b4g_germ_app_congr {X Y : Scheme.{0}} {u v : X ⟶ Y} (huv : u = v) (U : Y.Opens)
    (x : X) (hu : u x ∈ U) (hv : v x ∈ U) (σ : Γ(Y, U)) :
    X.presheaf.germ (u ⁻¹ᵁ U) x hu (u.app U σ) = X.presheaf.germ (v ⁻¹ᵁ U) x hv (v.app U σ) := by
  subst huv
  rfl

/-- The germ of the pullback of a restricted global section is the germ of the pulled back
global section. -/
theorem a3b4g_germ_app_appLE {K Z L : Scheme.{0}} (i : K ⟶ Z) (h : Z ⟶ L) (U : Z.Opens) (w : K)
    (hw : i w ∈ U) (t : Γ(L, ⊤)) :
    K.presheaf.germ (i ⁻¹ᵁ U) w hw (i.app U (h.appLE ⊤ U le_top t)) =
      K.presheaf.germ ⊤ w trivial ((i ≫ h).appTop t) := by
  have h1 : h.appLE ⊤ U le_top t = Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (h.appTop t) :=
    rfl
  have h2 : i.app U (Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (h.appTop t)) =
      K.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ U ≤ ⊤)).op (i.app ⊤ (h.appTop t)) := by
    have := congrArg (fun φ => φ (h.appTop t))
      (congrArg CommRingCat.Hom.hom (i.naturality (homOfLE (le_top : U ≤ ⊤)).op))
    exact this
  rw [h1, h2]
  exact TopCat.Presheaf.germ_res_apply K.presheaf (homOfLE (le_top : i ⁻¹ᵁ U ≤ ⊤)) w hw _

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Good fibre coordinates on a dense locus. -/
theorem a3b4g_good_fibre_coordinates_dense_core
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) (r : ℕ)
    (e : OpenPartialHomeomorph
      (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
      ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ↔
        (e y).2 = 0)
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e) :
    ∃ G : Set (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q))),
      G ⊆ e.source ∩ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
        (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ∧
      e.source ∩ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
        (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ⊆ closure G ∧
      ∀ y ∈ G, ∃ (U : Z.Opens) (_ : IsAffineOpen U) (g : Fin (r + 1) → Γ(Z, U))
        (wC : ComplexPoint (Over.mk (i ≫ q))) (hw : i.base wC.underlying ∈ U),
        a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC = a3b4_anMap (q' := q) (pullback.fst h
            (a3b2_point ℂ s)) rfl y ∧
        (∀ z ∈ Point.overOpen (X := Over.mk q) U,
          Point.evaluate (X := Over.mk q) U (g (Fin.last r)) (z) =
            a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) h hq z) - s) ∧
        (∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC)
            = 0) ∧
        RingTheory.Sequence.IsRegular (K.presheaf.stalk wC.underlying)
          (a3b4a_gysin_sliceSequence q i U g 0 wC.underlying hw) ∧
        (∃ m : ℕ, a3b4a_gysin_sliceLength q i U g 0 wC = m ∧
          a3b4_multiplicity (pullback.fst h (a3b2_point ℂ s) ≫ q) (a3b3_imageCycle (a3b4a_fibreMap
              i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) y = m) ∧
        ringKrullDim (K.presheaf.stalk wC.underlying ⧸
          a3b4g_familyRadical q i U g 0 wC.underlying hw) = r ∧
        a3b4g_sliceIdeal q i U g 0 wC.underlying hw ⊔ a3b4g_familyRadical q i U g 0 wC.underlying hw
          = IsLocalRing.maximalIdeal (K.presheaf.stalk wC.underlying) := by
  classical
  haveI : IsClosedImmersion i := hi
  haveI : Flat hK := hflat
  haveI : IsLocallyNoetherian K := LocallyOfFiniteType.isLocallyNoetherian i
  haveI : CompactSpace K := (quasiCompact_iff_compactSpace i).1 inferInstance
  haveI : IsNoetherian K := {}
  haveI : IsNoetherian (pullback h (a3b2_point ℂ s)) := a3b4a_fibre_isNoetherian h s
  haveI : IsNoetherian (pullback hK (a3b2_point ℂ s)) := a3b4a_fibre_isNoetherian hK s
  let pZ := pullback.fst h (a3b2_point ℂ s)
  let pK := pullback.fst hK (a3b2_point ℂ s)
  let is := a3b4a_fibreMap i h hK hiK s
  let qs := pZ ≫ q
  haveI : IsClosedImmersion is := a3b4a_gysin_fibreMap_isClosedImmersion i h hK hiK s
  have hcomm : is ≫ pZ = pK ≫ i := by
    simp only [is, pZ, pK, a3b4a_fibreMap, pullback.map, pullback.lift_fst]
  let X := Over.mk (is ≫ qs)
  let Y := Over.mk qs
  let fs : X ⟶ Y := Over.homMk is rfl
  haveI : Mono fs := Over.mono_of_mono_left fs
  haveI : IsClosedImmersion fs.left := inferInstanceAs (IsClosedImmersion is)
  haveI : IsNoetherian X.left := inferInstanceAs (IsNoetherian (pullback hK (a3b2_point ℂ s)))
  haveI : LocallyOfFiniteType X.hom := inferInstanceAs (LocallyOfFiniteType (is ≫ qs))
  haveI : QuasiCompact X.hom := inferInstanceAs (QuasiCompact (is ≫ qs))
  haveI : IsSeparated X.hom := inferInstanceAs (IsSeparated (is ≫ qs))
  haveI : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType qs)
  haveI : QuasiCompact Y.hom := inferInstanceAs (QuasiCompact qs)
  haveI : IsSeparated Y.hom := inferInstanceAs (IsSeparated qs)
  have hfinj : Function.Injective (Point.map fs) := ComplexPoint.map_injective_of_mono fs
  have hrange : a3b4_cycleSupport qs (a3b3_imageCycle is (a3b4a_fibre_isNoetherian h s)) =
      Set.range (Point.map fs) := by
    rw [a3b4a_gysin_imageCycle_support]
    exact (ComplexPoint.range_map_of_closedImmersion fs).symm
  have hS' : ∀ y ∈ e.source, y ∈ Set.range (Point.map fs) ↔ (e y).2 = 0 := by
    rw [← hrange]
    exact hS
  obtain ⟨Bs, hBs, hBsgen, hweights⟩ := a3b4g_generic_component_weights_regular (q := qs) is
    inferInstance
  obtain ⟨G, hGsub, hGdense, hG⟩ := a3b4g_good_locus_dense X Y fs hfinj e he hS' Bs hBs hBsgen
  refine ⟨G, by rw [hrange]; exact hGsub, by rw [hrange]; exact hGdense, fun y hyG => ?_⟩
  obtain ⟨P, hPs, hPl, ψ, hψi, hψ, xP, hy, hB⟩ := hG y hyG
  set w' := Point.map ψ xP with hw'
  obtain ⟨U, hU, hwU, g', hg'0, hdim', hgen'⟩ := a3b4g_piece_point_coordinates (q := q) (is ≫ pZ)
    (Q := is ≫ qs) (Category.assoc _ _ _) P (n := r) ψ hψ xP
  -- the point of `K`
  have hpK : pK ≫ i ≫ q = is ≫ qs := by
    rw [← Category.assoc, ← hcomm, Category.assoc]
  let kK : X ⟶ Over.mk (i ≫ q) := Over.homMk pK hpK
  let wC : ComplexPoint (Over.mk (i ≫ q)) := Point.map kK w'
  have hwK : i.base wC.underlying ∈ U := by
    change (pK ≫ i).base w'.underlying ∈ U
    rw [← hcomm]
    exact hwU
  have hmapC : ∀ z, Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ Over.mk q) (Point.map kK z) =
      Point.map (Over.homMk (is ≫ pZ) (Category.assoc _ _ _) : X ⟶ Over.mk q) z := by
    intro z
    change z ≫ kK ≫ _ = z ≫ _
    congr 1
    ext
    simp [kK, hcomm]
  have hmapY : ∀ z, Point.map (Over.homMk pZ rfl : Y ⟶ Over.mk q) (Point.map fs z) =
      Point.map (Over.homMk (is ≫ pZ) (Category.assoc _ _ _) : X ⟶ Over.mk q) z := by
    intro z
    change z ≫ fs ≫ _ = z ≫ _
    congr 1
  have hwy : a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC =
      a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl y := by
    change Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ Over.mk q) (Point.map kK w') =
      Point.map (Over.homMk pZ rfl : Y ⟶ Over.mk q) y
    rw [← hy, hmapC, hmapY]
  -- the local rings of `K` and of the special fibre
  let A := K.presheaf.stalk wC.underlying
  let B := (pullback hK (a3b2_point ℂ s)).presheaf.stalk w'.underlying
  letI : Algebra A B := (pK.stalkMap w'.underlying).hom.toAlgebra
  have hφ : Function.Surjective (algebraMap A B) :=
    a3b4g_fibre_stalkMap_surjective hK s w'.underlying
  let τ : A := K.presheaf.germ ⊤ wC.underlying trivial (hK.appTop (a3b4g_lineParameter s))
  have hker : RingHom.ker (algebraMap A B) = Ideal.span {τ} :=
    a3b4g_fibre_stalkMap_ker hK s w'.underlying
  have hτ : IsSMulRegular A τ := a3b4g_lineParameter_isSMulRegular hK s _
  let gr : Γ(Z, U) := h.appLE ⊤ U le_top (a3b4g_lineParameter s)
  let g : Fin (r + 1) → Γ(Z, U) := Fin.snoc g' gr
  let xs : List A := List.ofFn fun k : Fin r => K.presheaf.germ (i ⁻¹ᵁ U) wC.underlying hwK
    (i.app U (g' k - a3b4a_gysin_sectionConst q U 0))
  have hlast : K.presheaf.germ (i ⁻¹ᵁ U) wC.underlying hwK
      (i.app U (gr - a3b4a_gysin_sectionConst q U 0)) = τ := by
    rw [map_zero, sub_zero, a3b4g_germ_app_appLE i h U _ hwK, hiK]
  have hlist : a3b4a_gysin_sliceSequence q i U g 0 wC.underlying hwK = xs ++ [τ] := by
    rw [a3b4a_gysin_sliceSequence, List.ofFn_succ', List.concat_eq_append]
    simp only [g, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply]
    rw [hlast]
  have hws : is.base w'.underlying ∈ pZ ⁻¹ᵁ U := hwU
  let gs : Fin r → Γ(pullback h (a3b2_point ℂ s), pZ ⁻¹ᵁ U) := fun k => pZ.app U (g' k)
  have hseq_s : a3b4a_gysin_sliceSequence qs is (pZ ⁻¹ᵁ U) gs 0 w'.underlying hws =
      a3b4a_gysin_sliceSequence q (is ≫ pZ) U g' 0 w'.underlying hwU := by
    simp only [a3b4a_gysin_sliceSequence, Pi.zero_apply, map_zero, sub_zero]
    rfl
  have hmapxs : xs.map (algebraMap A B) =
      a3b4a_gysin_sliceSequence qs is (pZ ⁻¹ᵁ U) gs 0 w'.underlying hws := by
    rw [hseq_s]
    simp only [xs, a3b4a_gysin_sliceSequence, List.map_ofFn, Pi.zero_apply, map_zero, sub_zero]
    congr 1
    funext k
    change pK.stalkMap w'.underlying (K.presheaf.germ (i ⁻¹ᵁ U) (pK w'.underlying) hwK
      (i.app U (g' k))) = _
    rw [Scheme.Hom.germ_stalkMap_apply]
    exact a3b4g_germ_app_congr (u := pK ≫ i) (v := is ≫ pZ) hcomm.symm U w'.underlying _ _ _
  have hslice_s : a3b4g_sliceIdeal qs is (pZ ⁻¹ᵁ U) gs 0 w'.underlying hws =
      a3b4g_sliceIdeal q (is ≫ pZ) U g' 0 w'.underlying hwU := by
    rw [a3b4g_sliceIdeal, a3b4g_sliceIdeal, hseq_s]
  obtain ⟨hregs, k, hks, hmk⟩ := hweights w' hB (pZ ⁻¹ᵁ U) gs 0 hws hdim'
    (by rw [hslice_s]; exact hgen')
  obtain ⟨hregA, hlenA, hdimA, hgenA⟩ := a3b4g_family_slice_of_fibre hφ τ hker hτ xs
    (by rw [List.length_ofFn]; exact hdim')
    (by rw [hmapxs, ← a3b4g_sliceIdeal, hslice_s]; exact hgen')
    (by rw [hmapxs]; exact hregs)
  have hfam : a3b4g_familyRadical q i U g 0 wC.underlying hwK = (Ideal.span {τ}).radical := by
    rw [a3b4g_familyRadical]
    simp only [g, Fin.snoc_last, Pi.zero_apply]
    rw [hlast]
  refine ⟨U, hU, g, wC, hwK, hwy, ?_, ?_, ?_, ⟨k, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    simp only [g, Fin.snoc_last]
    exact a3b4g_evaluate_lineSection h hq s U z hz
  · intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [g, Fin.snoc_last]
      rw [a3b4g_evaluate_lineSection h hq s U _ hwK, hwy, a3b4a_lineCoord_fibre, sub_self]
    · simp only [g, Fin.snoc_castSucc]
      change Point.evaluate U (g' k)
        (Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ Over.mk q) (Point.map kK w')) = 0
      rw [hmapC]
      exact hg'0 k
  · rw [hlist]
    exact hregA
  · simp only [a3b4a_gysin_sliceLength, hwK, ↓reduceDIte]
    rw [hlist, hlenA, hmapxs, ← hks]
    simp only [a3b4a_gysin_sliceLength, hws, ↓reduceDIte]
    rfl
  · rw [← hy]
    exact hmk
  · rw [hfam]
    simp only [xs, List.length_ofFn] at hdimA
    exact hdimA
  · rw [hfam, a3b4g_sliceIdeal, hlist]
    exact hgenA

end HodgeLean.Adapters
