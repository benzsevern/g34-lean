module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2Defs
public import HodgeLean.Adapters.NormalConeB4aGysinNormalCycles
public import HodgeLean.Adapters.NormalConeB4aGysinClass
public import HodgeLean.Adapters.NormalConeB4aGysinSupport
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2GermLifts
public import HodgeLean.Adapters.NormalConeB4aGysinSmallDeformation
public import HodgeLean.Adapters.NormalConeB4aGysinBridgeSums
public import HodgeLean.Adapters.NormalConeB4aGysinBridgeDisks
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2Weights
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2Endpoint
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2GoodFibre
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2AmbientSlice

@[expose] public section

/-! # Reformulated bridge of A3-B4a: proof obligations

One theorem with an proof per statement of `NormalConeB4aGysinBridge2.lean`. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular
open scoped Topology

theorem a3b4g_closed_immersion_affine_germ_lifts_aux
    {Z K : Scheme.{0}} (i : K ⟶ Z) [IsClosedImmersion i]
    (w : K) (n : ℕ) (xs : Fin n → K.presheaf.stalk w) :
    ∃ (U : Z.Opens) (_ : IsAffineOpen U) (hw : i w ∈ U)
      (g : Fin n → Γ(Z, U)),
      ∀ j, (i.stalkMap w) (Z.presheaf.germ U (i w) hw (g j)) = xs j :=
  a3b4g_closed_immersion_affine_germ_lifts_core i w n xs

theorem a3b4g_good_fibre_coordinates_dense_aux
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
          = IsLocalRing.maximalIdeal (K.presheaf.stalk wC.underlying) :=
  a3b4g_good_fibre_coordinates_dense_core h hq i hi hK hiK hflat c hc s r e hS he

theorem a3b4g_ambient_slice_chart_of_fibre_coordinates_aux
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
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e)
    (y : ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q))) (hy : y ∈ e.source)
    (hyS : y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)))
    (U : Z.Opens) (hU : IsAffineOpen U) (g : Fin (r + 1) → Γ(Z, U))
    (wC : ComplexPoint (Over.mk (i ≫ q))) (hw : i.base wC.underlying ∈ U)
    (hwy : a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC = a3b4_anMap (q' := q) (pullback.fst h
        (a3b2_point ℂ s)) rfl y)
    (hgℓ : ∀ z ∈ Point.overOpen (X := Over.mk q) U,
      Point.evaluate (X := Over.mk q) U (g (Fin.last r)) (z) =
        a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) h hq z) - s)
    (hg0 : ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q) i rfl
        wC) = 0)
    (hdim : ringKrullDim (K.presheaf.stalk wC.underlying ⧸
      a3b4g_familyRadical q i U g 0 wC.underlying hw) = r)
    (hgen : a3b4g_sliceIdeal q i U g 0 wC.underlying hw ⊔
      a3b4g_familyRadical q i U g 0 wC.underlying hw =
        IsLocalRing.maximalIdeal (K.presheaf.stalk wC.underlying)) :
    ∃ Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin (r + 1) → ℂ) × (Fin c → ℂ)),
      a3b4_IsHolChart q Φ ∧ a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC ∈ Φ.source ∧ Φ (a3b4_anMap
          (q := i ≫ q) (q' := q) i rfl wC) = 0 ∧
      Φ.source ⊆ Point.overOpen (X := Over.mk q) U ∧
      (∀ z ∈ Φ.source, ∀ j, (Φ z).1 j = Point.evaluate (X := Over.mk q) U (g j) (z)) ∧
      ∃ (g₀ : (Fin c → ℂ) → ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
        (V : Set (Fin c → ℂ)), IsOpen V ∧ 0 ∈ V ∧ ContinuousOn g₀ V ∧ g₀ 0 = y ∧
        (∀ v ∈ V, ((0 : Fin (r + 1) → ℂ), v) ∈ Φ.target ∧ Φ.symm (0, v) = a3b4_anMap (q' := q)
            (pullback.fst h (a3b2_point ℂ s)) rfl (g₀ v)) ∧
        ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
          HasFDerivAt (fun v => (e (g₀ v)).2) (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ)
              →L[ℂ] (Fin c → ℂ)) 0 :=
  a3b4g_ambient_slice_chart_core h hq i hi hK hiK hflat c hc s r e hS he y hy hyS U hU g wC hw hwy
    hgℓ hg0 hdim hgen

theorem a3b4g_generic_component_weights_aux
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) :
    ∃ B : Set K, IsClosed B ∧ (∀ x ∈ B, closure {x} ∉ irreducibleComponents K) ∧
      ∀ w : ComplexPoint (Over.mk (i ≫ q)), w.underlying ∉ B →
      ∀ (U : Z.Opens) {n : ℕ} (g : Fin n → Γ(Z, U)) (a : Fin n → ℂ)
        (hw : i.base w.underlying ∈ U),
        ringKrullDim (K.presheaf.stalk w.underlying) = n →
        a3b4g_sliceIdeal q i U g a w.underlying hw ⊔ nilradical (K.presheaf.stalk w.underlying) =
          IsLocalRing.maximalIdeal (K.presheaf.stalk w.underlying) →
        ∃ k : ℕ, a3b4a_gysin_sliceLength q i U g a w = k ∧
          a3b4_multiplicity q (a3b3_imageCycle i inferInstance) (a3b4_anMap (q := i ≫ q) (q' := q)
            i rfl w) = k :=
  a3b4g_generic_component_weights_core i hi

theorem a3b4g_generic_endpoint_off_exceptional_aux
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    {n : ℕ} (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin n → ℂ) × (Fin c → ℂ)))
    (hΦ : a3b4_IsHolChart q Φ) (U : Z.Opens) (g : Fin n → Γ(Z, U))
    (hΦU : Φ.source ⊆ Point.overOpen (X := Over.mk q) U)
    (hΦg : ∀ z ∈ Φ.source, ∀ j, (Φ z).1 j = Point.evaluate (X := Over.mk q) U (g j) (z))
    (ρ : ℝ) (F : C((Fin n → ℂ) × (Fin c → ℂ), ComplexPoint (Over.mk q))) (δ : ℝ) (hδ : 0 < δ)
    (hF : ∀ a : Fin n → ℂ, ‖a‖ < δ → ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ,
      (a, v) ∈ Φ.target ∧ F (a, v) = Φ.symm (a, v))
    (B : Set K) (hB : IsClosed B) (hBgen : ∀ x ∈ B, closure {x} ∉ irreducibleComponents K) :
    ∀ ε : ℝ, 0 < ε → ∃ a : Fin n → ℂ, ‖a‖ < ε ∧
      ∀ v ∈ Metric.ball (0 : Fin c → ℂ) ρ, F (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i
          inferInstance) →
        (∃ C : A3b4aGysinNormalChart q (a3b3_imageCycle i inferInstance) c, F (a, v) = C.point ∧
          ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
            HasFDerivAt (fun v' => (C.chart (F (a, v' + v))).2)
              (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0) ∧
        ∀ w : ComplexPoint (Over.mk (i ≫ q)), a3b4_anMap (q := i ≫ q) (q' := q) i rfl w = F (a, v) →
          ∃ hw : i.base w.underlying ∈ U, w.underlying ∉ B ∧
            ringKrullDim (K.presheaf.stalk w.underlying) = n ∧
            a3b4g_sliceIdeal q i U g a w.underlying hw ⊔ nilradical (K.presheaf.stalk w.underlying) =
              IsLocalRing.maximalIdeal (K.presheaf.stalk w.underlying) :=
  a3b4g_generic_endpoint_off_exceptional_core i hi c hc Φ hΦ U g hΦU hΦg ρ F δ hδ hF B hB hBgen

theorem a3b4g_normal_evaluation_weighted_point_aux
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
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e)
    (y : ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q))) (hy : y ∈ e.source)
    (hyS : y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)))
    (m : ℕ) (hmult : a3b4_multiplicity (pullback.fst h (a3b2_point ℂ s) ≫ q) (a3b3_imageCycle
        (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) y = m)
    (U : Z.Opens) (g : Fin (r + 1) → Γ(Z, U)) (wC : ComplexPoint (Over.mk (i ≫ q)))
    (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin (r + 1) → ℂ) × (Fin c → ℂ)))
    (g₀ : (Fin c → ℂ) → ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
    (V : Set (Fin c → ℂ)) (hV : IsOpen V) (h0V : 0 ∈ V) (hg₀ : ContinuousOn g₀ V)
    (hg₀0 : g₀ 0 = y)
    (hΦV : ∀ v ∈ V, ((0 : Fin (r + 1) → ℂ), v) ∈ Φ.target ∧ Φ.symm (0, v) = a3b4_anMap (q' := q)
        (pullback.fst h (a3b2_point ℂ s)) rfl (g₀ v))
    (A : Matrix (Fin c) (Fin c) ℂ) (hA : A.det ≠ 0)
    (hderiv : HasFDerivAt (fun v => (e (g₀ v)).2) (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ)
        →L[ℂ] (Fin c → ℂ)) 0)
    (N₀ : Set (ComplexPoint (Over.mk (i ≫ q)))) (hN₀ : IsOpen N₀) (hwN₀ : wC ∈ N₀)
    (hcons : ∀ N : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N → wC ∈ N → N ⊆ N₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ →
        ∃ T : Finset (ComplexPoint (Over.mk (i ≫ q))),
          (∀ w, w ∈ T ↔ w ∈ N ∧ ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫
              q) (q' := q) i rfl w) = a j) ∧
          ∑ w ∈ T, a3b4a_gysin_sliceLength q i U g a w = m)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hiso : ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ, Φ.symm (0, v) ∈ a3b4_cycleSupport q
        (a3b3_imageCycle i inferInstance) → v = 0)
    (N₁ : Set (ComplexPoint (Over.mk (i ≫ q)))) (hN₁ : IsOpen N₁) (hwN₁ : wC ∈ N₁)
    (hident : ∀ N : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N → wC ∈ N → N ⊆ N₁ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ →
        ∃ E : {w : ComplexPoint (Over.mk (i ≫ q)) //
            w ∈ N ∧ ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q)
                i rfl w) = a j} ≃
          {v : Fin c → ℂ // v ∈ Metric.ball 0 ρ ∧ (a, v) ∈ Φ.target ∧
            Φ.symm (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i inferInstance)},
          ∀ w, Φ.symm (a, (E w).1) = a3b4_anMap (q := i ≫ q) (q' := q) i rfl w.1)
    (F : C((Fin (r + 1) → ℂ) × (Fin c → ℂ), ComplexPoint (Over.mk q))) (δ : ℝ) (hδ : 0 < δ)
    (hF : ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ → ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ,
      (a, v) ∈ Φ.target ∧ F (a, v) = Φ.symm (a, v))
    (hsel : ∀ ε : ℝ, 0 < ε → ∃ a : Fin (r + 1) → ℂ, ‖a‖ < ε ∧
      ∀ v ∈ Metric.ball (0 : Fin c → ℂ) ρ, F (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i
          inferInstance) →
        (∃ C : A3b4aGysinNormalChart q (a3b3_imageCycle i inferInstance) c, F (a, v) = C.point ∧
          ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
            HasFDerivAt (fun v' => (C.chart (F (a, v' + v))).2)
              (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0) ∧
        ∀ w : ComplexPoint (Over.mk (i ≫ q)), a3b4_anMap (q := i ≫ q) (q' := q) i rfl w = F (a, v) →
          ∃ k : ℕ, a3b4a_gysin_sliceLength q i U g a w = k ∧
            a3b4_multiplicity q (a3b3_imageCycle i inferInstance) (a3b4_anMap (q := i ≫ q) (q' := q)
              i rfl w) = k) :
    letI := a3b4a_gysin_ambient_smooth h hq
    let γs := a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)
    let qs := pullback.fst h (a3b2_point ℂ s) ≫ q
    let S := a3b4_cycleSupport qs γs
    relativeCohomologyEquivDualHomology ℚ _ (2 * c)
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_neighborhoodPairMap (flattenedSupportNeighborhood (Fin r → ℂ) c e y hy) S)
        (relativeCohomologyMap ℚ (2 * c)
          (a3b4_supportPairMap
            (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
            S (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))
            (fun y hy => (a3b4a_gysin_fibre_support q i h hK hiK s y).mp hy))
          (a3b4a_gysin_fundamentalClass q i c hc)))
      (flattenedSupportNormalClass (Fin r → ℂ) c e y hy S hS ((hS y hy).mp hyS)) =
        a3b4_multiplicity qs γs y := by
  classical
  letI := a3b4a_gysin_ambient_smooth h hq
  let γ := a3b3_imageCycle i inferInstance
  let γs := a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)
  let qs := pullback.fst h (a3b2_point ℂ s) ≫ q
  let S := a3b4_cycleSupport qs γs
  let T := a3b4_cycleSupport q γ
  let β := a3b4a_gysin_fundamentalClass q i c hc
  have hβ := a3b4a_gysin_fundamentalClass_normalized q i c hc
  have hzero : ‖(0 : Fin (r + 1) → ℂ)‖ < δ := by simpa only [norm_zero] using hδ
  have hisoF : ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ, F (0, v) ∈ T → v = 0 := by
    intro v hv hs
    rw [(hF 0 hzero v hv).2] at hs
    exact hiso v hv hs
  obtain ⟨ε, hε, heval⟩ := a3b4a_gysin_small_transverse_deformation_evaluation γ c F ρ hρ
    hisoF β hβ
  let N := N₀ ∩ N₁
  have hN : IsOpen N := hN₀.inter hN₁
  have hwN : wC ∈ N := ⟨hwN₀, hwN₁⟩
  obtain ⟨δ₀, hδ₀, hcon⟩ := hcons N hN hwN (fun _ hx => hx.1)
  obtain ⟨δ₁, hδ₁, hid⟩ := hident N hN hwN (fun _ hx => hx.2)
  obtain ⟨a, ha, hat⟩ := hsel (min δ (min ε (min δ₀ δ₁)))
    (lt_min hδ (lt_min hε (lt_min hδ₀ hδ₁)))
  have haδ : ‖a‖ < δ := lt_of_lt_of_le ha (min_le_left _ _)
  have haε : ‖a‖ < ε := lt_of_lt_of_le ha ((min_le_right _ _).trans (min_le_left _ _))
  have ha₀ : ‖a‖ < δ₀ := lt_of_lt_of_le ha
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha₁ : ‖a‖ < δ₁ := lt_of_lt_of_le ha
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨P, hP, hsum⟩ := hcon a ha₀
  obtain ⟨E, hE⟩ := hid a ha₁
  obtain ⟨Q, hQball, hQ, hQeval⟩ := heval a haε (fun v hv hs => (hat v hv hs).1)
  have htar (v : Fin c → ℂ) :
      (v ∈ Metric.ball 0 ρ ∧ (a, v) ∈ Φ.target ∧ Φ.symm (a, v) ∈ T) ↔ v ∈ Q := by
    constructor
    · rintro ⟨hv, _, hs⟩
      apply (hQ v hv).mp
      rw [(hF a haδ v (Metric.ball_subset_closedBall hv)).2]
      exact hs
    · intro hv
      have hb := hQball hv
      refine ⟨hb, (hF a haδ v (Metric.ball_subset_closedBall hb)).1, ?_⟩
      rw [← (hF a haδ v (Metric.ball_subset_closedBall hb)).2]
      exact (hQ v hb).mpr hv
  let EP : P ≃ Q := (Equiv.subtypeEquivRight hP).trans
    (E.trans (Equiv.subtypeEquivRight htar))
  have hEP (w : P) : Φ.symm (a, (EP w).1) =
      a3b4_anMap (q := i ≫ q) (q' := q) i rfl w.1 := hE _
  have hweights (w : P) : ∃ k : ℕ,
      a3b4a_gysin_sliceLength q i U g a w.1 = k ∧
        a3b4_multiplicity q γ (F (a, (EP w).1)) = k := by
    let v := (EP w).1
    have hv : v ∈ Metric.ball 0 ρ := hQball (EP w).2
    have hsup : F (a, v) ∈ T := (hQ v hv).mpr (EP w).2
    have hfv : F (a, v) = Φ.symm (a, v) := (hF a haδ v (Metric.ball_subset_closedBall hv)).2
    obtain ⟨k, hk, hmult⟩ := (hat v hv hsup).2 w.1 ((hEP w).symm.trans hfv.symm)
    refine ⟨k, hk, ?_⟩
    rw [hfv, hEP w]
    exact hmult
  have hsumn : ∑ w : P, a3b4a_gysin_sliceLength q i U g a w.1 = m := by
    simpa only [Finset.sum_coe_sort] using hsum
  have hsumQ : ∑ v : Q, a3b4_multiplicity q γ (F (a, v.1)) = m :=
    a3b4a_gysin_sum_weights_of_length_equiv EP
      (fun w => a3b4a_gysin_sliceLength q i U g a w.1)
      (fun v => a3b4_multiplicity q γ (F (a, v.1))) m hsumn hweights
  let f := a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl
  let F₀ : C((Fin c → ℂ), ComplexPoint (Over.mk q)) :=
    ⟨fun v => F (0, v), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨z, hz, hclass⟩ := a3b4a_gysin_disk_image_normalClass e S T hS y hy hyS
    f.hom (fun y hy => (a3b4a_gysin_fibre_support q i h hK hiK s y).mp hy)
    g₀ V hV h0V hg₀ hg₀0 A hA hderiv F₀ ρ hρ
    (by
      intro v hv
      exact ((hF 0 hzero v (Metric.ball_subset_closedBall hv.2)).2).trans (hΦV v hv.1).2)
    (fun v hv hs => hisoF v (Metric.ball_subset_closedBall hv) hs)
  have hvalue := (hQeval z hz).trans hsumQ
  dsimp only
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap,
    relativeCohomologyEquivDualHomology_relativeCohomologyMap]
  rw [hmult]
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap, hclass] at hvalue
  exact hvalue

end HodgeLean.Adapters
