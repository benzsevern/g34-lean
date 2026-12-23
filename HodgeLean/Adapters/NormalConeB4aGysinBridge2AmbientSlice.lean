module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2SliceChart
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2SliceDisk

@[expose] public section

/-! # Reformulated bridge of A3-B4a: the ambient slice chart

The proof of S2b. The tangent data of the slice coordinates (`a3b4g_slice_tangent`), the ambient
chart with the slice coordinates as first coordinates (`a3b4g_slice_chart_exists`) and the normal
disk of that chart (`a3b4g_slice_normal_disk`).
Source: Grauert–Remmert, *Coherent Analytic Sheaves*, §1.1.5 and §2.2; Serre, *Géométrie
algébrique et géométrie analytique*, §2. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry IsLocalRing Point Topology Filter

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ambient slice chart. -/
theorem a3b4g_ambient_slice_chart_core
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
              →L[ℂ] (Fin c → ℂ)) 0 := by
  classical
  haveI : IsClosedImmersion i := hi
  haveI : Smooth q := a3b4a_gysin_ambient_smooth h hq
  haveI : Smooth (pullback.fst h (a3b2_point ℂ s) ≫ q) := by
    rw [← a3b4a_fibre_snd h hq s]
    infer_instance
  obtain ⟨-, ⟨U', F, hxU', hF0, D, hFD, hD⟩, hG'⟩ := a3b4g_slice_tangent h hq i hi hK hiK c s r e
    hS he y hy hyS U g wC hw hwy hgℓ hg0 hgen
  obtain ⟨Φ, hΦ, hxΦ, hΦ0, hΦU, hΦg⟩ := a3b4g_slice_chart_exists h hq i hi hK hiK c s r e
    hS he y hy hyS U g wC hw hwy hgℓ hg0 hgen
  let pZ := pullback.fst h (a3b2_point ℂ s)
  let qs := pZ ≫ q
  let Xs := Over.mk qs
  let XZ := Over.mk q
  let jZ : Xs ⟶ XZ := Over.homMk pZ rfl
  letI : LocallyOfFiniteType XZ.hom := ‹LocallyOfFiniteType q›
  letI : QuasiCompact XZ.hom := ‹QuasiCompact q›
  letI : IsSeparated XZ.hom := ‹IsSeparated q›
  letI : Smooth XZ.hom := ‹Smooth q›
  letI : Smooth Xs.hom := ‹Smooth qs›
  letI : LocallyOfFiniteType Xs.hom := inferInstanceAs (LocallyOfFiniteType qs)
  letI : QuasiCompact Xs.hom := inferInstanceAs (QuasiCompact qs)
  letI : IsSeparated Xs.hom := inferInstanceAs (IsSeparated qs)
  have hxwC : a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC = Point.map jZ y := hwy
  have hxΦ' : Point.map jZ y ∈ Φ.source := by rw [← hxwC]; exact hxΦ
  have hΦ0' : Φ (Point.map jZ y) = 0 := by rw [← hxwC]; exact hΦ0
  have hlast : ∀ z : ComplexPoint Xs, Point.map jZ z ∈ Φ.source →
      (Φ (Point.map jZ z)).1 (Fin.last r) = 0 := by
    intro z hz
    rw [hΦg _ hz, hgℓ _ (hΦU hz)]
    exact sub_eq_zero.mpr (a3b4a_lineCoord_fibre h hq s z)
  have hey : (e y).2 = 0 := (hS y hy).mp hyS
  have hv₀t : e y ∈ e.target := e.map_source hy
  have hinlc : ContinuousAt (fun u : Fin r → ℂ => ((u, (0 : Fin c → ℂ)) : _ × _)) (e y).1 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hyv : ((e y).1, (0 : Fin c → ℂ)) = e y := Prod.ext rfl hey.symm
  have hγc : ContinuousAt (fun u : Fin r → ℂ => Point.map jZ (e.symm (u, 0))) (e y).1 :=
    (Point.continuous_map jZ).continuousAt.comp
      ((e.continuousAt_symm (by rw [hyv]; exact hv₀t)).comp hinlc)
  have hγΦ : ∀ᶠ u in 𝓝 (e y).1, Point.map jZ (e.symm (u, 0)) ∈ Φ.source :=
    hγc.preimage_mem_nhds (Φ.open_source.mem_nhds (by
      change Point.map jZ (e.symm ((e y).1, 0)) ∈ Φ.source
      rw [hyv, e.left_inv hy]
      exact hxΦ'))
  have hG'Φ : Function.Injective (fderiv ℂ (fun u (k : Fin r) =>
      (Φ (Point.map jZ (e.symm (u, 0)))).1 k.castSucc) (e y).1) := by
    have heq : (fun u (k : Fin r) => (Φ (Point.map jZ (e.symm (u, 0)))).1 k.castSucc) =ᶠ[𝓝 (e y).1]
        (fun u (k : Fin r) => Point.evaluate (X := XZ) U (g k.castSucc)
          (Point.map jZ (e.symm (u, 0)))) := by
      filter_upwards [hγΦ] with u hu
      funext k
      exact hΦg _ hu _
    rw [heq.fderiv_eq]
    exact hG'
  obtain ⟨g₀, V, hV, h0V, hg₀c, hg₀0, hΦV, A, hA, hderiv⟩ :=
    a3b4g_slice_normal_disk Xs XZ jZ e he y hy hey Φ hΦ hxΦ' hΦ0' hlast U' F hxU' D hD hFD hG'Φ
  exact ⟨Φ, hΦ, hxΦ, hΦ0, hΦU, hΦg, g₀, V, hV, h0V, hg₀c, hg₀0, hΦV, A, hA, hderiv⟩

end HodgeLean.Adapters
