module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreVertical
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMatchedCrossingsDefs
public import HodgeLean.Foundations.Library.Families.TentRoundSmoothing

import all HodgeLean.Foundations.Program.G34Native.RetainedCoverComparisonProofs
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cExtension
import HodgeLean.Foundations.Library.Families.CompactChartTransport
import HodgeLean.Foundations.Library.Hurwitz.CoveringHomotopyHomeomorph
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cLocalCharts
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cFlatPaths
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Algebra.Module.LocallyConvex

public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Families
open Filter Manifold Set Topology
open scoped Manifold ContDiff Topology

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold b3Forms_isManifold_real

namespace HodgeLean.Foundations.Program.G34Native.OrientedTentLift

open MarkedFullBaseChart (position)
open MarkedFullBaseGlobalSheet (centreCover radius)
open MarkedFullBaseMatchedCrossings (IsOrientedC1)

private theorem lift_cylinder_extension
    {U C D X : Type} [TopologicalSpace U] [TopologicalSpace C]
    [TopologicalSpace D] [TopologicalSpace X] [T1Space C] [T2Space X]
    [CompactSpace D] [T2Space D]
    (ι : U → C) (hi : IsOpenEmbedding ι) (hdense : DenseRange ι)
    (hfin : (range ι)ᶜ.Finite) (hgood : ∀ x : C, b4cov_GoodPoint x)
    (j : C(unitInterval × U, D)) (f : C(unitInterval × C, X))
    (k : C(D, X)) (hp : ∀ t u, k (j (t, u)) = f (t, ι u))
    (hkfin : ∀ x, (k ⁻¹' {x}).Finite) :
    ∃ e : C(unitInterval × C, D),
      (∀ t u, e (t, ι u) = j (t, u)) ∧ ∀ t x, k (e (t, x)) = f (t, x) := by
  let J : unitInterval × U → unitInterval × C := Prod.map id ι
  have hJopen : IsOpenEmbedding J := IsOpenEmbedding.id.prodMap hi
  have hJdense : DenseRange J := by
    change Dense (range J)
    rw [dense_iff_closure_eq, show range J = univ ×ˢ range ι from by
      ext ⟨t,x⟩
      exact ⟨fun ⟨⟨s,u⟩, h⟩ ↦ ⟨mem_univ _, u, congrArg Prod.snd h⟩,
        fun ⟨_, u, hu⟩ ↦ ⟨(t,u), Prod.ext rfl hu⟩⟩, closure_prod_eq]
    rw [closure_univ, hdense.closure_eq, univ_prod_univ]
  have hJ : IsDenseInducing J := ⟨hJopen.isEmbedding.isInducing, hJdense⟩
  have hlim (q : unitInterval × C) : ∃ y, Tendsto j (comap J (𝓝 q)) (𝓝 y) := by
    rcases q with ⟨t,x⟩
    by_cases hx : x ∈ range ι
    · obtain ⟨u, rfl⟩ := hx
      refine ⟨j (t,u), ?_⟩
      change Tendsto j (comap J (𝓝 (J (t,u)))) _
      rw [← hJ.nhds_eq_comap]
      exact j.continuous.continuousAt
    · haveI := hJ.comap_nhds_neBot (t,x)
      refine (b6m_connected_filter_finite_fibre (map j (comap J (𝓝 (t,x)))) ?_
        k k.continuous (f (t,x)) (hkfin _) ?_).imp (fun _ hy ↦ hy.2)
      · intro V hV
        obtain ⟨N, hN, hNV⟩ := mem_comap.mp (show j ⁻¹' V ∈ comap J (𝓝 (t,x)) from hV)
        rw [nhds_prod_eq] at hN
        obtain ⟨T, hT, W, hW, hTW⟩ := mem_prod_iff.mp hN
        letI : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
        obtain ⟨S, ⟨hS, hSc⟩, hST⟩ := (LocallyPathConnectedSpace.path_connected_basis t).mem_iff.mp hT
        have hW' : ι ⁻¹' W ∈ comap ι (𝓝 x) := mem_comap.mpr ⟨W, hW, Subset.rfl⟩
        obtain ⟨R, hR, hRc, hRW⟩ := b6m_puncture_connected_filter ι hi hfin x hx (hgood x) _ hW'
        obtain ⟨W', hW', hW'R⟩ := mem_comap.mp hR
        have hSR : S ×ˢ R ∈ comap J (𝓝 (t,x)) := by
          apply mem_comap.mpr
          refine ⟨S ×ˢ W', ?_, fun z hz ↦ ⟨hz.1, hW'R hz.2⟩⟩
          rw [nhds_prod_eq]
          exact prod_mem_prod hS hW'
        refine ⟨j '' (S ×ˢ R), image_mem_map hSR,
          ((IsPathConnected.isConnected hSc).isPreconnected.prod hRc).image j j.continuous.continuousOn, ?_⟩
        exact image_subset_iff.mpr fun z hz ↦ hNV (hTW ⟨hST hz.1, hRW hz.2⟩)
      · rw [tendsto_map'_iff]
        rw [show k ∘ j = f ∘ J from funext fun z ↦ hp z.1 z.2]
        exact f.continuous.continuousAt.tendsto.comp tendsto_comap
  let e : C(unitInterval × C, D) := ⟨hJ.extend j, hJ.continuous_extend hlim⟩
  have hei (t : unitInterval) (u : U) : e (t, ι u) = j (t,u) :=
    hJ.extend_eq j.continuous (t,u)
  have heq : k ∘ e = f := hJdense.equalizer (k.continuous.comp e.continuous) f.continuous (by
    funext z
    exact (congrArg k (hei z.1 z.2)).trans (hp z.1 z.2))
  exact ⟨e, hei, fun t x ↦ congrFun heq (t,x)⟩

private theorem lift_sphere_cylinder {G : Type} [Group G] [Finite G] {r : ℕ}
    (C D : GaloisCurveCover G r) (e : C.C ≃ₜ D.C)
    (H : unitInterval × OnePoint ℂ ≃ₜ unitInterval × OnePoint ℂ)
    (hfst : ∀ t z, (H (t,z)).1 = t)
    (hzero : ∀ x, (H (0,C.map x)).2 = D.map (e x))
    (hmarks : ∀ t j, (H (t,C.branch j)).2 = D.branch j) :
    ∃ F : C.C ≃ₜ D.C,
      Nonempty (ContinuousMap.Homotopy (⟨e, e.continuous⟩ : C(C.C,D.C)) ⟨F,F.continuous⟩) ∧
      ∀ x, D.map (F x) = (H (1,C.map x)).2 := by
  let h (t : unitInterval) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    { toFun := fun z ↦ (H (t,z)).2
      invFun := fun z ↦ (H.symm (t,z)).2
      left_inv := fun z ↦ by
        change (H.symm (t, (H (t,z)).2)).2 = z
        have hp : (t, (H (t,z)).2) = H (t,z) := Prod.ext (hfst t z).symm rfl
        rw [hp, H.symm_apply_apply]
      right_inv := fun z ↦ by
        have he := congrArg Prod.fst (H.apply_symm_apply (t,z))
        rw [show H (H.symm (t,z)) =
          H ((H.symm (t,z)).1,(H.symm (t,z)).2) from rfl, hfst] at he
        change (H (t, (H.symm (t,z)).2)).2 = z
        have hp : (t, (H.symm (t,z)).2) = H.symm (t,z) := Prod.ext he.symm rfl
        rw [hp, H.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_invFun := continuous_snd.comp (H.symm.continuous.comp (continuous_const.prodMk continuous_id)) }
  have hm (t : unitInterval) (z : OnePoint ℂ) :
      z ∈ C.puncturedBase ↔ h t z ∈ D.puncturedBase := by
    change z ∉ range C.branch ↔ h t z ∉ range D.branch
    apply not_congr
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j, (hmarks t j).symm⟩
    · rintro ⟨j,hj⟩
      exact ⟨j, (h t).injective ((hmarks t j).trans hj)⟩
  let m (t : unitInterval) : C.puncturedBase ≃ₜ D.puncturedBase := (h t).subtype (hm t)
  have he (z : C.C) : z ∈ C.puncturedSurface.carrier ↔ e z ∈ D.puncturedSurface.carrier := by
    change C.map z ∈ C.puncturedBase ↔ D.map (e z) ∈ D.puncturedBase
    rw [← hzero]
    exact hm 0 _
  let e₀ : C.puncturedSurface ≃ₜ D.puncturedSurface := e.subtype he
  have hc := D.puncturedMap_isQuotientCoveringMap.isCoveringMap
  have hpC := C.puncturedMap_isQuotientCoveringMap.isCoveringMap.continuous
  have hmc : Continuous (fun q : unitInterval × C.puncturedBase ↦ m q.1 q.2) := by
    apply Continuous.subtype_mk
    exact continuous_snd.comp (H.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  let A : C(unitInterval × C.puncturedSurface, D.puncturedBase) :=
    ⟨fun q ↦ m q.1 (C.puncturedMap q.2), hmc.comp
      (continuous_fst.prodMk (hpC.comp continuous_snd))⟩
  let a : C(C.puncturedSurface,D.puncturedSurface) := ⟨e₀,e₀.continuous⟩
  have ha (z : C.puncturedSurface) : A (0,z) = D.puncturedMap (a z) :=
    Subtype.ext (hzero z.val)
  let L := hc.liftHomotopy A a ha
  have hL (t : unitInterval) (z : C.puncturedSurface) :
      D.puncturedMap (L (t,z)) = m t (C.puncturedMap z) :=
    congrFun (hc.liftHomotopy_lifts A a ha) (t,z)
  have hL0 (z : C.puncturedSurface) : L (0,z) = e₀ z := hc.liftHomotopy_zero A a ha z
  let B : C(unitInterval × D.puncturedSurface, D.puncturedBase) :=
    ⟨fun q ↦ m (unitInterval.symm q.1) ((m 1).symm (D.puncturedMap q.2)),
      hmc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((m 1).symm.continuous.comp (hc.continuous.comp continuous_snd)))⟩
  have hb (z : D.puncturedSurface) : B (0,z) = D.puncturedMap ((ContinuousMap.id _) z) := by
    change m (unitInterval.symm 0) ((m 1).symm (D.puncturedMap z)) = _
    rw [unitInterval.symm_zero, Homeomorph.apply_symm_apply]
    rfl
  let N := hc.liftHomotopy B (ContinuousMap.id _) hb
  have hN (t : unitInterval) (z : D.puncturedSurface) :
      D.puncturedMap (N (t,z)) = m (unitInterval.symm t) ((m 1).symm (D.puncturedMap z)) :=
    congrFun (hc.liftHomotopy_lifts B _ hb) (t,z)
  have hN0 (z : D.puncturedSurface) : N (0,z) = z := hc.liftHomotopy_zero B _ hb z
  have hN1 (z : D.puncturedSurface) :
      C.puncturedMap (e₀.symm (N (1,z))) = (m 1).symm (D.puncturedMap z) := by
    apply (m 0).injective
    rw [show m 0 (C.puncturedMap (e₀.symm (N (1,z)))) = D.puncturedMap (N (1,z)) from by
      have hz := ha (e₀.symm (N (1,z)))
      change m 0 (C.puncturedMap (e₀.symm (N (1,z)))) =
        D.puncturedMap (e₀ (e₀.symm (N (1,z)))) at hz
      rwa [Homeomorph.apply_symm_apply] at hz]
    rw [hN, unitInterval.symm_one]
  have hleft (z : C.puncturedSurface) : N (1,L (1,z)) = e₀ z := by
    have h := hc.eq_of_comp_eq
      (N.continuous.comp (continuous_id.prodMk continuous_const))
      (L.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const))
      (g₁ := fun t : unitInterval ↦ N (t,L (1,z)))
      (g₂ := fun t : unitInterval ↦ L (unitInterval.symm t,z))
      (by funext t; change D.puncturedMap (N (t,L (1,z))) = D.puncturedMap (L (unitInterval.symm t,z))
          rw [hN, hL, Homeomorph.symm_apply_apply, hL])
      0 (by rw [hN0, unitInterval.symm_zero])
    simpa only [unitInterval.symm_one, hL0] using congrFun h 1
  have hright (z : D.puncturedSurface) : L (1,e₀.symm (N (1,z))) = z := by
    have h := hc.eq_of_comp_eq
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (N.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const))
      (g₁ := fun t : unitInterval ↦ L (t,e₀.symm (N (1,z))))
      (g₂ := fun t : unitInterval ↦ N (unitInterval.symm t,z))
      (by funext t
          change D.puncturedMap (L (t,e₀.symm (N (1,z)))) =
            D.puncturedMap (N (unitInterval.symm t,z))
          rw [hL, hN1, hN, unitInterval.symm_symm])
      0 (by rw [hL0, Homeomorph.apply_symm_apply, unitInterval.symm_zero])
    simpa only [unitInterval.symm_one, hN0] using congrFun h 1
  let L₁ : C.puncturedSurface ≃ₜ D.puncturedSurface :=
    { toFun := fun z ↦ L (1,z)
      invFun := fun z ↦ e₀.symm (N (1,z))
      left_inv := fun z ↦ by
        change e₀.symm (N (1,L (1,z))) = z
        rw [hleft, Homeomorph.symm_apply_apply]
      right_inv := hright
      continuous_toFun := L.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := e₀.symm.continuous.comp
        (N.continuous.comp (continuous_const.prodMk continuous_id)) }
  let ι : C.puncturedSurface → C.C := Subtype.val
  let δ : D.puncturedSurface → D.C := Subtype.val
  obtain ⟨hi,hdi,hfi⟩ := retainedCover_puncturedInclusion C
  obtain ⟨hd,hdd,hfd⟩ := retainedCover_puncturedInclusion D
  let base : C(unitInterval × C.C, OnePoint ℂ) :=
    ⟨fun q ↦ (H (q.1,C.map q.2)).2, continuous_snd.comp (H.continuous.comp
      (continuous_fst.prodMk (C.holomorphic_map.continuous.comp continuous_snd)))⟩
  let lift : C(unitInterval × C.puncturedSurface,D.C) :=
    ⟨fun q ↦ δ (L q), continuous_subtype_val.comp L.continuous⟩
  obtain ⟨Q,hQ,hQB⟩ := lift_cylinder_extension ι hi hdi hfi
    (b4cov_goodPoint (Module.finrank_self ℂ)) lift base ⟨D.map,D.holomorphic_map.continuous⟩
    (fun t z ↦ congrArg Subtype.val (hL t z)) (retainedCover_finiteFiber D)
  have hr : range (δ ∘ L₁) = range δ := L₁.surjective.range_comp δ
  have hdd' : DenseRange (δ ∘ L₁) := by change Dense (range (δ ∘ L₁)); rw [hr]; exact hdd
  have hfd' : (range (δ ∘ L₁))ᶜ.Finite := hr ▸ hfd
  have hfin (y : OnePoint ℂ) : ((h 1 ∘ C.map) ⁻¹' {y}).Finite := by
    refine (retainedCover_finiteFiber C ((h 1).symm y)).subset ?_
    intro x hx
    exact mem_singleton_iff.mpr ((h 1).injective ((mem_singleton_iff.mp hx).trans
      ((h 1).apply_symm_apply y).symm))
  obtain ⟨F,hF,hFB,_⟩ := b6m_topological_filling_comparison ι hi hdi hfi
    (b4cov_goodPoint (Module.finrank_self ℂ)) (δ ∘ L₁) (hd.comp L₁.isOpenEmbedding)
    hdd' hfd' (b4cov_goodPoint (Module.finrank_self ℂ)) (h 1 ∘ C.map)
    ((h 1).continuous.comp C.holomorphic_map.continuous) D.map D.holomorphic_map.continuous
    (fun z ↦ congrArg Subtype.val (hL 1 z)) hfin (retainedCover_finiteFiber D)
  refine ⟨F, ⟨{ toFun := Q
                continuous_toFun := Q.continuous
                map_zero_left := ?_
                map_one_left := ?_ }⟩, hFB⟩
  · exact congrFun (hdi.equalizer (Q.continuous.comp (continuous_const.prodMk continuous_id))
      e.continuous (funext fun z ↦ (hQ 0 z).trans (congrArg Subtype.val (hL0 z))))
  · exact congrFun (hdi.equalizer (Q.continuous.comp (continuous_const.prodMk continuous_id))
      F.continuous (funext fun z ↦ (hQ 1 z).trans (hF z).symm))

private theorem cover_derivative_ne_zero {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r) (x : D.C) (hx : D.map x ∉ range D.branch) :
    mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) D.map x ≠ 0 := by
  apply (b4cov_ramIndex_eq_one_iff D.map D.holomorphic_map x).mp
  rw [b4cov_ramIndex_galois (Module.finrank_self ℂ) (Module.finrank_self ℂ)
    D.holomorphic_action D.map D.holomorphic_map D.galois x, D.unramified_elsewhere x hx]
  simp

private theorem translated_near_mark (E : OnePoint ℂ → OnePoint ℂ) (p d : ℂ)
    (hE : ∀ᶠ z : ℂ in 𝓝 p, E (z : OnePoint ℂ) = ((z + d : ℂ) : OnePoint ℂ)) :
    ∀ᶠ y in 𝓝 (p : OnePoint ℂ), ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω E y := by
  obtain ⟨U,hU,hUo,hp⟩ := eventually_nhds_iff.mp hE
  have ho : IsOpen (((↑) : ℂ → OnePoint ℂ) '' U) := OnePoint.isOpenMap_coe _ hUo
  filter_upwards [ho.mem_nhds ⟨p,hp,rfl⟩] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  have htr : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun w : OnePoint ℂ ↦ ((b4cov_chart0 w + d : ℂ) : OnePoint ℂ)) (z : OnePoint ℂ) := by
    have hc := contMDiffAt_extChartAt (I := 𝓘(ℂ, ℂ)) (n := ω) (x := (z : OnePoint ℂ))
    have hchart : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω b4cov_chart0 (z : OnePoint ℂ) := by
      simpa only [extChartAt_coe, b4cov_chartAt_coe, modelWithCornersSelf_coe,
        Function.id_comp] using hc
    have hadd : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w : ℂ ↦ w + d) :=
      (contDiff_id.add contDiff_const).contMDiff
    exact (b4cov_coe_contMDiff _).comp _ ((hadd _).comp _ hchart)
  apply htr.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds ⟨z,hz,rfl⟩] with y hy
  obtain ⟨w,hw,rfl⟩ := hy
  rw [b4cov_chart0_coe, hU w hw]

private theorem inverse_translation_germ (E : OnePoint ℂ ≃ₜ OnePoint ℂ) (p q : ℂ)
    (hE : ∀ᶠ z : ℂ in 𝓝 p, E (z : OnePoint ℂ) = ((z + (q - p) : ℂ) : OnePoint ℂ)) :
    ∀ᶠ z : ℂ in 𝓝 q, E.symm (z : OnePoint ℂ) = ((z + (p - q) : ℂ) : OnePoint ℂ) := by
  have hc : ContinuousAt (fun z : ℂ ↦ z + (p - q)) q :=
    (continuous_id.add continuous_const).continuousAt
  have hx : q + (p - q) = p := by ring
  rw [ContinuousAt, hx] at hc
  filter_upwards [hc.eventually hE] with z hz
  apply E.injective
  rw [E.apply_symm_apply, hz]
  exact congrArg (fun w : ℂ ↦ (w : OnePoint ℂ)) (by ring)

private theorem holomorphic_lift_at_filling {G : Type} [Group G] [Finite G] {r : ℕ}
    (C D : GaloisCurveCover G r) (e : C.C ≃ₜ D.C) (x : C.C)
    (hcomp : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (D.map ∘ e) y) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e x := by
  let φ := extChartAt 𝓘(ℂ, ℂ) x
  let ψ := extChartAt 𝓘(ℂ, ℂ) (e x)
  let g := e ∘ φ.symm
  let f := ψ ∘ g
  have hφx : φ.symm (φ x) = x := extChartAt_to_inv x
  have hgx : g (φ x) = e x := congrArg e hφx
  have hφAt (z : ℂ) (hz : z ∈ φ.target) :
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ.symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, ℂ)) (n := ω) x).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, ℂ)) x).mem_nhds hz)
  have hφ : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    have ht := (hφAt _ (mem_extChartAt_target x)).continuousAt
    rwa [ContinuousAt, hφx] at ht
  have hg : Tendsto g (𝓝 (φ x)) (𝓝 (e x)) := e.continuous.continuousAt.tendsto.comp hφ
  have hg' : ContinuousAt g (φ x) := by
    rw [ContinuousAt, hgx]
    exact hg
  have hψ : ContinuousAt ψ (g (φ x)) := by
    rw [hgx]
    exact continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) (e x)
  have hc : ContinuousAt f (φ x) := hψ.comp hg'
  have hφtarget : ∀ᶠ z in 𝓝 (φ x), z ∈ φ.target :=
    (isOpen_extChartAt_target (I := 𝓘(ℂ, ℂ)) x).mem_nhds (mem_extChartAt_target x)
  have hψsource : ∀ᶠ z in 𝓝 (e x), z ∈ ψ.source :=
    extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) (e x)
  let bad := (D.map ∘ e) ⁻¹' range D.branch
  have hbranches : (D.map ⁻¹' range D.branch).Finite :=
    (finite_range D.branch).preimage' (fun y _ ↦ retainedCover_finiteFiber D y)
  have hbad : bad.Finite := by
    change ((e : C.C → D.C) ⁻¹' (D.map ⁻¹' range D.branch)).Finite
    exact hbranches.preimage e.injective.injOn
  have hN : (bad \ {x})ᶜ ∈ 𝓝 x :=
    hbad.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  have hPt : ∀ᶠ z in 𝓝[≠] (φ x), φ.symm z ∉ bad := by
    filter_upwards [self_mem_nhdsWithin, (hφ.eventually hN).filter_mono nhdsWithin_le_nhds,
      hφtarget.filter_mono nhdsWithin_le_nhds] with z hz hN' hzφ
    intro hb
    have hx : φ.symm z = x := by
      by_contra hx
      exact hN' ⟨hb,hx⟩
    exact hz (mem_singleton_iff.mpr ((φ.right_inv hzφ).symm.trans (congrArg φ hx)))
  have ha : AnalyticAt ℂ f (φ x) := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc
    filter_upwards [hPt, (hφ.eventually hcomp).filter_mono nhdsWithin_le_nhds,
      hφtarget.filter_mono nhdsWithin_le_nhds,
      (hg.eventually hψsource).filter_mono
        nhdsWithin_le_nhds] with z hz hcomp' hzφ hzψ
    have hcd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g z :=
      b6m_contMDiffAt_complex_of_unramified_comp g D.map z
        (e.continuous.continuousAt.comp (hφAt z hzφ).continuousAt) D.holomorphic_map
        (cover_derivative_ne_zero D (g z) hz) (hcomp'.comp z (hφAt z hzφ))
    have hsource : (chartAt ℂ (e x)).source ∈ 𝓝 (g z) := by
      rw [← extChartAt_source (I := 𝓘(ℂ, ℂ))]
      exact (isOpen_extChartAt_source (I := 𝓘(ℂ, ℂ)) (e x)).mem_nhds hzψ
    have hs := (contMDiffOn_extChartAt (I := 𝓘(ℂ, ℂ)) (n := ω) (x := e x)).contMDiffAt hsource
    exact (contMDiffAt_iff_contDiffAt.mp (hs.comp z hcd)).differentiableAt (by simp)
  rw [contMDiffAt_iff]
  exact ⟨e.continuous.continuousAt, ha.contDiffAt.contDiffWithinAt⟩

private theorem oriented_lift_of_smoothed_sphere (a b : boundary_punctured 17)
    (E : OnePoint ℂ ≃ₜ OnePoint ℂ) (F : (centreCover a).C ≃ₜ (centreCover b).C)
    (hE : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ E)
    (hO : ∀ z v w, SignType.sign (b3_orient ℂ
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E z w)) =
        SignType.sign (b3_orient ℂ v w))
    (hG : ∀ j, ∀ᶠ z : ℂ in 𝓝 (position a j),
      E (z : OnePoint ℂ) = ((z + (position b j - position a j) : ℂ) : OnePoint ℂ))
    (hL : ∀ x, (centreCover b).map (F x) = E ((centreCover a).map x)) :
    IsOrientedC1 F := by
  let C := centreCover a
  let D := centreCover b
  have hlabel (j : Fin 20) : E (C.branch j) = D.branch j := by
    rw [congrFun (MarkedFullBaseGlobalSheet.centre_branch a) j,
      congrFun (MarkedFullBaseGlobalSheet.centre_branch b) j, (hG j).self_of_nhds]
    congr 1
    ring
  have hcover : D.map ∘ F = E ∘ C.map := funext hL
  have hreal {G : Type} [Group G] {r : ℕ} (P : GaloisCurveCover G r) :
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω P.map :=
    fun x ↦ b3A_contMDiffWithinAt_real (P.holomorphic_map x)
  have hreg (x : C.C) (hx : C.map x ∉ range C.branch) :
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) D.map (F x) ≠ 0 := by
    apply cover_derivative_ne_zero
    rintro ⟨j,hj⟩
    exact hx ⟨j,E.injective ((hlabel j).trans (hj.trans (hL x)))⟩
  have hbranch (x : C.C) (j : Fin 20) (hx : C.map x = C.branch j) :
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F x ∧
        ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F.symm (F x) := by
    have hx' := hx.trans (congrFun (MarkedFullBaseGlobalSheet.centre_branch a) j)
    have hy := (hL x).trans (congrArg E hx)
    rw [hlabel, congrFun (MarkedFullBaseGlobalSheet.centre_branch b) j] at hy
    refine ⟨holomorphic_lift_at_filling C D F x ?_,
      holomorphic_lift_at_filling D C F.symm (F x) ?_⟩
    · have ht := translated_near_mark E _ _ (hG j)
      rw [← hx'] at ht
      filter_upwards [C.holomorphic_map.continuous.continuousAt.tendsto.eventually ht] with y hy
      rw [hcover]
      exact hy.comp y (C.holomorphic_map y)
    · have ht := translated_near_mark E.symm _ _ (inverse_translation_germ E _ _ (hG j))
      rw [← hy] at ht
      have hback : C.map ∘ F.symm = E.symm ∘ D.map := by
        funext y
        change C.map (F.symm y) = E.symm (D.map y)
        have hh := hL (F.symm y)
        rw [F.apply_symm_apply] at hh
        exact (E.symm_apply_apply _).symm.trans (congrArg E.symm hh.symm)
      filter_upwards [D.holomorphic_map.continuous.continuousAt.tendsto.eventually ht] with y hy'
      rw [hback]
      exact hy'.comp y (D.holomorphic_map y)
  refine ⟨fun x ↦ ?_, fun x v w ↦ ?_⟩
  · by_cases hx : C.map x ∈ range C.branch
    · obtain ⟨j,hj⟩ := hx
      exact ((b3A_contMDiffWithinAt_real (hbranch x j hj.symm).1)).of_le (by simp)
    · rw [contMDiffAt_iff_source]
      let φ := extChartAt 𝓘(ℝ, ℂ) x
      have hinv := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := 1) x).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) x).mem_nhds (mem_extChartAt_target x))
      have hxx : φ.symm (φ x) = x := extChartAt_to_inv x
      have hl : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (D.map ∘ (F ∘ φ.symm)) (φ x) := by
        rw [← Function.comp_assoc, hcover]
        exact ((hE.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp ((hreal C).of_le (by simp))).contMDiffAt.comp _ hinv
      exact (b6m_contMDiffAt_path_of_unramified_comp (F ∘ φ.symm) D.map (φ x)
        (F.continuous.continuousAt.comp hinv.continuousAt) D.holomorphic_map
        (by
          change mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) D.map (F (φ.symm (φ x))) ≠ 0
          rw [hxx]
          exact hreg x hx) hl).contMDiffWithinAt
  · by_cases hx : C.map x ∈ range C.branch
    · obtain ⟨j,hj⟩ := hx
      obtain ⟨hF,hI⟩ := hbranch x j hj.symm
      have hd := hF.mdifferentiableAt (by simp)
      have hdI := hI.mdifferentiableAt (by simp)
      have hne : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) F x ≠ 0 := by
        intro h
        have heq := mfderiv_comp x hdI hd
        rw [show F.symm ∘ F = id from funext F.symm_apply_apply, mfderiv_id, h,
          ContinuousLinearMap.comp_zero] at heq
        have hv := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L (1 : ℂ)) heq
        exact (one_ne_zero : (1 : ℂ) ≠ 0) hv
      exact b6m_holomorphic_real_mfderiv_orientation hd hne v w
    · exact (b6m_surface_comparison_orientation F F.continuous C.map D.map E
        C.holomorphic_map D.holomorphic_map hL x (cover_derivative_ne_zero C x hx) (hreg x hx)
        ((hE (C.map x)).mdifferentiableAt (by simp)) (hO (C.map x))).2 v w

theorem orientedC1_representative_of_tentLift_aux (a b : boundary_punctured 17)
    (hv : ∀ j, ‖position b j - position a j‖ < radius a)
    (e : (centreCover a).C ≃ₜ (centreCover b).C)
    (he : ∀ x, (centreCover b).map (e x) =
      OnePoint.map (b65x_round (position a) (fun j ↦ position b j - position a j)
        (radius a)) ((centreCover a).map x)) :
    ∃ E : (centreCover a).C ≃ₜ (centreCover b).C,
      b6m_H1Equiv E = b6m_H1Equiv e ∧ IsOrientedC1 E := by
  let C := centreCover a
  let D := centreCover b
  let v (j : Fin 20) := position b j - position a j
  obtain ⟨E,H,hE,hfst,hzero,hone,hmark,_,hg,ho⟩ :=
    tentRound_smooth_isotopy_rel_marks (position a) v
      (MarkedFullBaseGlobalSheet.powered_positions_separated a).1 hv
      (MarkedFullBaseGlobalSheet.powered_positions_separated a).2
  have hm (t : unitInterval) (j : Fin 20) : (H (t,C.branch j)).2 = D.branch j := by
    rw [congrFun (MarkedFullBaseGlobalSheet.centre_branch a) j,
      congrFun (MarkedFullBaseGlobalSheet.centre_branch b) j, hmark]
    congr 1
    dsimp [v]
    ring
  obtain ⟨F,⟨K⟩,hF⟩ := lift_sphere_cylinder C D e H hfst
    (fun x ↦ (hzero (C.map x)).trans (he x).symm) hm
  refine ⟨F, ?_, oriented_lift_of_smoothed_sphere a b E F hE ho hg
     (fun x ↦ (hF x).trans (hone (C.map x)))⟩
  symm
  apply LinearEquiv.toLinearMap_injective
  exact congrArg ModuleCat.Hom.hom
    (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor K (ModuleCat.of ℤ ℤ) 1)

#print axioms orientedC1_representative_of_tentLift_aux
