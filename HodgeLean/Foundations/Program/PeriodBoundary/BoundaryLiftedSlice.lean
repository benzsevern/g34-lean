module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLiftedPeriodControl
public import HodgeLean.Foundations.Program.LimitMixedHodgeBorPeriod
public import Mathlib.Topology.Homotopy.Product

@[expose] public section


/-! # Local flat factorizations of the retained simultaneous period map -/

noncomputable section
open Topology Manifold
open scoped UpperHalfPlane TensorProduct ContDiff
namespace HodgeLean.Foundations.Program

/-- The actual product covering space is simply connected.
Source: Hatcher, Algebraic Topology, Proposition 1.12. -/
theorem boundary_cover_simplyConnected (n : ℕ) : SimplyConnectedSpace (Fin n → ℍ) := by
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨inferInstance, fun x y ↦ ⟨fun p q ↦ ?_⟩⟩
  rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
  congr 1
  funext i
  exact Subsingleton.elim _ _

#print axioms boundary_cover_simplyConnected

/-- The rational marking used in the actual lifted filtration.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12). -/
def boundary_referenceTransport {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ) :
    V.L.fiber (boundary_cover n z) ≃ₗ[ℚ] V.L.fiber (boundary_cover n z₀) :=
  V.L.transport (Path.Homotopic.Quotient.mk
    ((PathConnectedSpace.somePath z z₀).map (boundary_cover n).continuous))

#print axioms boundary_referenceTransport

/-- Reference transport factors through every simply connected base chart
along a path in the actual product cover.
Source: Schmid, Invent. Math. 22 (1973), §4; Griffiths III, §1. -/
theorem boundary_referenceTransport_factor {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    {z w : Fin n → ℍ} (U : Set (boundary_punctured n)) (hU : IsSimplyConnected U)
    (hz : boundary_cover n z ∈ U) (hw : boundary_cover n w ∈ U)
    (γ : Path z w) (hγ : ∀ t, boundary_cover n (γ t) ∈ U)
    (x : V.L.fiber (boundary_cover n z)) :
    boundary_referenceTransport V z₀ z x = boundary_referenceTransport V z₀ w
      (V.L.transport (d1_LocalSystem.classIn U hU ⟨_, hz⟩ ⟨_, hw⟩) x) := by
  letI := boundary_cover_simplyConnected n
  unfold boundary_referenceTransport
  have hhom : (PathConnectedSpace.somePath z z₀).Homotopic
      (γ.trans (PathConnectedSpace.somePath w z₀)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  rw [show Path.Homotopic.Quotient.mk
      ((PathConnectedSpace.somePath z z₀).map (boundary_cover n).continuous) =
      Path.Homotopic.Quotient.mk
      ((γ.trans (PathConnectedSpace.somePath w z₀)).map (boundary_cover n).continuous)
      from Quotient.sound (hhom.map (boundary_cover n)),
    Path.map_trans, Path.Homotopic.Quotient.mk_trans, e1bor_transport_trans,
    e1bor_mk_eq_classIn U hU hz hw (γ.map (boundary_cover n).continuous) hγ]

#print axioms boundary_referenceTransport_factor

/-- Complexification of the local factorization in the retained reference fibre.
Source: Schmid, Invent. Math. 22 (1973), §4; Griffiths III, §1. -/
theorem boundary_referenceTransport_factor_complex {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    {z w : Fin n → ℍ} (U : Set (boundary_punctured n)) (hU : IsSimplyConnected U)
    (hz : boundary_cover n z ∈ U) (hw : boundary_cover n w ∈ U)
    (γ : Path z w) (hγ : ∀ t, boundary_cover n (γ t) ∈ U)
    (x : V.L.cFiber (boundary_cover n z)) :
    LinearEquiv.baseChange ℚ ℂ _ _ (boundary_referenceTransport V z₀ z) x =
      LinearEquiv.baseChange ℚ ℂ _ _ (boundary_referenceTransport V z₀ w)
        (V.L.flatTransport U hU ⟨_, hz⟩ ⟨_, hw⟩ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    simp only [d1_LocalSystem.flatTransport, LinearEquiv.baseChange_tmul]
    rw [boundary_referenceTransport_factor V z₀ U hU hz hw γ hγ]
  | add x y hx hy => simp only [map_add, hx, hy]

#print axioms boundary_referenceTransport_factor_complex

/-- Local frames remain holomorphic after marking an analytic curve in the
simultaneous cover to the specified reference fibre. The source may be any
locally path-connected complex manifold.
Source: Griffiths III, Publ. Math. IHES 38 (1970), §1; Schmid, §4. -/
theorem boundary_lifted_curve_holomorphic {n : ℕ}
    {E' C : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace C] [ChartedSpace E' C] [LocallyPathConnectedSpace C]
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (q : C(C, Fin n → ℍ))
    (hq : ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, Fin n → ℂ) ω ((boundary_cover n).comp q))
    (z₀ : Fin n → ℍ) (p : ℤ) :
    d1_IsHolomorphicFamilyOn E' (fun z ↦ boundary_lifted V z₀ (q z) p) Set.univ := by
  let r := (boundary_cover n).comp q
  intro c₁ _
  obtain ⟨U, hU, h₁, hUo, k, s, hs, hspan⟩ := V.holomorphic p (r c₁)
  let W := pathComponentIn (r ⁻¹' U) c₁
  have hWo : IsOpen W := (hUo.preimage r.continuous).pathComponentIn c₁
  have hw₁ : c₁ ∈ W := mem_pathComponentIn_self h₁
  have hzU : ∀ z ∈ W, r z ∈ U := by
    intro z hz
    have hJ : JoinedIn (r ⁻¹' U) c₁ z := hz
    exact hJ.mem.2
  let A := (LinearEquiv.baseChange ℚ ℂ _ _
    (boundary_referenceTransport V z₀ (q c₁))).toLinearMap
  let b₁ : U := ⟨r c₁, h₁⟩
  refine ⟨W, hWo, hw₁, Set.subset_univ _, k,
    fun i z ↦ A (V.L.flatCoord U hU b₁ (s i) (r z)), fun i ↦ ?_, fun z hz ↦ ?_⟩
  · let Lc : (Fin (Module.finrank ℂ (V.L.cFiber (r c₁))) → ℂ) →ₗ[ℂ]
        (Fin (Module.finrank ℂ (V.L.cFiber (boundary_cover n z₀))) → ℂ) :=
      (d1_coord _).toLinearMap ∘ₗ A ∘ₗ (d1_coord _).symm.toLinearMap
    have h1 := (hs i).comp hq.contMDiffOn (fun z hz ↦ hzU z hz)
    have h2 := (LinearMap.toContinuousLinearMap Lc).contMDiff.comp_contMDiffOn h1
    refine h2.congr fun z _ ↦ ?_
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', Lc,
      LinearMap.coe_comp, LinearEquiv.coe_coe]
    exact congrArg _ (congrArg A ((d1_coord (V.L.cFiber (r c₁))).symm_apply_apply _).symm)
  · have hJ : JoinedIn (r ⁻¹' U) z c₁ := hz.symm
    let γ := hJ.somePath.map q.continuous
    have hγ : ∀ t, boundary_cover n (γ t) ∈ U := hJ.somePath_mem
    have hfr : ∀ i, A (V.L.flatCoord U hU b₁ (s i) (r z)) =
        LinearEquiv.baseChange ℚ ℂ _ _ (boundary_referenceTransport V z₀ (q z)) (s i (r z)) := by
      intro i
      rw [boundary_referenceTransport_factor_complex V z₀ U hU (hzU z hz) h₁ γ hγ]
      simp only [A, d1_LocalSystem.flatCoord, hzU z hz, ↓reduceDIte]
      rfl
    simp only [hfr]
    obtain ⟨hli, hsp⟩ := hspan _ (hzU z hz)
    refine ⟨hli.map' _ (LinearEquiv.ker _), ?_⟩
    change _ = (V.F p (r z)).map (LinearEquiv.baseChange ℚ ℂ _ _
      (boundary_referenceTransport V z₀ (q z))).toLinearMap
    rw [← hsp, Submodule.map_span, ← Set.range_comp]
    rfl

#print axioms boundary_lifted_curve_holomorphic

/-- The actual covering projection is holomorphic on every coordinate slice.
Source: Schmid, Invent. Math. 22 (1973), §4; the exponential is entire. -/
theorem boundary_cover_slice_holomorphic {n : ℕ} (a : Fin n → ℍ) (i : Fin n) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (fun u : ℍ ↦ boundary_cover n (Function.update a i u)) := by
  intro z
  have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (Subtype.val ∘ (fun u : ℍ ↦ boundary_cover n (Function.update a i u))) z := by
    refine contMDiffAt_pi_space.mpr fun j ↦ ?_
    by_cases hj : j = i
    · subst j
      have h1 : ContDiff ℂ ω (fun w : ℂ ↦
          Complex.exp (2 * Real.pi * Complex.I * w / (1 : ℝ))) := by fun_prop
      convert! (h1.contMDiff.contMDiffAt.comp z (UpperHalfPlane.contMDiff_coe z)) using 1
      simp [Function.comp_def, boundary_cover, e1_cover, Function.Periodic.qParam]
    · simpa only [Function.comp_apply, boundary_cover, ContinuousMap.coe_mk,
        Function.update_of_ne hj] using
        (contMDiffAt_const : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
          (fun _ : ℍ ↦ (e1_cover (a j) : ℂ)) z)
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (U := boundary_punctured n) (fun u : ℍ ↦ boundary_cover n (Function.update a i u)) _ _).mp h

#print axioms boundary_cover_slice_holomorphic

/-- The actual lifted filtration is holomorphic on each upper-half-plane
coordinate slice, retaining the common reference point.
Source: Griffiths III, §1; Schmid, Invent. Math. 22 (1973), §4. -/
theorem boundary_lifted_slice_holomorphic {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ a : Fin n → ℍ) (i : Fin n) (p : ℤ) :
    d1_IsHolomorphicFamilyOn ℂ
      (fun u : ℍ ↦ boundary_lifted V z₀ (Function.update a i u) p) Set.univ := by
  classical
  let q : C(ℍ, Fin n → ℍ) := ⟨fun u ↦ Function.update a i u,
    continuous_pi fun j ↦ by
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        exact continuous_id
      · simpa only [Function.update_of_ne hj] using
          (continuous_const : Continuous (fun _ : ℍ ↦ a j))⟩
  exact boundary_lifted_curve_holomorphic V q (boundary_cover_slice_holomorphic a i) z₀ p

#print axioms boundary_lifted_slice_holomorphic

/-- Complex-coordinate form of actual coordinate-slice holomorphy, with no
regularity premise beyond the original polarized variation.
Source: Griffiths III, §1; Schmid, Invent. Math. 22 (1973), §4. -/
theorem boundary_lifted_slice_complex_holomorphic {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ a : Fin n → ℍ) (i : Fin n) (p : ℤ) :
    d1_IsHolomorphicFamilyOn ℂ
      (fun u : ℂ ↦ boundary_lifted V z₀ (Function.update a i (UpperHalfPlane.ofComplex u)) p)
      {u : ℂ | 0 < u.im} := by
  intro b hb
  obtain ⟨U, hU, h₁, -, k, σ, hσ, hspan⟩ :=
    boundary_lifted_slice_holomorphic V z₀ a i p
      (UpperHalfPlane.ofComplex b) (Set.mem_univ _)
  refine ⟨((↑) : ℍ → ℂ) '' U, UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU,
    ⟨_, h₁, by rw [UpperHalfPlane.ofComplex_apply_of_im_pos hb]⟩, ?_, k,
    fun j ↦ σ j ∘ UpperHalfPlane.ofComplex, fun j ↦ ?_, ?_⟩
  · rintro _ ⟨w, -, rfl⟩
    exact w.im_pos
  · rintro _ ⟨w, hw, rfl⟩
    have h1 : ContMDiffAt 𝓘(ℂ)
        𝓘(ℂ, Fin (Module.finrank ℂ (V.L.cFiber (boundary_cover n z₀))) → ℂ) ω
        (d1_coord _ ∘ σ j) (UpperHalfPlane.ofComplex (w : ℂ)) := by
      rw [UpperHalfPlane.ofComplex_apply]
      exact (hσ j).contMDiffAt (hU.mem_nhds hw)
    exact (h1.comp _ (UpperHalfPlane.contMDiffAt_ofComplex w.im_pos)).contMDiffWithinAt
  · rintro _ ⟨w, hw, rfl⟩
    simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hspan w hw

#print axioms boundary_lifted_slice_complex_holomorphic

/-- Local flat period maps and the actual simultaneous lift agree after
the retained reference marking, along every path over the base chart.
Source: Griffiths III, §1; Schmid, Invent. Math. 22 (1973), §4. -/
theorem boundary_lifted_local_factor {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    {z w : Fin n → ℍ} (U : Set (boundary_punctured n)) (hU : IsSimplyConnected U)
    (hz : boundary_cover n z ∈ U) (hw : boundary_cover n w ∈ U)
    (γ : Path z w) (hγ : ∀ t, boundary_cover n (γ t) ∈ U) (p : ℤ) :
    boundary_lifted V z₀ z p =
      (d1_periodMap V U hU ⟨_, hw⟩ (boundary_cover n z) p).map
        (LinearEquiv.baseChange ℚ ℂ _ _ (boundary_referenceTransport V z₀ w)).toLinearMap := by
  rw [d1per_periodMap_of_mem V U hU ⟨_, hw⟩ hz, ← Submodule.map_comp]
  change (V.F p (boundary_cover n z)).map
    (LinearEquiv.baseChange ℚ ℂ _ _ (boundary_referenceTransport V z₀ z)).toLinearMap = _
  apply congrArg (fun f : V.L.cFiber (boundary_cover n z) →ₗ[ℂ]
    V.L.cFiber (boundary_cover n z₀) ↦ (V.F p (boundary_cover n z)).map f)
  apply LinearMap.ext
  intro x
  exact boundary_referenceTransport_factor_complex V z₀ U hU hz hw γ hγ x

#print axioms boundary_lifted_local_factor
end HodgeLean.Foundations.Program
