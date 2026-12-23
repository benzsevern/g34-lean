module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFrameIntersection
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistedEigenSplit
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPrincipalLift
public import HodgeLean.Foundations.Program.LimitMixedHodgeTop2

@[expose] public section

noncomputable section
open Filter Topology
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

namespace BoundaryUntwistedEigenFrames

/-- An endomorphism commuting with `A` preserves every eigenspace of `A`.
Source: Axler, Linear Algebra Done Right, 4th ed. (2024), §5B (invariant subspaces of
commuting operators), citation not checked against the text. -/
theorem eigenspace_mapsTo_of_commute {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A C : Module.End ℂ M) (h : Commute C A) (a : ℂ) :
    ∀ x ∈ Module.End.eigenspace A a, C x ∈ Module.End.eigenspace A a := by
  intro x hx
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  calc A (C x) = C (A x) := (LinearMap.congr_fun h.eq x).symm
    _ = a • C x := by rw [hx, map_smul]

/-- Eigenspaces for distinct eigenvalues meet in zero. Source: Axler, Linear Algebra Done Right, 4th
ed. (2024), §5A, 5.11, citation not checked against the text. -/
theorem eigenspace_inf_eigenspace_eq_bot {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A : Module.End ℂ M) {a b : ℂ} (hab : a ≠ b) :
    Module.End.eigenspace A a ⊓ Module.End.eigenspace A b = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨ha, hb⟩ := Submodule.mem_inf.mp hx
  rw [Module.End.mem_eigenspace_iff] at ha hb
  have h : (a - b) • x = 0 := by rw [sub_smul, ← ha, ← hb, sub_self]
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)

/-- The monodromy commutes with a flat rational endomorphism after base change. Source: Griffiths,
Periods of Integrals III, Publ. Math. IHÉS 38 (1970), §1, citation not checked against the text. -/
theorem monodromy_commute_of_flat {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (z₀ : Fin n → ℍ) (j : Fin n) :
    Commute (boundary_monodromy V z₀ j).toLinearMap (J (boundary_cover n z₀)) := by
  rw [commute_iff_eq]
  apply LinearMap.ext
  intro y
  exact hJ (Path.Homotopic.Quotient.mk (boundary_loop z₀ j)) y

/-- The untwisting operator commutes with the base change of a flat rational endomorphism.
Source: Schmid, Invent. Math. 22 (1973), (4.9)–(4.12), citation not checked against the text. -/
theorem untwist_commute_of_flat {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (z₀ z : Fin n → ℍ) :
    Commute (e1_expNil (∑ j, (z j : ℂ) •
        (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ))
      ((J (boundary_cover n z₀)).baseChange ℂ) := by
  let J₀ := J (boundary_cover n z₀)
  have hLog (j : Fin n) : Commute
      (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap) J₀ := by
    let T := (boundary_monodromy V z₀ j).toLinearMap
    have hT : Commute J₀ T := (monodromy_commute_of_flat V J hJ z₀ j).symm
    change Commute (e1_monodromyLog T) J₀
    apply Commute.symm
    unfold e1_monodromyLog
    split
    · apply Commute.smul_right
      unfold e1_logUnipotent
      apply Commute.sum_right
      intro k _
      apply Commute.smul_right
      exact ((hT.pow_right _).sub_right (Commute.one_right J₀)).pow_right _
    · exact Commute.zero_right J₀
  apply LimitMixedHodgeTop2.commute_expNil
  apply Commute.sum_left
  intro j _
  apply Commute.smul_left
  rw [commute_iff_eq, ← LinearMap.baseChange_mul, (hLog j).eq, LinearMap.baseChange_mul]

/-- Every open neighbourhood of a point of `ℂᵏ` contains a point with no zero coordinate. Source:
Rudin, Real and Complex Analysis, 3rd ed. (1987), §10.2 (zeros are isolated), citation not checked
against the text. -/
theorem exists_mem_open_coords_ne_zero {k : ℕ} (G : Set (Fin k → ℂ)) (hG : IsOpen G)
    (u : Fin k → ℂ) (hu : u ∈ G) : ∃ v ∈ G, ∀ j, v j ≠ 0 := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), (fun j ↦ u j + t) ∈ G := by
    have hc : Continuous (fun t : ℂ ↦ (fun j ↦ u j + t)) :=
      continuous_pi fun j ↦ continuous_const.add continuous_id
    have h0 : (fun t : ℂ ↦ (fun j ↦ u j + t)) 0 = u := by
      funext j
      exact add_zero (u j)
    have hmem : G ∈ 𝓝 ((fun t : ℂ ↦ (fun j ↦ u j + t)) 0) := by
      rw [h0]
      exact hG.mem_nhds hu
    exact hc.continuousAt.preimage_mem_nhds hmem
  have h2 : ∀ j, ∀ᶠ t in 𝓝[≠] (0 : ℂ), u j + t ≠ 0 := by
    intro j
    by_cases hj : u j = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hj, zero_add]
      exact ht
    · have hc : ContinuousAt (fun t : ℂ ↦ u j + t) 0 :=
        (continuous_const.add continuous_id).continuousAt
      have hne : (fun t : ℂ ↦ u j + t) 0 ≠ 0 := by
        change u j + 0 ≠ 0
        rw [add_zero]
        exact hj
      exact nhdsWithin_le_nhds (hc.eventually_ne hne)
  have h1' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (fun j ↦ u j + t) ∈ G := nhdsWithin_le_nhds h1
  have h3 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (fun j ↦ u j + t) ∈ G ∧ ∀ j, u j + t ≠ 0 :=
    h1'.and (Filter.eventually_all.mpr h2)
  obtain ⟨t, ht1, ht2⟩ := h3.exists
  exact ⟨_, ht1, ht2⟩

/-- Stability of the span of a continuous independent frame under a fixed endomorphism is a closed
condition: if it holds at every point with no zero coordinate, it holds on the whole open set.
Source: Lang, Algebra, rev. 3rd ed., GTM 211 (2002), Ch. XIII, §4 (rank by minors), citation not
checked against the text. -/
theorem span_stable_of_coords_ne_zero {k m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module.Finite ℂ M] (A : Module.End ℂ M) (U : Set (Fin k → ℂ)) (hU : IsOpen U)
    (σ : Fin m → (Fin k → ℂ) → M)
    (hσ : ∀ i, ContinuousOn (fun u ↦ d1_coord M (σ i u)) U)
    (hli : ∀ u ∈ U, LinearIndependent ℂ (fun i ↦ σ i u))
    (hstab : ∀ u ∈ U, (∀ j, u j ≠ 0) → ∀ i,
      A (σ i u) ∈ Submodule.span ℂ (Set.range fun i ↦ σ i u)) :
    ∀ u ∈ U, ∀ i, A (σ i u) ∈ Submodule.span ℂ (Set.range fun i ↦ σ i u) := by
  intro u hu i
  by_contra hnot
  let e := d1_coord M
  let f : (Fin k → ℂ) → Fin (m + 1) → M := fun v ↦ Fin.cons (A (σ i v)) (fun j ↦ σ j v)
  let g : (Fin k → ℂ) → Fin (m + 1) → (Fin (Module.finrank ℂ M) → ℂ) :=
    fun v ↦ e.toLinearMap ∘ f v
  let LA : (Fin (Module.finrank ℂ M) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ M) → ℂ) :=
    LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap)
  have hg : ContinuousOn g U := by
    apply continuousOn_pi.mpr
    intro l
    cases l using Fin.cases with
    | zero =>
      have h : (fun v ↦ g v 0) = fun v ↦ LA (e (σ i v)) := by
        funext v
        change e (A (σ i v)) = e (A (e.symm (e (σ i v))))
        rw [LinearEquiv.symm_apply_apply]
      rw [h]
      exact LA.continuous.comp_continuousOn (hσ i)
    | succ j =>
      have h : (fun v ↦ g v j.succ) = fun v ↦ e (σ j v) := rfl
      rw [h]
      exact hσ j
  have hfu : LinearIndependent ℂ (f u) :=
    linearIndependent_finCons.mpr ⟨hli u hu, hnot⟩
  have hgu : g u ∈ {h : Fin (m + 1) → (Fin (Module.finrank ℂ M) → ℂ) | LinearIndependent ℂ h} :=
    hfu.map' e.toLinearMap e.ker
  have hopen := hg.isOpen_inter_preimage hU
    (isOpen_setOfPred_linearIndependent (𝕜 := ℂ) (E := Fin (Module.finrank ℂ M) → ℂ)
      (ι := Fin (m + 1)))
  obtain ⟨v, ⟨hvU, hvli⟩, hv0⟩ :=
    exists_mem_open_coords_ne_zero _ hopen u ⟨hu, hgu⟩
  have hfv : LinearIndependent ℂ (f v) := LinearIndependent.of_comp e.toLinearMap hvli
  exact (linearIndependent_finCons.mp hfv).2 (hstab v hvU hv0 i)

/-- The rank of the span of finitely many continuous vectors is lower semicontinuous. Source: Lang,
Algebra, rev. 3rd ed., GTM 211 (2002), Ch. XIII, §4, citation not checked against the text. -/
theorem finrank_span_eventually_ge {k m d : ℕ} (w : (Fin k → ℂ) → Fin m → (Fin d → ℂ))
    (u₀ : Fin k → ℂ) (hw : ∀ i, ContinuousAt (fun u ↦ w u i) u₀) :
    ∀ᶠ u in 𝓝 u₀, Module.finrank ℂ (Submodule.span ℂ (Set.range (w u₀))) ≤
      Module.finrank ℂ (Submodule.span ℂ (Set.range (w u))) := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ (w u₀)
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcont : ContinuousAt (fun u ↦ w u ∘ a) u₀ :=
    continuousAt_pi.mpr fun l ↦ hw (a l)
  have hev : ∀ᶠ u in 𝓝 u₀, LinearIndependent ℂ (w u ∘ a) :=
    hcont.tendsto.eventually hli.eventually
  filter_upwards [hev] with u hu
  rw [← hsp, finrank_span_eq_card hli, ← finrank_span_eq_card hu]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range a (w u)))

/-- Rank–nullity for the quotient coordinates of an independent frame: the rank of the intersection
with `E` plus the rank of the quotient images is the length of the frame. Source: Axler, Linear
Algebra Done Right, 4th ed. (2024), §3B, 3.21, citation not checked against the text. -/
theorem finrank_inf_add_finrank_quotient {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module.Finite ℂ M] (s : Fin m → M) (hs : LinearIndependent ℂ s) (E : Submodule ℂ M) :
    Module.finrank ℂ ↥(Submodule.span ℂ (Set.range s) ⊓ E) +
      Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦
        BoundaryFrameIntersection.quotientCoords E (s i))) = m := by
  let q := BoundaryFrameIntersection.quotientCoords E
  let S := Fintype.linearCombination ℂ s
  have hinj : Function.Injective S :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hs
  have hq : LinearMap.ker q = E := BoundaryFrameIntersection.ker_quotientCoords E
  have hS : LinearMap.range S = Submodule.span ℂ (Set.range s) :=
    Fintype.range_linearCombination ℂ s
  have hker : (LinearMap.ker (q ∘ₗ S)).map S = Submodule.span ℂ (Set.range s) ⊓ E := by
    rw [LinearMap.ker_comp, hq, Submodule.map_comap_eq, hS]
  have hrange : LinearMap.range (q ∘ₗ S) =
      Submodule.span ℂ (Set.range fun i ↦ q (s i)) := by
    rw [LinearMap.range_comp, hS, Submodule.map_span, ← Set.range_comp]
    rfl
  have h := (q ∘ₗ S).finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun, hrange] at h
  have hk : Module.finrank ℂ ↥(LinearMap.ker (q ∘ₗ S)) =
      Module.finrank ℂ ↥(Submodule.span ℂ (Set.range s) ⊓ E) := by
    rw [← hker]
    exact (Submodule.equivMapOfInjective S hinj _).finrank_eq
  have hgoal : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range s) ⊓ E) +
      Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ q (s i))) = m := by
    omega
  exact hgoal

/-- Near a point of an open set on which the spans of an independent frame are stable under an
operator with a split quadratic, the ranks of both eigen-meets are locally constant.
Source: Lang, Algebra, rev. 3rd ed., GTM 211 (2002), Ch. XIII, §4 (semicontinuity of rank), and
Axler, Linear Algebra Done Right, 4th ed. (2024), §5D, citation not checked against the text. -/
theorem eigen_inf_finrank_eventually_eq {k m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module.Finite ℂ M] (A : Module.End ℂ M) (a b : ℂ) (hab : a ≠ b)
    (hquad : ∀ x, A (A x - b • x) = a • (A x - b • x))
    (U : Set (Fin k → ℂ)) (hU : IsOpen U)
    (σ : Fin m → (Fin k → ℂ) → M)
    (hσ : ∀ i, ContinuousOn (fun u ↦ d1_coord M (σ i u)) U)
    (hli : ∀ u ∈ U, LinearIndependent ℂ (fun i ↦ σ i u))
    (hstab : ∀ u ∈ U, ∀ i, A (σ i u) ∈ Submodule.span ℂ (Set.range fun i ↦ σ i u))
    (u₀ : Fin k → ℂ) (hu₀ : u₀ ∈ U) :
    ∀ᶠ u in 𝓝 u₀,
      Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓
          Module.End.eigenspace A a) =
        Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u₀) ⊓
          Module.End.eigenspace A a) := by
  -- the two eigen-meets add up to `m` on `U`
  have hsum : ∀ u ∈ U,
      Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓
          Module.End.eigenspace A a) +
        Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓
          Module.End.eigenspace A b) = m := by
    intro u hu
    have hPst : ∀ x ∈ Submodule.span ℂ (Set.range fun i ↦ σ i u),
        A x ∈ Submodule.span ℂ (Set.range fun i ↦ σ i u) := by
      intro x hx
      have hle : Submodule.span ℂ (Set.range fun i ↦ σ i u) ≤
          (Submodule.span ℂ (Set.range fun i ↦ σ i u)).comap A := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact hstab u hu i
      exact hle hx
    have hsplit := submodule_eq_sup_inf_eigenspaces_of_quadratic A a b hab
      (Submodule.span ℂ (Set.range fun i ↦ σ i u)) hPst (fun x _ ↦ hquad x)
    have hinf : (Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓ Module.End.eigenspace A a) ⊓
        (Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓ Module.End.eigenspace A b) = ⊥ := by
      rw [eq_bot_iff, ← eigenspace_inf_eigenspace_eq_bot A hab]
      exact inf_le_inf inf_le_right inf_le_right
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓ Module.End.eigenspace A a)
      (Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓ Module.End.eigenspace A b)
    rw [← hsplit, hinf, finrank_bot, add_zero, finrank_span_eq_card (hli u hu),
      Fintype.card_fin] at h
    exact h.symm
  -- each eigen-meet has upper semicontinuous rank
  have hupper : ∀ c : ℂ, ∀ᶠ u in 𝓝 u₀,
      Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓
          Module.End.eigenspace A c) ≤
        Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u₀) ⊓
          Module.End.eigenspace A c) := by
    intro c
    let q := BoundaryFrameIntersection.quotientCoords (Module.End.eigenspace A c)
    let L : (Fin (Module.finrank ℂ M) → ℂ) →L[ℂ]
        (Fin (Module.finrank ℂ (M ⧸ Module.End.eigenspace A c)) → ℂ) :=
      LinearMap.toContinuousLinearMap (q ∘ₗ (d1_coord M).symm.toLinearMap)
    have hw : ∀ i, ContinuousAt (fun u ↦ q (σ i u)) u₀ := by
      intro i
      have h : (fun u ↦ q (σ i u)) = fun u ↦ L (d1_coord M (σ i u)) := by
        funext u
        change q (σ i u) = q ((d1_coord M).symm (d1_coord M (σ i u)))
        rw [LinearEquiv.symm_apply_apply]
      rw [h]
      exact L.continuous.continuousAt.comp ((hσ i).continuousAt (hU.mem_nhds hu₀))
    have hge := finrank_span_eventually_ge (fun u i ↦ q (σ i u)) u₀ hw
    filter_upwards [hge, hU.mem_nhds hu₀] with u hu huU
    have h1 : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓
          Module.End.eigenspace A c) +
        Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ q (σ i u))) = m :=
      finrank_inf_add_finrank_quotient (fun i ↦ σ i u) (hli u huU) _
    have h2 : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u₀) ⊓
          Module.End.eigenspace A c) +
        Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ q (σ i u₀))) = m :=
      finrank_inf_add_finrank_quotient (fun i ↦ σ i u₀) (hli u₀ hu₀) _
    have h3 : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ q (σ i u₀))) ≤
        Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ q (σ i u))) := hu
    omega
  filter_upwards [hupper a, hupper b, hU.mem_nhds hu₀] with u ha hb huU
  have h1 := hsum u huU
  have h2 := hsum u₀ hu₀
  omega

end BoundaryUntwistedEigenFrames

theorem boundary_monodromy_eigenspace_stable_aux {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (z₀ : Fin n → ℍ) (j : Fin n) (a : ℂ) :
    ∀ x ∈ Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a,
      (boundary_monodromy V z₀ j).toLinearMap.baseChange ℂ x ∈
        Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a := by
  apply BoundaryUntwistedEigenFrames.eigenspace_mapsTo_of_commute
  rw [commute_iff_eq, ← LinearMap.baseChange_mul,
    (BoundaryUntwistedEigenFrames.monodromy_commute_of_flat V J hJ z₀ j).eq,
    LinearMap.baseChange_mul]

theorem boundary_untwist_eigenspace_stable_aux {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (z₀ z : Fin n → ℍ) (a : ℂ) :
    ∀ x ∈ Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a,
      e1_expNil (∑ j, (z j : ℂ) •
          (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ) x ∈
        Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a :=
  BoundaryUntwistedEigenFrames.eigenspace_mapsTo_of_commute _ _
    (BoundaryUntwistedEigenFrames.untwist_commute_of_flat V J hJ z₀ z) a

theorem boundary_untwisted_inf_eigenspace_frames_aux {n m r : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (p : ℤ) (z₀ : Fin n → ℍ)
    (hF : ∀ z, ∀ x ∈ V.F p (boundary_cover n z),
      (J (boundary_cover n z)).baseChange ℂ x ∈ V.F p (boundary_cover n z))
    (a b : ℂ) (hab : a ≠ b)
    (hquad : ∀ x : V.L.cFiber (boundary_cover n z₀),
      (J (boundary_cover n z₀)).baseChange ℂ
          ((J (boundary_cover n z₀)).baseChange ℂ x - b • x) =
        a • ((J (boundary_cover n z₀)).baseChange ℂ x - b • x))
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hUdisc : ∀ u ∈ U, ∀ j, ‖u j‖ < 1)
    (σ : Fin m → (Fin n → ℂ) → V.L.cFiber (boundary_cover n z₀))
    (hσ : ∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (σ i u)) U)
    (hli : ∀ u ∈ U, LinearIndependent ℂ (fun i ↦ σ i u))
    (hspan : ∀ z, (boundary_cover n z).val ∈ U →
      Submodule.span ℂ (Set.range fun i ↦ σ i (boundary_cover n z).val) =
        boundary_untwisted V z₀ z p)
    (hr : ∀ z, (boundary_cover n z).val ∈ U →
      Module.finrank ℂ ↥(boundary_untwisted V z₀ z p ⊓
        Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a) = r)
    (u₀ : Fin n → ℂ) (hu₀ : u₀ ∈ U) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ u₀ ∈ W ∧ W ⊆ U ∧
      ∃ τ : Fin r → (Fin n → ℂ) → V.L.cFiber (boundary_cover n z₀),
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ i u)) W) ∧
        (∀ u ∈ W, LinearIndependent ℂ (fun i ↦ τ i u) ∧
          Submodule.span ℂ (Set.range fun i ↦ τ i u) =
            Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓
              Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a) ∧
        ∀ z, (boundary_cover n z).val ∈ W →
          Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover n z).val) =
            boundary_untwisted V z₀ z p ⊓
              Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a := by
  let A : Module.End ℂ (V.L.cFiber (boundary_cover n z₀)) :=
    (J (boundary_cover n z₀)).baseChange ℂ
  have hσc : ∀ i, ContinuousOn (fun u ↦ d1_coord _ (σ i u)) U :=
    fun i ↦ (hσ i).continuousOn
  -- points of `U` with no zero coordinate lie in the image of the cover
  have hlift : ∀ u ∈ U, (∀ j, u j ≠ 0) → ∃ z, (boundary_cover n z).val = u := by
    intro u hu hu0
    have hpunct : u ∈ boundary_punctured n := by
      show ∀ j, u j ∈ e1_punctured
      intro j
      show 0 < ‖u j‖ ∧ ‖u j‖ < 1
      exact ⟨norm_pos_iff.mpr (hu0 j), hUdisc u hu j⟩
    exact ⟨boundary_principalLift ⟨u, hpunct⟩,
      congrArg Subtype.val (boundary_cover_principalLift ⟨u, hpunct⟩)⟩
  -- stability at points with no zero coordinate, from the untwisted plane
  have hstab0 : ∀ u ∈ U, (∀ j, u j ≠ 0) → ∀ i,
      A (σ i u) ∈ Submodule.span ℂ (Set.range fun i ↦ σ i u) := by
    intro u hu hu0 i
    obtain ⟨z, hz⟩ := hlift u hu hu0
    have hsp := hspan z (by rw [hz]; exact hu)
    rw [hz] at hsp
    rw [hsp]
    apply boundary_untwisted_stable_of_flat V J hJ p z₀ z (hF z)
    rw [← hsp]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hstab := BoundaryUntwistedEigenFrames.span_stable_of_coords_ne_zero A U hU σ hσc hli hstab0
  have hev := BoundaryUntwistedEigenFrames.eigen_inf_finrank_eventually_eq A a b hab hquad U hU
    σ hσc hli hstab u₀ hu₀
  obtain ⟨t, ht, htopen, hu₀t⟩ := mem_nhds_iff.mp hev
  obtain ⟨v, ⟨hvt, hvU⟩, hv0⟩ :=
    BoundaryUntwistedEigenFrames.exists_mem_open_coords_ne_zero (t ∩ U) (htopen.inter hU) u₀
      ⟨hu₀t, hu₀⟩
  obtain ⟨zv, hzv⟩ := hlift v hvU hv0
  have hrv : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i v) ⊓
      Module.End.eigenspace A a) = r := by
    have h := hr zv (by rw [hzv]; exact hvU)
    rw [← hspan zv (by rw [hzv]; exact hvU), hzv] at h
    exact h
  have hvu₀ : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i v) ⊓
      Module.End.eigenspace A a) =
      Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u₀) ⊓
      Module.End.eigenspace A a) := ht hvt
  have hrank : ∀ u ∈ t ∩ U, Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓
      Module.End.eigenspace A a) = r := by
    intro u hu
    have h : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓
        Module.End.eigenspace A a) =
        Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u₀) ⊓
        Module.End.eigenspace A a) := ht hu.1
    rw [h, ← hvu₀, hrv]
  obtain ⟨W, hW, hu₀W, hWsub, τ, hτ, hτW⟩ := boundary_frame_inf_analytic (t ∩ U)
    (htopen.inter hU) σ (fun i ↦ (hσ i).mono Set.inter_subset_right)
    (fun u hu ↦ hli u hu.2) (Module.End.eigenspace A a) hrank u₀ ⟨hu₀t, hu₀⟩
  refine ⟨W, hW, hu₀W, fun u hu ↦ (hWsub hu).2, τ, hτ, hτW, ?_⟩
  intro z hz
  rw [(hτW _ hz).2, hspan z (hWsub hz).2]
