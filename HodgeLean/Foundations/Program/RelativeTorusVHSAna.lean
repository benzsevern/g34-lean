module

public import HodgeLean.Foundations.Program.RelativeTorusVHSDefs
public import HodgeLean.Foundations.Program.VariationHodgePeriod
public import HodgeLean.Foundations.Program.GaussManinToriVHS

@[expose] public section

/-!
# Analytic helpers for the cohomology variation of a B2 torus family

* chart independence of the projection matrices that define `b2b_kodairaSpencer`;
* holomorphy of graph projections along a fixed complement, from a holomorphic frame;
* a Leibniz rule for matrix-valued maps on the base, and the linear algebra comparing the
  derivatives of two graph charts of one curve of lines: the period derivative;
* the comparison with D2's Kodaira--Spencer map for marked period data;
* the evaluation pairing `ℂ ⊗ Hom(Λ, ℚ) ≃ (ℂ ⊗ Λ)^∨`, its compatibility with contragredient
  transport, and holomorphic frames of annihilators: holomorphy of the filtration.
-/

noncomputable section

open CategoryTheory Manifold
open scoped TensorProduct ContDiff Matrix

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section Independence

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
variable (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))

theorem b2bAna_periodLine_of_mem (U : Set B) (hU : IsSimplyConnected U) (b₀ : U) {c : B}
    (hc : c ∈ U) :
    b2b_periodLine L F U hU b₀ c = (b2b_hodgeOne (L.fiber c) (F c)).map
      ((b2b_dualLocalSystem L).flatTransport U hU ⟨c, hc⟩ b₀).toLinearMap :=
  dite_eq_left hc

include E in
/-- Near a point interior to two simply connected sets, the transported Hodge lines agree. -/
theorem b2bAna_periodLine_eventuallyEq (U U' : Set B) (hU : IsSimplyConnected U)
    (hU' : IsSimplyConnected U') (b : B) (hb : b ∈ interior U) (hb' : b ∈ interior U') (hbU : b ∈ U) (hbU' : b ∈ U') :
    ∀ᶠ c in nhds b, b2b_periodLine L F U hU ⟨b, hbU⟩ c =
      b2b_periodLine L F U' hU' ⟨b, hbU'⟩ c := by
  obtain ⟨W, hWo, hbW, hWsub, hj⟩ :=
    d1per_exists_joined_nhds E (isOpen_interior.inter isOpen_interior) ⟨hb, hb'⟩
  have hWU : W ⊆ U := hWsub.trans (Set.inter_subset_left.trans interior_subset)
  have hWU' : W ⊆ U' := hWsub.trans (Set.inter_subset_right.trans interior_subset)
  filter_upwards [hWo.mem_nhds hbW] with c hc
  rw [b2bAna_periodLine_of_mem L F U hU _ (hWU hc), b2bAna_periodLine_of_mem L F U' hU' _ (hWU' hc)]
  congr 1
  apply LinearMap.ext
  intro x
  exact d1per_flatTransport_eq_of_joinedIn (b2b_dualLocalSystem L) U U' hU hU' hWU hWU'
    (hWU hc) hbU (hWU' hc) hbU' (hj c hc) x

theorem b2bAna_projDeriv_eq (U U' : Set B) (hU : IsSimplyConnected U)
    (hU' : IsSimplyConnected U') (b : B) (hb : b ∈ interior U) (hb' : b ∈ interior U') (hbU : b ∈ U) (hbU' : b ∈ U') :
    b2b_projDeriv E L F U hU ⟨b, hbU⟩ = b2b_projDeriv E L F U' hU' ⟨b, hbU'⟩ := by
  have hev : b2b_projMatrix L F U hU ⟨b, hbU⟩ =ᶠ[nhds b] b2b_projMatrix L F U' hU' ⟨b, hbU'⟩ := by
    filter_upwards [b2bAna_periodLine_eventuallyEq E L F U U' hU hU' b hb hb' hbU hbU'] with c hc
    unfold b2b_projMatrix
    rw [hc]
  unfold b2b_projDeriv
  rw [hev.mfderiv_eq]
  rfl

end Independence


section ProjSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
variable {H : Type*} [AddCommGroup H] [Module ℂ H]

open scoped Classical in
/-- The projection onto `G` along `K` when they are complements, and `0` otherwise.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 1, §5 (Grassmannian charts);
Mathlib `Submodule.projectionOnto`. -/
def b2bAna_proj (G K : Submodule ℂ H) : Module.End ℂ H :=
  if h : IsCompl G K then G.subtype ∘ₗ G.projectionOnto K h else 0

example : b2bAna_proj (⊤ : Submodule ℂ ℂ) ⊥ = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [b2bAna_proj, isCompl_top_bot]

theorem b2bAna_proj_of_isCompl {G K : Submodule ℂ H} (h : IsCompl G K) :
    b2bAna_proj G K = G.subtype ∘ₗ G.projectionOnto K h :=
  dite_eq_left h

theorem b2bAna_proj_mem (G K : Submodule ℂ H) (x : H) : b2bAna_proj G K x ∈ G := by
  unfold b2bAna_proj
  split_ifs with h
  · exact (G.projectionOnto K h x).2
  · exact G.zero_mem

theorem b2bAna_proj_of_mem {G K : Submodule ℂ H} (h : IsCompl G K) {x : H} (hx : x ∈ G) :
    b2bAna_proj G K x = x := by
  rw [b2bAna_proj_of_isCompl h]
  simp [Submodule.projectionOnto_apply_of_mem_left h hx]

theorem b2bAna_proj_ker (G K : Submodule ℂ H) {x : H} (hx : x ∈ K) : b2bAna_proj G K x = 0 := by
  unfold b2bAna_proj
  split_ifs with h
  · simp [Submodule.projectionOnto_apply_of_mem_right h hx]
  · rfl

theorem b2bAna_proj_idem (G K : Submodule ℂ H) :
    b2bAna_proj G K ∘ₗ b2bAna_proj G K = b2bAna_proj G K := by
  by_cases h : IsCompl G K
  · apply LinearMap.ext
    intro x
    exact b2bAna_proj_of_mem h (b2bAna_proj_mem G K x)
  · simp [b2bAna_proj, h]

/-- Along a fixed complement `K`, the matrix of the projection onto a family spanned by a
holomorphic frame is holomorphic near a point where the family is a complement of `K`, and the
family stays a complement nearby. -/
theorem b2bAna_proj_contMDiffAt [Module.Finite ℂ H] {W : Set B} (hWo : IsOpen W) {r : ℕ} {σ : Fin r → B → H}
    (hσ : ∀ l, d1_IsHolomorphicOn E (σ l) W) (G : B → Submodule ℂ H)
    (hfr : ∀ c ∈ W, LinearIndependent ℂ (fun l ↦ σ l c) ∧
      Submodule.span ℂ (Set.range fun l ↦ σ l c) = G c)
    (K : Submodule ℂ H) {b₁ : B} (hb₁ : b₁ ∈ W) (hc : IsCompl (G b₁) K) :
    (∀ᶠ c in nhds b₁, IsCompl (G c) K) ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin (Module.finrank ℂ H) → Fin (Module.finrank ℂ H) → ℂ) ω
        (fun c ↦ (show Fin _ → Fin _ → ℂ from LinearMap.toMatrix (Module.finBasis ℂ H)
          (Module.finBasis ℂ H) (b2bAna_proj (G c) K))) b₁ := by
  classical
  obtain ⟨hcv, hcK⟩ := d1per_finBasis_span K
  set cv := fun l ↦ (Module.finBasis ℂ K l : H)
  have h₀ : IsCompl (Submodule.span ℂ (Set.range fun l ↦ σ l b₁))
      (Submodule.span ℂ (Set.range cv)) := by
    rw [(hfr b₁ hb₁).2, hcK]
    exact hc
  obtain ⟨hli₀, hrk⟩ := d1per_linearIndependent_of_isCompl (hfr b₁ hb₁).1 hcv h₀
  set β := Module.finBasis ℂ H
  set w : B → Fin (Module.finrank ℂ H) → H :=
    fun c j ↦ Sum.elim (fun l ↦ σ l c) cv (d1per_sumEquiv hrk j)
  have hent := d1per_frame_entries hrk hσ cv
  have hdetc : ContinuousOn (fun c ↦ (β.toMatrix (w c)).det) W :=
    (d1per_contMDiffOn_det hent).continuousOn
  set O := W ∩ (fun c ↦ (β.toMatrix (w c)).det) ⁻¹' {0}ᶜ
  have hOo : IsOpen O := hdetc.isOpen_inter_preimage hWo isOpen_compl_singleton
  have hbO : b₁ ∈ O := ⟨hb₁, d1per_linearIndependent_iff_det.mp
    ((linearIndependent_equiv (d1per_sumEquiv hrk)).mpr hli₀)⟩
  have hw : ∀ c ∈ O, LinearIndependent ℂ (w c) := fun c hc ↦
    d1per_linearIndependent_iff_det.mpr hc.2
  have hcompl : ∀ c ∈ O, IsCompl (G c) K := by
    intro c hcO
    have h := d1per_isCompl_of_linearIndependent
      ((linearIndependent_equiv (d1per_sumEquiv hrk)).mp (hw c hcO)) hrk
    rwa [(hfr c hcO.1).2, hcK] at h
  refine ⟨Filter.mem_of_superset (hOo.mem_nhds hbO) hcompl, ?_⟩
  set D : Matrix (Fin (Module.finrank ℂ H)) (Fin (Module.finrank ℂ H)) ℂ :=
    Matrix.diagonal (fun j ↦ if (d1per_sumEquiv hrk j).isLeft then 1 else 0)
  have heq : ∀ c ∈ O, LinearMap.toMatrix β β (b2bAna_proj (G c) K) =
      β.toMatrix (w c) * D * (β.toMatrix (w c))⁻¹ := by
    intro c hcO
    have hG : ∀ j', (d1per_sumEquiv hrk j').isLeft → w c j' ∈ G c := by
      intro j' hj'
      obtain ⟨l, hl⟩ := Sum.isLeft_iff.mp hj'
      rw [← (hfr c hcO.1).2]
      simp only [w, hl, Sum.elim_inl]
      exact Submodule.subset_span ⟨l, rfl⟩
    have hK : ∀ j', ¬ (d1per_sumEquiv hrk j').isLeft → w c j' ∈ K := by
      intro j' hj'
      obtain ⟨l, hl⟩ := Sum.isRight_iff.mp (Sum.not_isLeft.mp hj')
      rw [← hcK]
      simp only [w, hl, Sum.elim_inr]
      exact Submodule.subset_span ⟨l, rfl⟩
    rw [b2bAna_proj_of_isCompl (hcompl c hcO)]
    exact d1per_toMatrix_projection (hcompl c hcO) (hw c hcO) _ hG hK
  have hM : ∀ a l, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun c ↦ β.toMatrix (w c) a l) O :=
    fun a l ↦ (hent a l).mono Set.inter_subset_left
  have hdet : ∀ c ∈ O, (β.toMatrix (w c)).det ≠ 0 := fun c hc ↦ hc.2
  have hsmooth : ∀ j k, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω
      (fun c ↦ (β.toMatrix (w c) * D * (β.toMatrix (w c))⁻¹) j k) O := by
    intro j k
    have hMD := d1per_contMDiffOn_mul (M := fun c ↦ β.toMatrix (w c)) (M' := fun _ ↦ D) hM
      (fun _ _ ↦ contMDiffOn_const)
    have hMi := d1per_contMDiffOn_inv (M := fun c ↦ β.toMatrix (w c)) hM hdet
    exact d1per_contMDiffOn_mul (M := fun c ↦ β.toMatrix (w c) * D)
      (M' := fun c ↦ (β.toMatrix (w c))⁻¹) hMD hMi j k
  rw [contMDiffAt_pi_space]
  intro j
  rw [contMDiffAt_pi_space]
  intro k
  refine ((hsmooth j k).contMDiffAt (hOo.mem_nhds hbO)).congr_of_eventuallyEq ?_
  filter_upwards [hOo.mem_nhds hbO] with c hc
  exact congrFun (congrFun (heq c hc) j) k

end ProjSmooth

section Frames

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]

/-- A holomorphic subbundle, transported flatly into the fibre at `b₀` inside a simply connected
set `U`, has a holomorphic frame near every interior point of `U`. -/
theorem b2bAna_transported_frame (L' : d1_LocalSystem B) (G : ∀ b, Submodule ℂ (L'.cFiber b))
    (hG : L'.IsHolomorphicSubbundle E G) (U : Set B) (hU : IsSimplyConnected U) (b₀ : U)
    {b₁ : B} (hb₁ : b₁ ∈ interior U) :
    ∃ W : Set B, IsOpen W ∧ b₁ ∈ W ∧ W ⊆ U ∧ ∃ (r : ℕ) (σ : Fin r → B → L'.cFiber b₀),
      (∀ l, d1_IsHolomorphicOn E (σ l) W) ∧ ∀ c ∈ W, ∀ hc : c ∈ U,
        LinearIndependent ℂ (fun l ↦ σ l c) ∧ Submodule.span ℂ (Set.range fun l ↦ σ l c) =
          (G c).map (L'.flatTransport U hU ⟨c, hc⟩ b₀).toLinearMap := by
  obtain ⟨U', hU', h₁, hU'o, r, s, hs, hspan⟩ := hG b₁
  obtain ⟨W, hWo, hbW, hWsub, hj⟩ := d1per_exists_joined_nhds E (isOpen_interior.inter hU'o)
    ⟨hb₁, h₁⟩
  have hWU : W ⊆ U := hWsub.trans (Set.inter_subset_left.trans interior_subset)
  have hWU' : W ⊆ U' := hWsub.trans Set.inter_subset_right
  have hb₁U : b₁ ∈ U := interior_subset hb₁
  let A := (L'.flatTransport U hU ⟨b₁, hb₁U⟩ b₀).toLinearMap
  have hcoord : ∀ i, ∀ c ∈ W,
      L'.flatCoord U hU b₀ (s i) c = A (L'.flatCoord U' hU' ⟨b₁, h₁⟩ (s i) c) := by
    intro i c hc
    rw [d1per_flatCoord_of_mem L' U hU b₀ _ (hWU hc),
      d1per_flatCoord_of_mem L' U' hU' _ _ (hWU' hc),
      ← d1per_flatTransport_eq_of_joinedIn L' U U' hU hU' hWU hWU' (hWU hc) hb₁U (hWU' hc) h₁
        (hj c hc)]
    exact (d1_LocalSystem.d1per_flatTransport_trans L' U hU _ _ _ _).symm
  refine ⟨W, hWo, hbW, hWU, r, fun i ↦ L'.flatCoord U hU b₀ (s i), fun i ↦ ?_,
    fun c hc hcU ↦ ?_⟩
  · exact d1per_isHolomorphicOn_congr E
      ((d1per_isHolomorphicOn_linear E A (hs i)).mono hWU') (hcoord i)
  · obtain ⟨hli, hsp⟩ := hspan c (hWU' hc)
    set T := L'.flatTransport U hU ⟨c, hcU⟩ b₀
    have hfun : (fun i ↦ L'.flatCoord U hU b₀ (s i) c) = T.toLinearMap ∘ fun i ↦ s i c := by
      funext i
      exact d1per_flatCoord_of_mem L' U hU b₀ _ hcU
    rw [hfun, ← hsp, Submodule.map_span, ← Set.range_comp]
    exact ⟨hli.map' T.toLinearMap (LinearEquiv.ker _), rfl⟩

end Frames

section ProjMatrix

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
variable (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))

theorem b2bAna_filtration_one (Λ : Type) [AddCommGroup Λ] (G : Submodule ℂ (ℂ ⊗[ℤ] Λ)) :
    b2b_filtration Λ G 1 = b2b_hodgeOne Λ G := by
  simp [b2b_filtration, b2b_weightOne]

theorem b2bAna_projMatrix_eq (U : Set B) (hU : IsSimplyConnected U) (b₀ : U) (c : B) :
    b2b_projMatrix L F U hU b₀ c = LinearMap.toMatrix (Module.finBasis ℂ _)
      (Module.finBasis ℂ _) (b2bAna_proj (b2b_periodLine L F U hU b₀ c)
        ((b2b_hodgeOne (L.fiber b₀) (F b₀)).map (sigmaQ _))) := by
  unfold b2b_projMatrix d1_graphProjection b2bAna_proj
  simp only [b2b_weightOne]
  congr 1

/-- The projection matrix of `b2b_kodairaSpencer`, centred at any point `b₀` of `U`, is
holomorphic near an interior point where the transported line is a complement of the conjugate
reference line; the complement condition persists nearby. -/
theorem b2bAna_projMatrix_contMDiffAt (hhol : (b2b_dualLocalSystem L).IsHolomorphicSubbundle E
      (fun b ↦ b2b_filtration (L.fiber b) (F b) 1))
    (U : Set B) (hU : IsSimplyConnected U) (b₀ : U) {b₁ : B} (hb₁ : b₁ ∈ interior U)
    (hc : IsCompl (b2b_periodLine L F U hU b₀ b₁)
      ((b2b_hodgeOne (L.fiber b₀) (F b₀)).map (sigmaQ _))) :
    (∀ᶠ c in nhds b₁, IsCompl (b2b_periodLine L F U hU b₀ c)
      ((b2b_hodgeOne (L.fiber b₀) (F b₀)).map (sigmaQ _))) ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin (Module.finrank ℂ ((b2b_dualLocalSystem L).cFiber b₀)) →
        Fin (Module.finrank ℂ ((b2b_dualLocalSystem L).cFiber b₀)) → ℂ) ω
        (b2b_projMatrix L F U hU b₀) b₁ := by
  obtain ⟨W, hWo, hbW, hWU, r, σ, hσ, hfr⟩ :=
    b2bAna_transported_frame E (b2b_dualLocalSystem L) _ hhol U hU b₀ hb₁
  set G : B → Submodule ℂ ((b2b_dualLocalSystem L).cFiber b₀) := b2b_periodLine L F U hU b₀
  have hfr' : ∀ c ∈ W, LinearIndependent ℂ (fun l ↦ σ l c) ∧
      Submodule.span ℂ (Set.range fun l ↦ σ l c) = G c := by
    intro c hcW
    obtain ⟨h1, h2⟩ := hfr c hcW (hWU hcW)
    refine ⟨h1, ?_⟩
    rw [h2, b2bAna_filtration_one]
    exact (b2bAna_periodLine_of_mem L F U hU b₀ (hWU hcW)).symm
  obtain ⟨hev, hsm⟩ := b2bAna_proj_contMDiffAt hWo hσ G hfr' _ hbW hc
  refine ⟨hev, hsm.congr_of_eventuallyEq ?_⟩
  filter_upwards with c
  exact b2bAna_projMatrix_eq L F U hU b₀ c

end ProjMatrix

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℂ F₂] [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]

/-- Leibniz rule for a continuous bilinear map of two maps on a manifold. -/
theorem b2bAna_mfderiv_bilin (Bm : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {f : B → F₁} {g : B → F₂} {b : B}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F₁) f b) (hg : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F₂) g b)
    (v : E) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₃) (fun c ↦ Bm (f c) (g c)) b v =
      Bm (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₁) f b v) (g b) + Bm (f b) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₂) g b v) := by
  have hf' := hf.hasMFDerivAt
  have hg' := hg.hasMFDerivAt
  have h1 : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, F₁ × F₂) (fun c ↦ (f c, g c)) b
      ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₁) f b).prod (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₂) g b)) :=
    ⟨hf'.1.prodMk hg'.1, hf'.2.prodMk hg'.2⟩
  have h2 : HasMFDerivAt 𝓘(ℂ, F₁ × F₂) 𝓘(ℂ, F₃) (fun p : F₁ × F₂ ↦ Bm p.1 p.2) (f b, g b)
      (Bm.isBoundedBilinearMap.deriv (f b, g b)) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr (Bm.isBoundedBilinearMap.hasFDerivAt _)
  have h := congrArg (fun L ↦ L v) (h2.comp b h1).mfderiv
  refine h.trans ?_
  change Bm.isBoundedBilinearMap.deriv (f b, g b) (_, _) = _
  rw [IsBoundedBilinearMap.deriv_apply]
  exact add_comm _ _

theorem b2bAna_mfderiv_clm (Lm : F₁ →L[ℂ] F₂) {f : B → F₁} {b : B}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F₁) f b) (v : E) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₂) (fun c ↦ Lm (f c)) b v = Lm (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₁) f b v) := by
  have h2 : HasMFDerivAt 𝓘(ℂ, F₁) 𝓘(ℂ, F₂) Lm (f b) Lm :=
    hasMFDerivAt_iff_hasFDerivAt.mpr Lm.hasFDerivAt
  exact congrArg (fun L ↦ L v) (h2.comp b hf.hasMFDerivAt).mfderiv

theorem b2bAna_mdifferentiableAt_bilin (Bm : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {f : B → F₁} {g : B → F₂}
    {b : B} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F₁) f b)
    (hg : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F₂) g b) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F₃) (fun c ↦ Bm (f c) (g c)) b :=
  Differentiable.comp_mdifferentiableAt (g := fun p : F₁ × F₂ ↦ Bm p.1 p.2)
    (f := fun c ↦ (f c, g c)) Bm.isBoundedBilinearMap.differentiable (hf.prodMk_space hg)

theorem b2bAna_mdifferentiableAt_clm (Lm : F₁ →L[ℂ] F₂) {f : B → F₁} {b : B}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F₁) f b) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F₂) (fun c ↦ Lm (f c)) b :=
  ((hasMFDerivAt_iff_hasFDerivAt.mpr Lm.hasFDerivAt).comp b hf.hasMFDerivAt).mdifferentiableAt

/-- Matrix multiplication on matrices stored as functions, as a continuous bilinear map.
Source: Bourbaki, *Algèbre*, ch. II, §10 (matrices); Mathlib `Matrix.mul_apply`. -/
def b2bAna_mm (a b c : ℕ) :
    (Fin a → Fin b → ℂ) →L[ℂ] (Fin b → Fin c → ℂ) →L[ℂ] (Fin a → Fin c → ℂ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      LinearMap.mk₂ ℂ (fun X Y i k ↦ ∑ j, X i j * Y j k)
        (fun X X' Y ↦ by funext i k; simp [add_mul, Finset.sum_add_distrib])
        (fun r X Y ↦ by funext i k; simp [Finset.mul_sum, mul_assoc])
        (fun X Y Y' ↦ by funext i k; simp [mul_add, Finset.sum_add_distrib])
        (fun r X Y ↦ by funext i k; simp [Finset.mul_sum, mul_left_comm]))

example (X Y : Fin 1 → Fin 1 → ℂ) : b2bAna_mm 1 1 1 X Y 0 0 = X 0 0 * Y 0 0 := by
  simp [b2bAna_mm]

theorem b2bAna_mm_apply {a b c : ℕ} (X : Fin a → Fin b → ℂ) (Y : Fin b → Fin c → ℂ) :
    b2bAna_mm a b c X Y = fun i k ↦ ∑ j, X i j * Y j k := rfl

theorem b2bAna_mm_toMatrix {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃] {a b c : ℕ} (β₁ : Module.Basis (Fin c) ℂ V₁)
    (β₂ : Module.Basis (Fin b) ℂ V₂) (β₃ : Module.Basis (Fin a) ℂ V₃) (f : V₂ →ₗ[ℂ] V₃)
    (g : V₁ →ₗ[ℂ] V₂) :
    b2bAna_mm a b c (LinearMap.toMatrix β₂ β₃ f) (LinearMap.toMatrix β₁ β₂ g) =
      LinearMap.toMatrix β₁ β₃ (f ∘ₗ g) := by
  rw [LinearMap.toMatrix_comp β₁ β₂ β₃]
  funext i k
  exact (Matrix.mul_apply (M := LinearMap.toMatrix β₂ β₃ f) (N := LinearMap.toMatrix β₁ β₂ g)).symm

/-- `Matrix.toLin` on matrices stored as functions.
Source: Bourbaki, *Algèbre*, ch. II, §10; Mathlib `Matrix.toLin`. -/
def b2bAna_toLin {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {a c : ℕ} (β₁ : Module.Basis (Fin c) ℂ V₁) (β₂ : Module.Basis (Fin a) ℂ V₂) :
    (Fin a → Fin c → ℂ) ≃ₗ[ℂ] (V₁ →ₗ[ℂ] V₂) :=
  Matrix.toLin β₁ β₂

example : b2bAna_toLin (Module.Basis.singleton (Fin 1) ℂ) (Module.Basis.singleton (Fin 1) ℂ)
    0 = 0 := map_zero _

theorem b2bAna_toLin_mm {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃] {a b c : ℕ} (β₁ : Module.Basis (Fin c) ℂ V₁)
    (β₂ : Module.Basis (Fin b) ℂ V₂) (β₃ : Module.Basis (Fin a) ℂ V₃)
    (X : Fin a → Fin b → ℂ) (Y : Fin b → Fin c → ℂ) :
    b2bAna_toLin β₁ β₃ (b2bAna_mm a b c X Y) = b2bAna_toLin β₂ β₃ X ∘ₗ b2bAna_toLin β₁ β₂ Y := by
  have hX : X = LinearMap.toMatrix β₂ β₃ (b2bAna_toLin β₂ β₃ X) :=
    (LinearMap.toMatrix_toLin β₂ β₃ X).symm
  have hY : Y = LinearMap.toMatrix β₁ β₂ (b2bAna_toLin β₁ β₂ Y) :=
    (LinearMap.toMatrix_toLin β₁ β₂ Y).symm
  conv_lhs => rw [hX, hY]
  rw [b2bAna_mm_toMatrix]
  exact Matrix.toLin_toMatrix β₁ β₃ _

end Calculus

section DerivAlgebra

/-- The linear algebra of the derivative of two graph charts of one curve of subspaces: `π` is
the projection onto `G` along `K` at the base point, `D` the derivative of the chart along `K`,
`D₀` that of the chart along `K₀` after the identification `T`.  Then `D₀ = 0` exactly when `D`
maps `G` into `G`. -/
theorem b2bAna_deriv_alg {H H₀ : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup H₀]
    [Module ℂ H₀] (G K : Submodule ℂ H) (G₀ K₀ : Submodule ℂ H₀) (hGK : IsCompl G K)
    (hGK₀ : IsCompl G₀ K₀) (T : H →ₗ[ℂ] H₀) (hT : Function.Injective T) (hTG : G.map T = G₀)
    (π D : Module.End ℂ H) (π₀ D₀ : Module.End ℂ H₀) (hπ : ∀ x ∈ G, π x = x)
    (hπ₀r : ∀ y, π₀ y ∈ G₀) (h1 : D ∘ₗ π + π ∘ₗ D = D) (h2 : ∀ k ∈ K, D k = 0)
    (h3 : ∀ k ∈ K₀, D₀ k = 0) (h4 : D₀ ∘ₗ T ∘ₗ π + π₀ ∘ₗ T ∘ₗ D = T ∘ₗ D) :
    D₀ = 0 ↔ ∀ x ∈ G, D x ∈ G := by
  constructor
  · intro hD x _
    have h := LinearMap.congr_fun h4 x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hD, LinearMap.zero_apply,
      zero_add] at h
    have hmem : T (D x) ∈ G₀ := h ▸ hπ₀r _
    rw [← hTG] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    rwa [← hT hyx]
  · intro hG
    have hDG : ∀ x ∈ G, D x = 0 := by
      intro x hx
      have h := LinearMap.congr_fun h1 x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, hπ x hx, hπ _ (hG x hx)] at h
      have : D x + D x - D x = D x - D x := by rw [h]
      simpa using this
    have hD : ∀ z, D z = 0 := by
      intro z
      have hz : z ∈ G ⊔ K := hGK.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨g, hg, k, hk, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add, hDG g hg, h2 k hk, add_zero]
    apply LinearMap.ext
    intro y
    have hy : y ∈ G₀ ⊔ K₀ := hGK₀.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨g, hg, k, hk, rfl⟩ := Submodule.mem_sup.mp hy
    rw [← hTG] at hg
    obtain ⟨x, hx, rfl⟩ := hg
    have h := LinearMap.congr_fun h4 x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hπ x hx, hD, map_zero,
      add_zero] at h
    rw [map_add, h, h3 k hk, add_zero, LinearMap.zero_apply]

end DerivAlgebra

section PeriodDerivative

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
variable (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))

theorem b2bAna_periodLine_self (U : Set B) (hU : IsSimplyConnected U) (b : U) :
    b2b_periodLine L F U hU b b = b2b_hodgeOne (L.fiber b) (F b) := by
  rw [b2bAna_periodLine_of_mem L F U hU b b.2]
  have h : ∀ y, (b2b_dualLocalSystem L).flatTransport U hU ⟨b, b.2⟩ b y = y :=
    fun y ↦ d1_LocalSystem.d1per_flatTransport_self _ U hU b y
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h y).symm ▸ hy
  · intro hx
    exact ⟨x, hx, h x⟩

theorem b2bAna_periodLine_trans (U : Set B) (hU : IsSimplyConnected U) (b₀ b : U) {c : B}
    (hc : c ∈ U) :
    b2b_periodLine L F U hU b₀ c = (b2b_periodLine L F U hU b c).map
      ((b2b_dualLocalSystem L).flatTransport U hU b b₀).toLinearMap := by
  rw [b2bAna_periodLine_of_mem L F U hU b₀ hc, b2bAna_periodLine_of_mem L F U hU b hc]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, d1_LocalSystem.d1per_flatTransport_trans _ U hU _ _ _ y⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (d1_LocalSystem.d1per_flatTransport_trans _ U hU _ _ _ y).symm⟩

/-- The kernel of the derivative at `b` of the projection matrix centred at `b₀` is the kernel
of the Kodaira--Spencer map at `b`: the two graph charts, centred at `F¹_{b₀}` and at `F¹_b`,
of the same curve of lines have proportional differentials. -/
theorem b2bAna_ker_projDeriv
    (hhol : (b2b_dualLocalSystem L).IsHolomorphicSubbundle E
      (fun c ↦ b2b_filtration (L.fiber c) (F c) 1))
    (U : Set B) (hU : IsSimplyConnected U) (b₀ b : U) (hbint : (b : B) ∈ interior U)
    (hcb : IsCompl (b2b_hodgeOne (L.fiber b) (F b))
      ((b2b_hodgeOne (L.fiber b) (F b)).map (sigmaQ _)))
    (hc₀ : ∀ᶠ c in nhds (b : B), IsCompl (b2b_periodLine L F U hU b₀ c)
      ((b2b_hodgeOne (L.fiber b₀) (F b₀)).map (sigmaQ _))) :
    LinearMap.ker (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin (Module.finrank ℂ ((b2b_dualLocalSystem L).cFiber b₀)) →
        Fin (Module.finrank ℂ ((b2b_dualLocalSystem L).cFiber b₀)) → ℂ)
        (b2b_projMatrix L F U hU b₀) b).toLinearMap =
      LinearMap.ker (b2b_kodairaSpencer E L F U hU b) := by
  classical
  set H := (b2b_dualLocalSystem L).cFiber b
  set H₀ := (b2b_dualLocalSystem L).cFiber b₀
  set n := Module.finrank ℂ H
  set n₀ := Module.finrank ℂ H₀
  set β := Module.finBasis ℂ H
  set β₀ := Module.finBasis ℂ H₀
  set G := b2b_hodgeOne (L.fiber b) (F b)
  set K := G.map (sigmaQ ((b2b_dualLocalSystem L).fiber b))
  set K₀ := (b2b_hodgeOne (L.fiber b₀) (F b₀)).map (sigmaQ ((b2b_dualLocalSystem L).fiber b₀))
  set T := (b2b_dualLocalSystem L).flatTransport U hU b b₀
  set M := b2b_projMatrix L F U hU b
  set M₀ := b2b_projMatrix L F U hU b₀
  set π : B → Module.End ℂ H := fun c ↦ b2bAna_proj (b2b_periodLine L F U hU b c) K
  set π₀ : B → Module.End ℂ H₀ := fun c ↦ b2bAna_proj (b2b_periodLine L F U hU b₀ c) K₀
  have hself : b2b_periodLine L F U hU b b = G := b2bAna_periodLine_self L F U hU b
  have hG₀ : G.map T.toLinearMap = b2b_periodLine L F U hU b₀ b := by
    rw [b2bAna_periodLine_trans L F U hU b₀ b b.2, hself]
  have hdM : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, Fin n → Fin n → ℂ) M b :=
    ((b2bAna_projMatrix_contMDiffAt E L F hhol U hU b hbint (hself ▸ hcb)).2).mdifferentiableAt
      (by simp)
  have hdM₀ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, Fin n₀ → Fin n₀ → ℂ) M₀ b :=
    ((b2bAna_projMatrix_contMDiffAt E L F hhol U hU b₀ hbint hc₀.self_of_nhds).2).mdifferentiableAt
      (by simp)
  ext v
  set D : Fin n → Fin n → ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → Fin n → ℂ) M b v
  set D₀ : Fin n₀ → Fin n₀ → ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n₀ → Fin n₀ → ℂ) M₀ b v
  have hker : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      (β' : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
      (N : B → Fin (Module.finrank ℂ V) → Fin (Module.finrank ℂ V) → ℂ)
      (hN : MDifferentiableAt 𝓘(ℂ, E)
        𝓘(ℂ, Fin (Module.finrank ℂ V) → Fin (Module.finrank ℂ V) → ℂ) N b)
      (k : V) (hk : ∀ c, b2bAna_toLin β' β' (N c) k = 0),
      b2bAna_toLin β' β' (mfderiv 𝓘(ℂ, E)
        𝓘(ℂ, Fin (Module.finrank ℂ V) → Fin (Module.finrank ℂ V) → ℂ) N b v) k = 0 := by
    intro V _ _ _ β' N hN k hk
    set β₁ := Module.Basis.singleton (Fin 1) ℂ
    set ks := (b2bAna_toLin β₁ β').symm (LinearMap.toSpanSingleton ℂ V k)
    have hks : b2bAna_toLin β₁ β' ks = LinearMap.toSpanSingleton ℂ V k :=
      LinearEquiv.apply_symm_apply _ _
    have hfun : (fun c ↦ (b2bAna_mm _ _ 1).flip ks (N c)) = fun _ ↦ 0 := by
      funext c
      rw [ContinuousLinearMap.flip_apply]
      apply (b2bAna_toLin β₁ β').injective
      rw [b2bAna_toLin_mm β₁ β' β', hks, map_zero]
      apply LinearMap.ext
      intro a
      simp [hk c]
    have h := b2bAna_mfderiv_clm ((b2bAna_mm _ _ 1).flip ks) hN v
    rw [hfun, mfderiv_const] at h
    set D' : Fin (Module.finrank ℂ V) → Fin (Module.finrank ℂ V) → ℂ := mfderiv 𝓘(ℂ, E)
        𝓘(ℂ, Fin (Module.finrank ℂ V) → Fin (Module.finrank ℂ V) → ℂ) N b v with hD'
    have h0 : b2bAna_mm _ _ 1 D' ks = 0 := h.symm
    have h' := congrArg (b2bAna_toLin β₁ β') h0
    rw [b2bAna_toLin_mm β₁ β' β', hks, map_zero] at h'
    have h'' := LinearMap.congr_fun h' 1
    simpa using h''
  -- the matrices as endomorphisms
  have hMπ : ∀ c, b2bAna_toLin β β (M c) = π c := by
    intro c
    show Matrix.toLin β β (b2b_projMatrix L F U hU b c) = _
    rw [b2bAna_projMatrix_eq]
    exact Matrix.toLin_toMatrix β β _
  have hM₀π : ∀ c, b2bAna_toLin β₀ β₀ (M₀ c) = π₀ c := by
    intro c
    show Matrix.toLin β₀ β₀ (b2b_projMatrix L F U hU b₀ c) = _
    rw [b2bAna_projMatrix_eq]
    exact Matrix.toLin_toMatrix β₀ β₀ _
  set 𝒟 := b2bAna_toLin β β D
  set 𝒟₀ := b2bAna_toLin β₀ β₀ D₀
  -- idempotency
  have h1 : 𝒟 ∘ₗ π b + π b ∘ₗ 𝒟 = 𝒟 := by
    have hfun : (fun c ↦ b2bAna_mm n n n (M c) (M c)) = M := by
      funext c
      apply (b2bAna_toLin β β).injective
      rw [b2bAna_toLin_mm β β β, hMπ, b2bAna_proj_idem]
    have h : D = b2bAna_mm n n n D (M b) + b2bAna_mm n n n (M b) D := by
      have := b2bAna_mfderiv_bilin (b2bAna_mm n n n) hdM hdM v
      rw [hfun] at this
      exact this
    have h' := congrArg (b2bAna_toLin β β) h
    rw [map_add, b2bAna_toLin_mm β β β, b2bAna_toLin_mm β β β, hMπ] at h'
    exact h'.symm
  have h2 : ∀ k ∈ K, 𝒟 k = 0 := fun k hk ↦
    hker β M hdM k (fun c ↦ by rw [hMπ]; exact b2bAna_proj_ker _ _ hk)
  have h3 : ∀ k ∈ K₀, 𝒟₀ k = 0 := fun k hk ↦
    hker β₀ M₀ hdM₀ k (fun c ↦ by rw [hM₀π]; exact b2bAna_proj_ker _ _ hk)
  -- the two charts have the same image
  set A := (b2bAna_toLin β β₀).symm T.toLinearMap
  have hA : b2bAna_toLin β β₀ A = T.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have h4 : 𝒟₀ ∘ₗ T.toLinearMap ∘ₗ π b + π₀ b ∘ₗ T.toLinearMap ∘ₗ 𝒟 = T.toLinearMap ∘ₗ 𝒟 := by
    have hev : (fun c ↦ b2bAna_mm n₀ n₀ n (M₀ c) (b2bAna_mm n₀ n n A (M c))) =ᶠ[nhds (b : B)]
        (fun c ↦ b2bAna_mm n₀ n n A (M c)) := by
      filter_upwards [hc₀, isOpen_interior.mem_nhds hbint] with c hc hcU
      apply (b2bAna_toLin β β₀).injective
      rw [b2bAna_toLin_mm β β₀ β₀, b2bAna_toLin_mm β β β₀, hA, hMπ, hM₀π]
      apply LinearMap.ext
      intro x
      have hmem : T (π c x) ∈ b2b_periodLine L F U hU b₀ c := by
        rw [b2bAna_periodLine_trans L F U hU b₀ b (interior_subset hcU)]
        exact ⟨π c x, b2bAna_proj_mem _ _ x, rfl⟩
      exact b2bAna_proj_of_mem hc hmem
    have hdA : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, Fin n₀ → Fin n → ℂ)
        (fun c ↦ b2bAna_mm n₀ n n A (M c)) b :=
      b2bAna_mdifferentiableAt_bilin (b2bAna_mm n₀ n n) mdifferentiableAt_const hdM
    have h' : b2bAna_mm n₀ n₀ n D₀ (b2bAna_mm n₀ n n A (M b)) +
        b2bAna_mm n₀ n₀ n (M₀ b) (b2bAna_mm n₀ n n A D) = b2bAna_mm n₀ n n A D := by
      have hEq := congrArg (fun L ↦ L v)
        (hev.mfderiv_eq (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, Fin n₀ → Fin n → ℂ)))
      have hL := b2bAna_mfderiv_bilin (b2bAna_mm n₀ n₀ n) hdM₀ hdA v
      have hR := b2bAna_mfderiv_clm (b2bAna_mm n₀ n n A) hdM v
      have h := hL.symm.trans (hEq.trans hR)
      rw [hR] at h
      exact h
    have h'' := congrArg (b2bAna_toLin β β₀) h'
    rw [map_add, b2bAna_toLin_mm β β₀ β₀, b2bAna_toLin_mm β β₀ β₀, b2bAna_toLin_mm β β β₀,
      b2bAna_toLin_mm β β β₀, hA, hMπ, hM₀π] at h''
    exact h''
  have hπ : ∀ x ∈ G, π b x = x := by
    intro x hx
    show b2bAna_proj (b2b_periodLine L F U hU b b) K x = x
    rw [hself]
    exact b2bAna_proj_of_mem hcb hx
  have alg := b2bAna_deriv_alg G K (b2b_periodLine L F U hU b₀ b) K₀ hcb hc₀.self_of_nhds
    T.toLinearMap T.injective hG₀ (π b) 𝒟 (π₀ b) 𝒟₀ hπ (fun y ↦ b2bAna_proj_mem _ _ y) h1 h2 h3 h4
  have hL : D₀ = 0 ↔ 𝒟₀ = 0 :=
    ⟨fun h ↦ by simp only [𝒟₀, h, map_zero],
      fun h ↦ (b2bAna_toLin β₀ β₀).injective (h.trans (map_zero _).symm)⟩
  have hR : b2b_kodairaSpencer E L F U hU b v = 0 ↔ ∀ x ∈ G, 𝒟 x ∈ G := by
    constructor
    · intro h x hx
      have := LinearMap.congr_fun h ⟨x, hx⟩
      exact (Submodule.Quotient.mk_eq_zero G).mp this
    · intro h
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      exact (Submodule.Quotient.mk_eq_zero G).mpr (h x hx)
  rw [LinearMap.mem_ker]
  show _ ↔ b2b_kodairaSpencer E L F U hU b v = 0
  exact hL.trans (alg.trans hR.symm)

end PeriodDerivative

section PeriodChart

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E B] in
theorem b2bAna_graphProjection_one {V : Type*} [AddCommGroup V] [Module ℚ V]
    (G₀ G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) :
    d1_graphProjection 1 G₀ G 1 = b2bAna_proj (G 1) ((G₀ 1).map (sigmaQ V)) := by
  unfold d1_graphProjection b2bAna_proj
  congr 1

variable [IsManifold 𝓘(ℂ, E) ω B] (L : b2_LatticeLocalSystem B)
  (F : ∀ b, Submodule ℂ (L.cFiber b)) (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
  (hhol : ∀ p, (b2b_dualLocalSystem L).IsHolomorphicSubbundle E
    (fun b ↦ b2b_filtration (L.fiber b) (F b) p))
  (htr : (b2b_dualLocalSystem L).IsTransversal E
    (fun p b ↦ b2b_filtration (L.fiber b) (F b) p))
  (hflat : ∀ (b b' : B) (γ : Path.Homotopic.Quotient b b')
    (x y : (b2b_dualLocalSystem L).fiber b),
    b2b_dualForm (L.fiber b') (Q b') ((b2b_dualLocalSystem L).transport γ x)
      ((b2b_dualLocalSystem L).transport γ y) = b2b_dualForm (L.fiber b) (Q b) x y)
  (hpol : ∀ b, d1_IsPolarizedFiltration 1 (b2b_dualForm (L.fiber b) (Q b))
    (b2b_filtration (L.fiber b) (F b)))

theorem b2bAna_periodMap_one (U : Set B) (hU : IsSimplyConnected U) (b₀ : U) (c : B) :
    d1_periodMap (b2b_mkVHS E L F Q hhol htr hflat hpol) U hU b₀ c 1 =
      b2b_periodLine L F U hU b₀ c := by
  by_cases hc : c ∈ U
  · rw [d1per_periodMap_of_mem _ U hU b₀ hc, b2bAna_periodLine_of_mem L F U hU b₀ hc]
    show (b2b_filtration (L.fiber c) (F c) 1).map _ = _
    rw [b2bAna_filtration_one]
    rfl
  · have h1 : d1_periodMap (b2b_mkVHS E L F Q hhol htr hflat hpol) U hU b₀ c 1 =
        b2b_filtration (L.fiber b₀) (F b₀) 1 := dite_eq_right hc
    have h2 : b2b_periodLine L F U hU b₀ c = b2b_hodgeOne (L.fiber b₀) (F b₀) := dite_eq_right hc
    rw [h1, h2]
    exact b2bAna_filtration_one _ _

theorem b2bAna_chartPeriod_eq (U : Set B) (hU : IsSimplyConnected U) (b₀ : U) (c : B) :
    d1_chartPeriod (b2b_mkVHS E L F Q hhol htr hflat hpol) U hU b₀ 1 1 c =
      fun _ ↦ b2b_projMatrix L F U hU b₀ c := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [b2bAna_projMatrix_eq]
  show LinearMap.toMatrix _ _ (d1_graphProjection 1 _ _ (1 + ((0 : Fin 1) : ℕ))) = _
  rw [show (1 : ℤ) + ((0 : Fin 1) : ℕ) = 1 by simp, b2bAna_graphProjection_one,
    b2bAna_periodMap_one]
  rfl

/-- D1's chart period map of the cohomology VHS and the B2 Kodaira--Spencer map have the same
kernel at every point of the chart domain. -/
theorem b2bAna_periodDerivative (U : Set B) (hU : IsSimplyConnected U) (b₀ b : U)
    (hb : (b : B) ∈ d1_chartDomain (b2b_mkVHS E L F Q hhol htr hflat hpol) U hU b₀ 1 1) :
    LinearMap.ker (show E →L[ℂ] (Fin 1 →
        Fin (Module.finrank ℂ ((b2b_mkVHS E L F Q hhol htr hflat hpol).L.cFiber b₀)) →
        Fin (Module.finrank ℂ ((b2b_mkVHS E L F Q hhol htr hflat hpol).L.cFiber b₀)) → ℂ) from
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin 1 →
        Fin (Module.finrank ℂ ((b2b_mkVHS E L F Q hhol htr hflat hpol).L.cFiber b₀)) →
        Fin (Module.finrank ℂ ((b2b_mkVHS E L F Q hhol htr hflat hpol).L.cFiber b₀)) → ℂ)
        (d1_chartPeriod (b2b_mkVHS E L F Q hhol htr hflat hpol) U hU b₀ 1 1) b).toLinearMap =
      LinearMap.ker (b2b_kodairaSpencer E L F U hU b) := by
  set V := b2b_mkVHS E L F Q hhol htr hflat hpol
  have hsub : {c | c ∈ U ∧
      d1_periodMap V U hU b₀ c ∈ d1_chartDomainSet V.weight (d1_refFiltration V b₀) 1 1} ⊆ U :=
    fun _ hc ↦ hc.1
  have hint : (b : B) ∈ interior U := interior_mono hsub hb
  have hcb : IsCompl (b2b_hodgeOne (L.fiber b) (F b))
      ((b2b_hodgeOne (L.fiber b) (F b)).map (sigmaQ _)) := by
    have h := (hpol b).hodge.isCompl 1
    rw [show (1 : ℤ) - 1 + 1 = 1 by norm_num, b2bAna_filtration_one] at h
    exact h
  have hc₀ : ∀ᶠ c in nhds (b : B), IsCompl (b2b_periodLine L F U hU b₀ c)
      ((b2b_hodgeOne (L.fiber b₀) (F b₀)).map (sigmaQ _)) := by
    filter_upwards [isOpen_interior.mem_nhds hb] with c hc
    have h : IsCompl (d1_periodMap V U hU b₀ c (1 + ((0 : Fin 1) : ℕ)))
        ((d1_refFiltration V b₀ (V.weight - (1 + ((0 : Fin 1) : ℕ)) + 1)).map (sigmaQ _)) :=
      (interior_subset hc).2 0
    rw [show (1 : ℤ) + ((0 : Fin 1) : ℕ) = 1 by simp, b2bAna_periodMap_one,
      show V.weight - 1 + 1 = 1 by norm_num [V, b2b_mkVHS]] at h
    have href : d1_refFiltration V b₀ 1 = b2b_hodgeOne (L.fiber b₀) (F b₀) :=
      b2bAna_filtration_one _ _
    rw [href] at h
    exact h
  have hP := ((b2bAna_projMatrix_contMDiffAt E L F (hhol 1) U hU b₀ hint
    hc₀.self_of_nhds).2).mdifferentiableAt (by simp)
  have hcore := b2bAna_ker_projDeriv E L F (hhol 1) U hU b₀ b hint hcb hc₀
  rw [← hcore]
  have hcp : d1_chartPeriod V U hU b₀ 1 1 =
      fun c ↦ ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℂ _)
        (b2b_projMatrix L F U hU b₀ c) :=
    funext (b2bAna_chartPeriod_eq E L F Q hhol htr hflat hpol U hU b₀)
  have key := b2bAna_mfderiv_clm
    (ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℂ
      (Fin (Module.finrank ℂ ((b2b_dualLocalSystem L).cFiber b₀)) →
        Fin (Module.finrank ℂ ((b2b_dualLocalSystem L).cFiber b₀)) → ℂ))) hP
  ext v
  simp only [LinearMap.mem_ker]
  rw [hcp]
  constructor
  · intro h
    exact congrFun ((key v).symm.trans h) 0
  · intro h
    refine (key v).trans ?_
    funext i
    exact h

end PeriodChart

section Marked

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
variable {g : ℕ}

theorem b2bAna_constDual_transport (W : Type) [AddCommGroup W] [Module.Free ℤ W]
    [Module.Finite ℤ W] {b b' : B} (γ : Path.Homotopic.Quotient b b')
    (φ : (b2b_dualLocalSystem (b2_constLocalSystem B W)).fiber b) :
    (b2b_dualLocalSystem (b2_constLocalSystem B W)).transport γ φ = φ := by
  apply LinearMap.ext
  intro x
  rfl

theorem b2bAna_constDual_flatTransport (W : Type) [AddCommGroup W] [Module.Free ℤ W]
    [Module.Finite ℤ W] (U : Set B) (hU : IsSimplyConnected U) (c c' : U)
    (z : (b2b_dualLocalSystem (b2_constLocalSystem B W)).cFiber c) :
    (b2b_dualLocalSystem (b2_constLocalSystem B W)).flatTransport U hU c c' z = z := by
  unfold d1_LocalSystem.flatTransport
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul a φ =>
      rw [LinearEquiv.baseChange_tmul, b2bAna_constDual_transport]
      rfl
  | add z z' hz hz' =>
      rw [map_add, hz, hz']
      rfl

/-- The marked identification `ℂ ⊗ Hom(ℤ^{2g}, ℚ) ≃ ℂ ⊗ ℚ^{2g}`.
Source: Bourbaki, *Algèbre*, ch. II, §5 (extension of scalars); Birkenhake--Lange, §1.1. -/
abbrev b2bAna_e (g : ℕ) :
    ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ) ≃ₗ[ℂ] ℂ ⊗[ℚ] (Fin (2 * g) → ℚ) :=
  LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv g)

example (g : ℕ) : b2bAna_e g 0 = 0 := map_zero _

theorem b2bAna_constDual_periodLine (U : Set B) (hU : IsSimplyConnected U) (b₀ : U)
    (P : B → Fin g → Fin (2 * g) → ℂ) {c : B} (hc : c ∈ U) :
    b2b_periodLine (d2b_localSystem B g) (fun c ↦ d2b_homologyF (P c)) U hU b₀ c =
      b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF (P c)) := by
  refine (b2bAna_periodLine_of_mem _ _ U hU b₀ hc).trans ?_
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (b2bAna_constDual_flatTransport (Fin (2 * g) → ℤ) U hU ⟨c, hc⟩ b₀ y).symm ▸ hy
  · intro hz
    exact ⟨z, hz, b2bAna_constDual_flatTransport (Fin (2 * g) → ℤ) U hU ⟨c, hc⟩ b₀ z⟩

/-- The section `c ↦ e⁻¹ (φ ∘ P_c)` of the marked Hodge line, linear in the period matrix.
Source: Birkenhake--Lange, *Complex Abelian Varieties*, 2nd ed., §1.4 (`H^{1,0}` of a complex
torus). -/
def b2bAna_sect (φ : Module.Dual ℂ (Fin g → ℂ)) :
    (Fin g → Fin (2 * g) → ℂ) →ₗ[ℂ] ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ) :=
  (b2bAna_e g).symm.toLinearMap ∘ₗ d2_evalBilin.flip φ

example (φ : Module.Dual ℂ (Fin g → ℂ)) : b2bAna_sect φ 0 = 0 := map_zero _

theorem b2bAna_sect_apply (φ : Module.Dual ℂ (Fin g → ℂ)) (P : Fin g → Fin (2 * g) → ℂ) :
    b2bAna_sect φ P = (b2bAna_e g).symm (d2_evalBilin P φ) := rfl

theorem b2bAna_isHolomorphicOn_of_contMDiff {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℂ F'] [FiniteDimensional ℂ F'] {f : B → F'}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F') ω f) (S : Set B) : d1_IsHolomorphicOn E f S :=
  ((LinearMap.toContinuousLinearMap (d1_coord F').toLinearMap).contMDiff.comp hf).contMDiffOn

theorem b2bAna_map_hodgeOne_symm
    (hmark : ∀ P : Fin g → Fin (2 * g) → ℂ,
      (b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF P)).map (b2bAna_e g).toLinearMap =
        d2_hodgeOne P) (P : Fin g → Fin (2 * g) → ℂ) :
    (d2_hodgeOne P).map (b2bAna_e g).symm.toLinearMap =
      b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF P) := by
  rw [← hmark P]
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have he : (b2bAna_e g).symm.toLinearMap ((b2bAna_e g).toLinearMap w) = w :=
      (b2bAna_e g).symm_apply_apply w
    rw [he]
    exact hw
  · intro hz
    exact ⟨b2bAna_e g z, ⟨z, hz, rfl⟩, (b2bAna_e g).symm_apply_apply z⟩

theorem b2bAna_mem_hodgeOne
    (hmark : ∀ P : Fin g → Fin (2 * g) → ℂ,
      (b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF P)).map (b2bAna_e g).toLinearMap =
        d2_hodgeOne P) (P : Fin g → Fin (2 * g) → ℂ) (φ : Module.Dual ℂ (Fin g → ℂ)) :
    b2bAna_sect φ P ∈ b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF P) := by
  rw [← b2bAna_map_hodgeOne_symm hmark P]
  exact ⟨_, ⟨φ, rfl⟩, rfl⟩

/-- The marked Hodge line has the holomorphic frame `c ↦ e⁻¹ (φ_i ∘ P_c)`, with `φ_i` the dual
basis. -/
theorem b2bAna_marked_frame
    (hmark : ∀ P : Fin g → Fin (2 * g) → ℂ,
      (b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF P)).map (b2bAna_e g).toLinearMap =
        d2_hodgeOne P) (X : d2_MarkedPeriodFamily E B g) (S : Set B) :
    (∀ i, d1_IsHolomorphicOn E
      (fun c ↦ b2bAna_sect ((Pi.basisFun ℂ (Fin g)).dualBasis i) (X.period c)) S) ∧
    ∀ c, LinearIndependent ℂ
        (fun i ↦ b2bAna_sect ((Pi.basisFun ℂ (Fin g)).dualBasis i) (X.period c)) ∧
      Submodule.span ℂ (Set.range
        fun i ↦ b2bAna_sect ((Pi.basisFun ℂ (Fin g)).dualBasis i) (X.period c)) =
        b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF (X.period c)) := by
  set φ := (Pi.basisFun ℂ (Fin g)).dualBasis
  have h : ∀ c, (fun i ↦ b2bAna_sect (φ i) (X.period c)) =
      ((b2bAna_e g).symm.toLinearMap ∘ₗ d2_evalBilin (X.period c)) ∘ φ := by
    intro c
    funext i
    rfl
  refine ⟨fun i ↦ ?_, fun c ↦ ⟨?_, ?_⟩⟩
  · exact d1per_isHolomorphicOn_linear E (b2bAna_sect (φ i))
      (b2bAna_isHolomorphicOn_of_contMDiff X.holomorphic S)
  · have hinj : Function.Injective ((b2bAna_e g).symm.toLinearMap ∘ₗ d2_evalBilin (X.period c)) :=
      (b2bAna_e g).symm.injective.comp (d2v_evalBilin_injective (X.isPeriod c))
    rw [h c]
    exact φ.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hinj)
  · rw [h c, Set.range_comp, ← Submodule.map_span, φ.span_eq, Submodule.map_top,
      LinearMap.range_comp, ← b2bAna_map_hodgeOne_symm hmark]
    rfl

end Marked

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
variable {g : ℕ}

theorem b2bAna_toLin_projMatrix (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (U : Set B) (hU : IsSimplyConnected U) (b₀ : U) (c : B) :
    b2bAna_toLin (Module.finBasis ℂ _) (Module.finBasis ℂ _) (b2b_projMatrix L F U hU b₀ c) =
      b2bAna_proj (b2b_periodLine L F U hU b₀ c)
        ((b2b_hodgeOne (L.fiber b₀) (F b₀)).map (sigmaQ _)) := by
  show Matrix.toLin _ _ (b2b_projMatrix L F U hU b₀ c) = _
  rw [b2bAna_projMatrix_eq]
  exact Matrix.toLin_toMatrix _ _ _

theorem b2bAna_marked_isCompl
    (hmark : ∀ P : Fin g → Fin (2 * g) → ℂ,
      (b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF P)).map (b2bAna_e g).toLinearMap =
        d2_hodgeOne P) {P : Fin g → Fin (2 * g) → ℂ} (hP : d2_IsPeriodMatrix P) :
    IsCompl (b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF P))
      ((b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF P)).map (sigmaQ _)) := by
  have h := (Submodule.orderIsoMapComap (b2bAna_e g).symm).isCompl (d2v_isCompl_hodgeOne hP)
  simp only [Submodule.orderIsoMapComap_apply] at h
  rw [b2bAna_map_hodgeOne_symm hmark, ← hmark P, d1per_map_sigmaQ_map] at h
  convert h using 1
  ext z
  constructor
  · intro hz
    exact ⟨b2bAna_e g z, ⟨z, hz, rfl⟩, (b2bAna_e g).symm_apply_apply z⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have he : (b2bAna_e g).symm.toLinearMap ((b2bAna_e g).toLinearMap w) = w :=
      (b2bAna_e g).symm_apply_apply w
    rw [he]
    exact hw

/-- The B2 Kodaira--Spencer map of the marked family agrees with D2's, through the marked
identification. -/
theorem b2bAna_d2_comparison
    (hmark : ∀ P : Fin g → Fin (2 * g) → ℂ,
      (b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF P)).map (b2bAna_e g).toLinearMap =
        d2_hodgeOne P)
    (X : d2_MarkedPeriodFamily E B g) (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U)
    (b : U) (v : E) (φ : Module.Dual ℂ (Fin g → ℂ))
    (x : b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF (X.period b)))
    (y : ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ))
    (hx : b2bAna_e g x = d2_evalBilin (X.period b) φ)
    (hy : b2b_kodairaSpencer E (d2b_localSystem B g) (fun b ↦ d2b_homologyF (X.period b))
      U hU b v x = Submodule.Quotient.mk y) :
    d2_kodairaSpencer X b v φ = Submodule.Quotient.mk (b2bAna_e g y) := by
  classical
  set L := d2b_localSystem B g
  set Fm : ∀ c, Submodule ℂ (L.cFiber c) := fun c ↦ d2b_homologyF (X.period c)
  set H := (b2b_dualLocalSystem L).cFiber b
  set n := Module.finrank ℂ H
  set β := Module.finBasis ℂ H
  set β₁ := Module.Basis.singleton (Fin 1) ℂ
  set K := (b2b_hodgeOne (L.fiber b) (Fm b)).map (sigmaQ ((b2b_dualLocalSystem L).fiber b))
  set M := b2b_projMatrix L Fm U hU b
  set π : B → Module.End ℂ H := fun c ↦ b2bAna_proj (b2b_periodLine L Fm U hU b c) K
  have hMπ : ∀ c, b2bAna_toLin β β (M c) = π c := b2bAna_toLin_projMatrix L Fm U hU b
  have hline : ∀ c ∈ U, b2b_periodLine L Fm U hU b c =
      b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF (X.period c)) :=
    fun c hc ↦ b2bAna_constDual_periodLine U hU b X.period hc
  have hcb : IsCompl (b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF (X.period b))) K := b2bAna_marked_isCompl hmark (X.isPeriod b)
  obtain ⟨hσ, hfr⟩ := b2bAna_marked_frame hmark X U
  have hfr' : ∀ c ∈ U, LinearIndependent ℂ
      (fun i ↦ b2bAna_sect ((Pi.basisFun ℂ (Fin g)).dualBasis i) (X.period c)) ∧
      Submodule.span ℂ (Set.range
        fun i ↦ b2bAna_sect ((Pi.basisFun ℂ (Fin g)).dualBasis i) (X.period c)) =
        b2b_periodLine L Fm U hU b c := fun c hc ↦ by
    rw [hline c hc]
    exact hfr c
  obtain ⟨hev, hsm⟩ := b2bAna_proj_contMDiffAt hUo hσ (b2b_periodLine L Fm U hU b) hfr' K b.2
    (by rw [hline b b.2]; exact hcb)
  have hdM : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, Fin n → Fin n → ℂ) M b := by
    refine (hsm.mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
    filter_upwards with c
    exact b2bAna_projMatrix_eq L Fm U hU b c
  -- the section through `x`
  set s : B → ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ) := fun c ↦ b2bAna_sect φ (X.period c)
  have hxs : (x : ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ)) = s b := by
    show _ = (b2bAna_e g).symm (d2_evalBilin (X.period b) φ)
    rw [← hx]
    exact ((b2bAna_e g).symm_apply_apply _).symm
  set R := (LinearMap.ringLmapEquivSelf ℂ ℂ H).symm
  set Ψ : (Fin g → Fin (2 * g) → ℂ) →L[ℂ] (Fin n → Fin 1 → ℂ) := LinearMap.toContinuousLinearMap
    ((b2bAna_toLin β₁ β).symm.toLinearMap ∘ₗ R.toLinearMap ∘ₗ b2bAna_sect φ)
  have hΨ : ∀ Q, b2bAna_toLin β₁ β (Ψ Q) = R (b2bAna_sect φ Q) := fun Q ↦
    LinearEquiv.apply_symm_apply _ _
  have hP : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, Fin g → Fin (2 * g) → ℂ) X.period b :=
    X.holomorphic.contMDiffAt.mdifferentiableAt (by simp)
  have hRw : ∀ z : ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ), R z 1 = z := fun z ↦
    (LinearMap.ringLmapEquivSelf ℂ ℂ H).apply_symm_apply z
  have hdS : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, Fin n → Fin 1 → ℂ) (fun c ↦ Ψ (X.period c)) b :=
    b2bAna_mdifferentiableAt_clm Ψ hP
  set D : Fin n → Fin n → ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → Fin n → ℂ) M b v
  set dP : Fin g → Fin (2 * g) → ℂ :=
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin g → Fin (2 * g) → ℂ) X.period b v
  have hderiv : b2bAna_mm n n 1 D (Ψ (X.period b)) + b2bAna_mm n n 1 (M b) (Ψ dP) = Ψ dP := by
    have hev' : (fun c ↦ b2bAna_mm n n 1 (M c) (Ψ (X.period c))) =ᶠ[nhds (b : B)]
        (fun c ↦ Ψ (X.period c)) := by
      filter_upwards [hev, hUo.mem_nhds b.2] with c hc hcU
      apply (b2bAna_toLin β₁ β).injective
      rw [b2bAna_toLin_mm β₁ β β, hMπ, hΨ]
      apply LinearMap.ext_ring
      have hmem : s c ∈ b2b_periodLine L Fm U hU b c := by
        rw [hline c hcU]
        exact b2bAna_mem_hodgeOne hmark _ φ
      rw [LinearMap.comp_apply, hRw]
      exact b2bAna_proj_of_mem hc hmem
    have hEq := congrArg (fun T ↦ T v)
      (hev'.mfderiv_eq (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, Fin n → Fin 1 → ℂ)))
    have hL := b2bAna_mfderiv_bilin (b2bAna_mm n n 1) hdM hdS v
    have hR := b2bAna_mfderiv_clm Ψ hP v
    have h := hL.symm.trans (hEq.trans hR)
    rw [hR] at h
    exact h
  set w : ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ) := b2bAna_sect φ dP
  let toT : H →ₗ[ℂ] ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ) := LinearMap.id
  have h' : b2bAna_toLin β β D (x : ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ)) + π b w = w := by
    have h := congrArg (fun T ↦ b2bAna_toLin β₁ β T 1) hderiv
    rw [map_add, LinearMap.add_apply, b2bAna_toLin_mm β₁ β β, b2bAna_toLin_mm β₁ β β, hΨ, hΨ,
      hMπ, LinearMap.comp_apply, LinearMap.comp_apply, hRw, hRw] at h
    rw [hxs]
    exact h
  have hT : toT (b2bAna_toLin β β D (x : ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ))) + toT (π b w) = w := by
    rw [← map_add, h']
    rfl
  have hq : toT (b2bAna_toLin β β D (x : ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ))) - y ∈
      b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF (X.period b)) :=
    (Submodule.Quotient.eq _).mp hy
  have hmemw : toT (π b w) ∈ b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF (X.period b)) := by
    show b2bAna_proj (b2b_periodLine L Fm U hU b b) K w ∈ _
    rw [hline b b.2]
    exact b2bAna_proj_mem _ K w
  have hdiff : w - y ∈ b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF (X.period b)) := by
    generalize toT (π b w) = a at hT hmemw
    generalize toT (b2bAna_toLin β β D (x : ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ))) = c at hT hq
    have : w - y = a + (c - y) := by
      rw [← hT]
      abel
    rw [this]
    exact Submodule.add_mem _ hmemw hq
  show (d2_hodgeOne (X.period b)).mkQ (d2_evalBilin dP φ) = _
  rw [Submodule.mkQ_apply, Submodule.Quotient.eq, ← hmark (X.period b)]
  refine ⟨w - y, hdiff, ?_⟩
  show b2bAna_e g (w - y) = _
  rw [map_sub]
  congr 1
  exact (b2bAna_e g).apply_symm_apply _

end Comparison

section Pairing

variable (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The evaluation pairing `ℂ ⊗ Hom(Λ, ℚ) → (ℂ ⊗ Λ)^∨` is an isomorphism: it carries the
base change of the dual basis of a basis of `Λ` to the dual of its base change. -/
theorem b2bAna_pairing_bijective : Function.Bijective (b2b_pairing Λ) := by
  classical
  set b := Module.Free.chooseBasis ℤ Λ
  set ι := Module.Free.ChooseBasisIndex ℤ Λ
  set bD : Module.Basis ι ℚ (b2b_dual Λ) := (Pi.basisFun ℚ ι).map (b.constr ℚ)
  set bDC : Module.Basis ι ℂ (ℂ ⊗[ℚ] b2b_dual Λ) := bD.baseChange ℂ
  set bH : Module.Basis ι ℂ (ℂ ⊗[ℤ] Λ) := b.baseChange ℂ
  have hval : ∀ i, b2b_pairing Λ (bDC i) = bH.dualBasis i := by
    intro i
    apply bH.ext
    intro j
    rw [Module.Basis.dualBasis_apply_self]
    simp only [bDC, bH, bD, Module.Basis.baseChange_apply, b2b_pairing, b2b_cplxForm,
      LinearMap.liftBaseChange_tmul, LinearMap.coe_mk, AddHom.coe_mk, one_smul,
      LinearMap.coe_comp, Function.comp_apply, Module.Basis.map_apply, Pi.basisFun_apply,
      Module.Basis.constr_basis, LinearMap.coe_restrictScalars, Algebra.linearMap_apply]
    by_cases h : j = i
    · subst h
      simp
    · simp [Pi.single_apply, h]
  have heq : b2b_pairing Λ = (bDC.equiv bH.dualBasis (Equiv.refl ι)).toLinearMap := by
    apply bDC.ext
    intro i
    rw [hval]
    simp
  rw [heq]
  exact (bDC.equiv bH.dualBasis (Equiv.refl ι)).bijective

/-- The evaluation pairing as a linear equivalence.
Source: Hatcher, *Algebraic Topology*, §3.1 (universal coefficients); Bourbaki, *Algèbre*,
ch. II, §2.6 (dual bases). -/
def b2bAna_pairingEquiv : ℂ ⊗[ℚ] b2b_dual Λ ≃ₗ[ℂ] Module.Dual ℂ (ℂ ⊗[ℤ] Λ) :=
  LinearEquiv.ofBijective (b2b_pairing Λ) (b2bAna_pairing_bijective Λ)

example : b2bAna_pairingEquiv (Fin 2 → ℤ) 0 = 0 := map_zero _

theorem b2bAna_pairingEquiv_apply (x : ℂ ⊗[ℚ] b2b_dual Λ) :
    b2bAna_pairingEquiv Λ x = b2b_pairing Λ x := rfl

end Pairing

section DualTransport

variable {B : Type*} [TopologicalSpace B]

theorem b2bAna_dualTransport_apply (L : b2_LatticeLocalSystem B) {b b' : B}
    (γ : Path.Homotopic.Quotient b b') (φ : b2b_dual (L.fiber b)) :
    (b2b_dualLocalSystem L).transport γ φ =
      φ ∘ₗ (L.transport γ).symm.toIntLinearEquiv.toLinearMap := by
  apply LinearMap.ext
  intro x
  change φ ((L.functor.map (Groupoid.inv γ)).hom x) = _
  simp [b2_LatticeLocalSystem.transport]

/-- The contragredient `φ ↦ φ ∘ T⁻¹` of a lattice isomorphism.
Source: Deligne, LNM 163, I.1 (dual local systems); Bourbaki, *Algèbre*, ch. II, §2.5. -/
def b2bAna_contra {Λ Λ' : Type} [AddCommGroup Λ] [AddCommGroup Λ'] (T : Λ ≃ₗ[ℤ] Λ') :
    b2b_dual Λ ≃ₗ[ℚ] b2b_dual Λ' where
  toFun φ := φ ∘ₗ T.symm.toLinearMap
  invFun ψ := ψ ∘ₗ T.toLinearMap
  map_add' φ ψ := by ext; simp
  map_smul' c φ := by ext; simp
  left_inv φ := by ext; simp
  right_inv ψ := by ext; simp

example : b2bAna_contra (LinearEquiv.refl ℤ (Fin 2 → ℤ)) 0 = 0 := map_zero _

theorem b2bAna_pairing_contra {Λ Λ' : Type} [AddCommGroup Λ] [AddCommGroup Λ'] (T : Λ ≃ₗ[ℤ] Λ')
    (d : ℂ ⊗[ℚ] b2b_dual Λ) (z : ℂ ⊗[ℤ] Λ) :
    b2b_pairing Λ' (LinearEquiv.baseChange ℚ ℂ _ _ (b2bAna_contra T) d)
        (LinearEquiv.baseChange ℤ ℂ _ _ T z) = b2b_pairing Λ d z := by
  induction d using TensorProduct.inductionOn with
  | add d d' hd hd' => simp only [map_add, LinearMap.add_apply, hd, hd']
  | tmul a φ =>
      induction z using TensorProduct.inductionOn with
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul c u =>
          simp [b2b_pairing, b2b_cplxForm, LinearEquiv.baseChange_tmul, b2bAna_contra]

/-- Flat transport in the dual local system is the base change of the contragredient. -/
theorem b2bAna_dual_flatTransport (L : b2_LatticeLocalSystem B) (U : Set B)
    (hU : IsSimplyConnected U) (c c' : U) (x : (b2b_dualLocalSystem L).cFiber c) :
    (b2b_dualLocalSystem L).flatTransport U hU c c' x =
      LinearEquiv.baseChange ℚ ℂ _ _
        (b2bAna_contra (L.transport (d1_LocalSystem.classIn U hU c c')).toIntLinearEquiv) x := by
  have h : (b2b_dualLocalSystem L).transport (d1_LocalSystem.classIn U hU c c') =
      b2bAna_contra (L.transport (d1_LocalSystem.classIn U hU c c')).toIntLinearEquiv := by
    apply LinearEquiv.ext
    intro φ
    exact b2bAna_dualTransport_apply L _ φ
  unfold d1_LocalSystem.flatTransport
  rw [h]
  rfl

end DualTransport

section AnnihilatorFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
variable {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
variable {D : Type*} [AddCommGroup D] [Module ℂ D] [Module.Finite ℂ D]

omit [Module.Finite ℂ H] in
theorem b2bAna_sub_proj_mem {G K : Submodule ℂ H} (h : IsCompl G K) (z : H) :
    z - b2bAna_proj G K z ∈ K := by
  rw [b2bAna_proj_of_isCompl h]
  have hz : z ∈ G ⊔ K := h.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨g, hg, k, hk, rfl⟩ := Submodule.mem_sup.mp hz
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, map_add,
    Submodule.projectionOnto_apply_of_mem_left h hg,
    Submodule.projectionOnto_apply_of_mem_right h hk, add_zero]
  simpa using hk

omit [Module.Finite ℂ D] in
theorem b2bAna_isHolomorphicOn_of_contMDiffOn {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℂ F'] [FiniteDimensional ℂ F'] {f : B → F'} {S : Set B}
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F') ω f S) : d1_IsHolomorphicOn E f S :=
  (LinearMap.toContinuousLinearMap (d1_coord F').toLinearMap).contMDiff.comp_contMDiffOn hf

/-- From a holomorphic frame of a family of subspaces `G_c` that are complements of a fixed `K`,
a holomorphic frame of the annihilators `G_c^⊥`, pulled back along an isomorphism
`P : D ≃ H^∨`: the forms `κ ∘ (1 - π_c)`, with `κ` a basis of `G_{b₁}^⊥` and `π_c` the projection
onto `G_c` along `K`. -/
theorem b2bAna_annihilator_frame (P : D ≃ₗ[ℂ] Module.Dual ℂ H) {O : Set B} (hOo : IsOpen O)
    {m : ℕ} {f : Fin m → B → H} (hf : ∀ j, d1_IsHolomorphicOn E (f j) O)
    (G : B → Submodule ℂ H)
    (hfr : ∀ c ∈ O, LinearIndependent ℂ (fun j ↦ f j c) ∧
      Submodule.span ℂ (Set.range fun j ↦ f j c) = G c)
    (K : Submodule ℂ H) (hK : ∀ c ∈ O, IsCompl (G c) K) {b₁ : B} (hb₁ : b₁ ∈ O) :
    ∃ (k : ℕ) (d : Fin k → B → D), (∀ l, d1_IsHolomorphicOn E (d l) O) ∧
      ∀ c ∈ O, LinearIndependent ℂ (fun l ↦ d l c) ∧
        Submodule.span ℂ (Set.range fun l ↦ d l c) =
          (G c).dualAnnihilator.comap P.toLinearMap := by
  classical
  set β := Module.finBasis ℂ H
  set π : B → Module.End ℂ H := fun c ↦ b2bAna_proj (G c) K
  set Mat : B → Fin (Module.finrank ℂ H) → Fin (Module.finrank ℂ H) → ℂ :=
    fun c ↦ (b2bAna_toLin β β).symm (π c)
  have hMat : ∀ c, b2bAna_toLin β β (Mat c) = π c := fun c ↦ LinearEquiv.apply_symm_apply _ _
  have hMatS : ContMDiffOn 𝓘(ℂ, E)
      𝓘(ℂ, Fin (Module.finrank ℂ H) → Fin (Module.finrank ℂ H) → ℂ) ω Mat O := by
    intro c hc
    have h := (b2bAna_proj_contMDiffAt hOo hf G hfr K hc (hK c hc)).2
    exact h.contMDiffWithinAt
  set A := (Module.finBasis ℂ (G b₁).dualAnnihilator)
  set κ : Fin (Module.finrank ℂ (G b₁).dualAnnihilator) → Module.Dual ℂ H :=
    fun l ↦ (A l : Module.Dual ℂ H)
  have hκ : LinearIndependent ℂ κ ∧ Submodule.span ℂ (Set.range κ) = (G b₁).dualAnnihilator :=
    d1per_finBasis_span _
  let Ac : B → Module.Dual ℂ H →ₗ[ℂ] Module.Dual ℂ H :=
    fun c ↦ LinearMap.lcomp ℂ ℂ (LinearMap.id - π c)
  refine ⟨Module.finrank ℂ (G b₁).dualAnnihilator, fun l c ↦ P.symm (Ac c (κ l)),
    fun l ↦ ?_, fun c hc ↦ ⟨?_, ?_⟩⟩
  · -- holomorphy
    let Φ : (Fin (Module.finrank ℂ H) → Fin (Module.finrank ℂ H) → ℂ) →ₗ[ℂ] D :=
      P.symm.toLinearMap ∘ₗ LinearMap.llcomp ℂ H H ℂ (κ l) ∘ₗ (b2bAna_toLin β β).toLinearMap
    have hΦ : d1_IsHolomorphicOn E (Φ ∘ Mat) O :=
      d1per_isHolomorphicOn_linear E Φ (b2bAna_isHolomorphicOn_of_contMDiffOn hMatS)
    have heq : (fun c ↦ P.symm (Ac c (κ l))) = fun c ↦ P.symm (κ l) - (Φ ∘ Mat) c := by
      funext c
      simp only [Ac, Φ, Function.comp_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, hMat,
        LinearMap.lcomp_apply, LinearMap.llcomp_apply, LinearMap.comp_sub, LinearMap.comp_id,
        map_sub]
      rw [← map_sub]
      congr 1
      apply LinearMap.ext
      intro z
      simp
    show d1_IsHolomorphicOn E (fun c ↦ P.symm (Ac c (κ l))) O
    rw [heq]
    unfold d1_IsHolomorphicOn at hΦ ⊢
    have h2 : (d1_coord D ∘ fun c ↦ P.symm (κ l) - (Φ ∘ Mat) c) =
        fun c ↦ d1_coord D (P.symm (κ l)) - (d1_coord D ∘ (Φ ∘ Mat)) c := by
      funext c
      simp only [Function.comp_apply, map_sub]
    rw [h2]
    exact contMDiffOn_const.sub hΦ
  · -- independence
    have hdisj : Disjoint (Submodule.span ℂ (Set.range κ)) (LinearMap.ker (Ac c)) := by
      rw [hκ.2, Submodule.disjoint_def]
      intro α hα hker
      have hker' : ∀ z, α (z - π c z) = 0 := fun z ↦ by
        have := LinearMap.congr_fun (LinearMap.mem_ker.mp hker) z
        simpa [Ac] using this
      apply LinearMap.ext
      intro z
      have hz : z ∈ G b₁ ⊔ K := (hK b₁ hb₁).sup_eq_top ▸ Submodule.mem_top
      obtain ⟨g, hg, k, hk, rfl⟩ := Submodule.mem_sup.mp hz
      have hαg : α g = 0 := (Submodule.mem_dualAnnihilator α).mp hα g hg
      have hαk : α k = 0 := by
        have := hker' k
        rwa [b2bAna_proj_ker (G c) K hk, sub_zero] at this
      simp [hαg, hαk]
    have h1 := hκ.1.map hdisj
    exact h1.map' P.symm.toLinearMap (LinearEquiv.ker _)
  · -- span
    have hrange : (fun l ↦ P.symm (Ac c (κ l))) = (P.symm.toLinearMap ∘ₗ Ac c) ∘ κ := rfl
    rw [hrange, Set.range_comp, ← Submodule.map_span, hκ.2, Submodule.map_comp,
      Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm]
    congr 1
    ext β'
    constructor
    · rintro ⟨α, hα, rfl⟩
      rw [Submodule.mem_dualAnnihilator]
      intro g hg
      simp [Ac, π, b2bAna_proj_of_mem (hK c hc) hg]
    · intro hβ
      refine ⟨β' ∘ₗ (LinearMap.id - π b₁), ?_, ?_⟩
      · rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
        intro g hg
        simp [π, b2bAna_proj_of_mem (hK b₁ hb₁) hg]
      · apply LinearMap.ext
        intro z
        have hw := b2bAna_sub_proj_mem (hK c hc) z
        have h0 : π b₁ (z - π c z) = 0 := b2bAna_proj_ker (G b₁) K hw
        have h1 : β' (π c z) = 0 :=
          (Submodule.mem_dualAnnihilator β').mp hβ _ (b2bAna_proj_mem (G c) K z)
        simp only [Ac, LinearMap.lcomp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply]
        rw [h0, sub_zero, map_sub, h1, sub_zero]

end AnnihilatorFrame

section LatticeTransport

variable {B : Type*} [TopologicalSpace B]

theorem b2bAna_classIn_mono (U₁ U' : Set B) (hU₁ : IsSimplyConnected U₁)
    (hU' : IsSimplyConnected U') (hsub : U' ⊆ U₁) {c b₁ : B} (hc : c ∈ U') (hb : b₁ ∈ U') :
    b2_LatticeLocalSystem.classIn U₁ hU₁ ⟨c, hsub hc⟩ ⟨b₁, hsub hb⟩ =
      d1_LocalSystem.classIn U' hU' ⟨c, hc⟩ ⟨b₁, hb⟩ := by
  have h1 := hU₁.simplyConnectedSpace
  have h2 := hU'.simplyConnectedSpace
  unfold b2_LatticeLocalSystem.classIn d1_LocalSystem.classIn
  exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map (SimplyConnectedSpace.paths_homotopic
    (PathConnectedSpace.somePath _ _)
    ((PathConnectedSpace.somePath (⟨c, hc⟩ : U') ⟨b₁, hb⟩).map (continuous_inclusion hsub)))
    ⟨Subtype.val, continuous_subtype_val⟩)

theorem b2bAna_lattice_flatTransport (L : b2_LatticeLocalSystem B) (U₁ U' : Set B)
    (hU₁ : IsSimplyConnected U₁) (hU' : IsSimplyConnected U') (hsub : U' ⊆ U₁) {c b₁ : B}
    (hc : c ∈ U') (hb : b₁ ∈ U') (z : L.cFiber c) :
    L.flatTransport U₁ hU₁ ⟨c, hsub hc⟩ ⟨b₁, hsub hb⟩ z =
      LinearEquiv.baseChange ℤ ℂ _ _
        (L.transport (d1_LocalSystem.classIn U' hU' ⟨c, hc⟩ ⟨b₁, hb⟩)).toIntLinearEquiv z := by
  unfold b2_LatticeLocalSystem.flatTransport
  rw [b2bAna_classIn_mono U₁ U' hU₁ hU' hsub hc hb]

theorem b2bAna_lattice_flatCoord (L : b2_LatticeLocalSystem B) (U : Set B)
    (hU : IsSimplyConnected U) (b₀ : U) (s : ∀ b, L.cFiber b) {c : B} (hc : c ∈ U) :
    L.flatCoord U hU b₀ s c = L.flatTransport U hU ⟨c, hc⟩ b₀ (s c) :=
  dite_eq_left hc

theorem b2bAna_two_mul_finrank (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F) :
    2 * Module.finrank ℂ F = Module.finrank ℤ Λ := by
  have h := b2_two_mul_finrank F hF
  have hq := Submodule.finrank_quotient_add_finrank F
  have hH : Module.finrank ℂ (ℂ ⊗[ℤ] Λ) = Module.finrank ℤ Λ := Module.finrank_baseChange
  omega

theorem b2bAna_finrank_eq (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b)) {b b' : B}
    (γ : Path.Homotopic.Quotient b b') :
    Module.finrank ℂ (F b) = Module.finrank ℂ (F b') := by
  have h1 := b2bAna_two_mul_finrank _ _ (hw b)
  have h2 := b2bAna_two_mul_finrank _ _ (hw b')
  have h3 := (L.transport γ).toIntLinearEquiv.finrank_eq
  have h4 : 2 * Module.finrank ℂ (F b) = 2 * Module.finrank ℂ (F b') :=
    h1.trans (h3.trans h2.symm)
  omega

end LatticeTransport

section HodgeLineHolomorphic

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]

/-- The annihilator line `F¹ = Ann F` of a holomorphic weight-one family is a holomorphic
subbundle of the dual local system. -/
theorem b2bAna_hodgeOne_holomorphic (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (hF : L.IsHolomorphicSubbundle E F)
    (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b)) :
    (b2b_dualLocalSystem L).IsHolomorphicSubbundle E
      (fun b ↦ b2b_filtration (L.fiber b) (F b) 1) := by
  classical
  intro b₁
  obtain ⟨U₁, hU₁, h₁, hU₁o, r, s, hs, hspan⟩ := hF b₁
  set f : Fin r → B → L.cFiber b₁ := fun i ↦ L.flatCoord U₁ hU₁ ⟨b₁, h₁⟩ (s i)
  have hf : ∀ i, d1_IsHolomorphicOn E (f i) U₁ := fun i ↦ hs i
  have hF' : ∀ c (hc : c ∈ U₁), Submodule.span ℂ (Set.range fun i ↦ f i c) =
      (F c).map (L.flatTransport U₁ hU₁ ⟨c, hc⟩ ⟨b₁, h₁⟩).toLinearMap := by
    intro c hc
    have : (fun i ↦ f i c) =
        (L.flatTransport U₁ hU₁ ⟨c, hc⟩ ⟨b₁, h₁⟩).toLinearMap ∘ fun i ↦ s i c :=
      funext fun i ↦ b2bAna_lattice_flatCoord L U₁ hU₁ _ (s i) hc
    rw [this, Set.range_comp, ← Submodule.map_span, hspan c hc]
  -- an independent subframe at `b₁`
  obtain ⟨κ, a, ha, hsa, hla⟩ := exists_linearIndependent' ℂ (fun i ↦ f i b₁)
  haveI : Fintype κ := Fintype.ofInjective a ha
  set m := Fintype.card κ
  set eκ := Fintype.equivFin κ
  set j : Fin m → Fin r := a ∘ eκ.symm
  have hlj : LinearIndependent ℂ (fun t ↦ f (j t) b₁) :=
    (linearIndependent_equiv eκ.symm).mpr hla
  have hrj : Set.range (fun t ↦ f (j t) b₁) = Set.range ((fun i ↦ f i b₁) ∘ a) := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨eκ.symm t, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨eκ q, by simp [j]⟩
  set G : B → Submodule ℂ (L.cFiber b₁) := fun c ↦ Submodule.span ℂ (Set.range fun t ↦ f (j t) c)
  have hGb : G b₁ = Submodule.span ℂ (Set.range fun i ↦ f i b₁) := by
    show Submodule.span ℂ (Set.range fun t ↦ f (j t) b₁) = _
    rw [hrj, hsa]
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (G b₁)
  obtain ⟨hcv, hcK⟩ := d1per_finBasis_span K
  set cv := fun l ↦ (Module.finBasis ℂ K l : L.cFiber b₁)
  have h₀ : IsCompl (Submodule.span ℂ (Set.range fun t ↦ f (j t) b₁))
      (Submodule.span ℂ (Set.range cv)) := by
    rw [hcK]
    exact hK
  obtain ⟨hli₀, hrk⟩ := d1per_linearIndependent_of_isCompl hlj hcv h₀
  set w : B → Fin (Module.finrank ℂ (L.cFiber b₁)) → L.cFiber b₁ :=
    fun c q ↦ Sum.elim (fun t ↦ f (j t) c) cv (d1per_sumEquiv hrk q)
  have hent := d1per_frame_entries hrk (fun t ↦ hf (j t)) cv
  have hdetc : ContinuousOn
      (fun c ↦ ((Module.finBasis ℂ (L.cFiber b₁)).toMatrix (w c)).det) U₁ :=
    (d1per_contMDiffOn_det hent).continuousOn
  set O := U₁ ∩ (fun c ↦ ((Module.finBasis ℂ (L.cFiber b₁)).toMatrix (w c)).det) ⁻¹' {0}ᶜ
  have hOo : IsOpen O := hdetc.isOpen_inter_preimage hU₁o isOpen_compl_singleton
  have hbO : b₁ ∈ O := ⟨h₁, d1per_linearIndependent_iff_det.mp
    ((linearIndependent_equiv (d1per_sumEquiv hrk)).mpr hli₀)⟩
  have hsum : ∀ c ∈ O, LinearIndependent ℂ (Sum.elim (fun t ↦ f (j t) c) cv) := fun c hc ↦
    (linearIndependent_equiv (d1per_sumEquiv hrk)).mp (d1per_linearIndependent_iff_det.mpr hc.2)
  have hGK : ∀ c ∈ O, IsCompl (G c) K := fun c hc ↦ by
    have := d1per_isCompl_of_linearIndependent (hsum c hc) hrk
    rwa [hcK] at this
  have hlin : ∀ c ∈ O, LinearIndependent ℂ (fun t ↦ f (j t) c) := fun c hc ↦ by
    have := (linearIndependent_sum.mp (hsum c hc)).1
    simpa using this
  -- the subframe spans the transported family on `O`
  have hGF : ∀ c (hc : c ∈ O), G c =
      (F c).map (L.flatTransport U₁ hU₁ ⟨c, hc.1⟩ ⟨b₁, h₁⟩).toLinearMap := by
    intro c hc
    rw [← hF' c hc.1]
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_mono (Set.range_subset_iff.mpr fun t ↦ ⟨j t, rfl⟩)
    · rw [hF' c hc.1, LinearEquiv.finrank_map_eq,
        b2bAna_finrank_eq L F hw (d1_LocalSystem.classIn U₁ hU₁ ⟨c, hc.1⟩ ⟨b₁, h₁⟩)]
      have h1 : Module.finrank ℂ (G c) = m := by
        show Module.finrank ℂ (Submodule.span ℂ (Set.range fun t ↦ f (j t) c)) = m
        rw [finrank_span_eq_card (hlin c hc), Fintype.card_fin]
      have h2 : Module.finrank ℂ (G b₁) = m := by
        show Module.finrank ℂ (Submodule.span ℂ (Set.range fun t ↦ f (j t) b₁)) = m
        rw [finrank_span_eq_card hlj, Fintype.card_fin]
      have h3 : Module.finrank ℂ (F b₁) = Module.finrank ℂ (G b₁) := by
        rw [hGb, hF' b₁ h₁, LinearEquiv.finrank_map_eq]
      rw [h1, h3, h2]
  -- the annihilator frame
  obtain ⟨k, d, hd, hdfr⟩ := b2bAna_annihilator_frame (b2bAna_pairingEquiv (L.fiber b₁)) hOo
    (fun t ↦ (hf (j t)).mono Set.inter_subset_left) G (fun c hc ↦ ⟨hlin c hc, rfl⟩) K hGK hbO
  obtain ⟨U', hU'o, hU', hb₁', hU'O⟩ := d1per_exists_simplyConnected_nhds E hOo hbO
  have hU'U₁ : U' ⊆ U₁ := hU'O.trans Set.inter_subset_left
  let σ : Fin k → ∀ c, (b2b_dualLocalSystem L).cFiber c := fun l c ↦
    if hc : c ∈ U' then
      ((b2b_dualLocalSystem L).flatTransport U' hU' ⟨c, hc⟩ ⟨b₁, hb₁'⟩).symm (d l c)
    else 0
  have hσ : ∀ l c (hc : c ∈ U'), σ l c =
      ((b2b_dualLocalSystem L).flatTransport U' hU' ⟨c, hc⟩ ⟨b₁, hb₁'⟩).symm (d l c) :=
    fun l c hc ↦ dite_eq_left hc
  refine ⟨U', hU', hb₁', hU'o, k, σ, fun l ↦ ?_, fun c hc ↦ ⟨?_, ?_⟩⟩
  · refine d1per_isHolomorphicOn_congr E ((hd l).mono hU'O) (fun c hc ↦ ?_)
    rw [d1per_flatCoord_of_mem _ U' hU' _ _ hc, hσ l c hc]
    exact LinearEquiv.apply_symm_apply _ _
  · have hfun : (fun l ↦ σ l c) =
        ((b2b_dualLocalSystem L).flatTransport U' hU' ⟨c, hc⟩ ⟨b₁, hb₁'⟩).symm.toLinearMap ∘
          fun l ↦ d l c := funext fun l ↦ hσ l c hc
    rw [hfun]
    exact (hdfr c (hU'O hc)).1.map' _ (LinearEquiv.ker _)
  · set T' := (b2b_dualLocalSystem L).flatTransport U' hU' ⟨c, hc⟩ ⟨b₁, hb₁'⟩
    have hfun : (fun l ↦ σ l c) = T'.symm.toLinearMap ∘ fun l ↦ d l c :=
      funext fun l ↦ hσ l c hc
    show _ = b2b_filtration (L.fiber c) (F c) 1
    rw [hfun]
    erw [Set.range_comp, ← Submodule.map_span, (hdfr c (hU'O hc)).2]
    rw [b2bAna_filtration_one]
    have hcompat : ∀ (u : (b2b_dualLocalSystem L).cFiber c) (z : L.cFiber c),
        b2b_pairing (L.fiber b₁) (T' u)
          (L.flatTransport U₁ hU₁ ⟨c, (hU'O hc).1⟩ ⟨b₁, h₁⟩ z) = b2b_pairing (L.fiber c) u z := by
      intro u z
      have e1 : L.flatTransport U₁ hU₁ ⟨c, (hU'O hc).1⟩ ⟨b₁, h₁⟩ z = _ :=
        b2bAna_lattice_flatTransport L U₁ U' hU₁ hU' hU'U₁ hc hb₁' z
      have e2 : T' u = _ := b2bAna_dual_flatTransport L U' hU' ⟨c, hc⟩ ⟨b₁, hb₁'⟩ u
      rw [e1, e2]
      exact b2bAna_pairing_contra _ u z
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show b2b_pairing (L.fiber c) _ ∈ (F c).dualAnnihilator
      rw [Submodule.mem_dualAnnihilator]
      intro z hz
      have hy' : b2b_pairing (L.fiber b₁) y ∈ (G c).dualAnnihilator := hy
      rw [Submodule.mem_dualAnnihilator, hGF c (hU'O hc)] at hy'
      rw [← hcompat, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact hy' _ ⟨z, hz, rfl⟩
    · intro hx
      refine ⟨T' x, ?_, T'.symm_apply_apply x⟩
      show b2b_pairing (L.fiber b₁) (T' x) ∈ (G c).dualAnnihilator
      rw [Submodule.mem_dualAnnihilator, hGF c (hU'O hc)]
      rintro _ ⟨z, hz, rfl⟩
      rw [LinearEquiv.coe_coe, hcompat]
      exact (Submodule.mem_dualAnnihilator _).mp hx z hz

/-- Every step of the weight-one filtration of `H¹` is a holomorphic subbundle. -/
theorem b2bAna_filtration_holomorphic (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (hF : L.IsHolomorphicSubbundle E F)
    (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b)) (p : ℤ) :
    (b2b_dualLocalSystem L).IsHolomorphicSubbundle E
      (fun b ↦ b2b_filtration (L.fiber b) (F b) p) := by
  by_cases hp0 : p ≤ 0
  · have htop : ∀ b, b2b_filtration (L.fiber b) (F b) p = ⊤ := fun b ↦ by
      simp [b2b_filtration, b2b_weightOne, hp0]
    intro b₁
    obtain ⟨U, hUo, hU, hb, -⟩ := d1per_exists_simplyConnected_nhds E isOpen_univ
      (Set.mem_univ b₁)
    set L' := b2b_dualLocalSystem L
    set β := Module.finBasis ℂ (L'.cFiber b₁)
    have hsec : ∀ l c (hc : c ∈ U), L'.flatSection U hU ⟨b₁, hb⟩ (β l) c =
        (L'.flatTransport U hU ⟨c, hc⟩ ⟨b₁, hb⟩).symm (β l) := fun l c hc ↦ dite_eq_left hc
    refine ⟨U, hU, hb, hUo, _, fun l ↦ L'.flatSection U hU ⟨b₁, hb⟩ (β l), fun l ↦ ?_,
      fun c hc ↦ ⟨?_, ?_⟩⟩
    · refine d1per_isHolomorphicOn_congr E (f := fun _ ↦ β l) ?_ (fun c hc ↦ ?_)
      · exact (contMDiffOn_const : ContMDiffOn 𝓘(ℂ, E)
          𝓘(ℂ, Fin (Module.finrank ℂ (L'.cFiber b₁)) → ℂ) ω (fun _ ↦ d1_coord _ (β l)) U)
      · rw [d1per_flatCoord_of_mem _ U hU _ _ hc]
        show L'.flatTransport U hU ⟨c, hc⟩ ⟨b₁, hb⟩ (L'.flatSection U hU ⟨b₁, hb⟩ (β l) c) = β l
        rw [hsec l c hc]
        exact LinearEquiv.apply_symm_apply _ _
    · have hfun : (fun l ↦ L'.flatSection U hU ⟨b₁, hb⟩ (β l) c) =
          (L'.flatTransport U hU ⟨c, hc⟩ ⟨b₁, hb⟩).symm.toLinearMap ∘ β :=
        funext fun l ↦ hsec l c hc
      rw [hfun]
      exact β.linearIndependent.map' _ (LinearEquiv.ker _)
    · have hfun : (fun l ↦ L'.flatSection U hU ⟨b₁, hb⟩ (β l) c) =
          (L'.flatTransport U hU ⟨c, hc⟩ ⟨b₁, hb⟩).symm.toLinearMap ∘ β :=
        funext fun l ↦ hsec l c hc
      show _ = b2b_filtration (L.fiber c) (F c) p
      rw [hfun, htop c, Set.range_comp, ← Submodule.map_span, β.span_eq, Submodule.map_top,
        LinearEquiv.range]
      rfl
  · by_cases hp1 : p = 1
    · subst hp1
      exact b2bAna_hodgeOne_holomorphic E L F hF hw
    · intro b₁
      obtain ⟨U, hUo, hU, hb, -⟩ := d1per_exists_simplyConnected_nhds E isOpen_univ
        (Set.mem_univ b₁)
      refine ⟨U, hU, hb, hUo, 0, Fin.elim0, fun l ↦ Fin.elim0 l, fun c _ ↦
        ⟨linearIndependent_empty_type, ?_⟩⟩
      simp [b2b_filtration, b2b_weightOne, hp0, hp1]
      rfl

end HodgeLineHolomorphic

end HodgeLean.Foundations.Program
