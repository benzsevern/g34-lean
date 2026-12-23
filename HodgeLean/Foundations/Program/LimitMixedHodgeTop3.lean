module

public import HodgeLean.Foundations.Program.LimitMixedHodgeTop2
public import HodgeLean.Foundations.Program.VariationHodgePeriod

@[expose] public section

noncomputable section

open CategoryTheory Manifold Filter Topology
open scoped TensorProduct ContDiff UpperHalfPlane

namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
theorem LimitMixedHodgeTop3.subspaceTendsto_unique
    {X H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    {G : X → Submodule ℂ H} {l : Filter X} [l.NeBot]
    {A B : Submodule ℂ H} (hA : e1_SubspaceTendsto G l A)
    (hB : e1_SubspaceTendsto G l B) : A = B := by
  obtain ⟨r, u, u₀, hu₀, hAspan, huG, hu⟩ := hA
  obtain ⟨s, v, v₀, hv₀, hBspan, hvG, hv⟩ := hB
  have huLI := LimitMixedHodgeTop2.eventually_linearIndependent hu₀ hu
  have hvLI := LimitMixedHodgeTop2.eventually_linearIndependent hv₀ hv
  obtain ⟨x, hux, hvx, huli, hvli⟩ :=
    Filter.Eventually.exists (huG.and (hvG.and (huLI.and hvLI)))
  have hrs : r = s := by
    have hurank : Module.finrank ℂ (G x) = r := by
      rw [← hux, finrank_span_eq_card huli, Fintype.card_fin]
    have hvrank : Module.finrank ℂ (G x) = s := by
      rw [← hvx, finrank_span_eq_card hvli, Fintype.card_fin]
    omega
  subst s
  apply le_antisymm
  · rw [← hAspan]
    apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    rw [← hBspan]
    by_contra hi
    have hlim : ∀ j : Fin (r + 1), Tendsto
        (fun x ↦ d1_coord H ((Fin.cons (u i x) (fun q ↦ v q x) : Fin (r + 1) → H) j)) l
        (nhds (d1_coord H ((Fin.cons (u₀ i) v₀ : Fin (r + 1) → H) j))) := by
      intro j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · simpa using hu i
      · simpa using hv j
    have hli : LinearIndependent ℂ (Fin.cons (u₀ i) v₀) := hv₀.finCons hi
    have hev := LimitMixedHodgeTop2.eventually_linearIndependent hli hlim
    obtain ⟨x, hux, hvx, hxli⟩ := Filter.Eventually.exists (huG.and (hvG.and hev))
    have hmem : u i x ∈ Submodule.span ℂ (Set.range fun j ↦ v j x) := by
      rw [hvx, ← hux]
      exact Submodule.subset_span (Set.mem_range_self i)
    exact (linearIndependent_finCons.mp hxli).2 hmem
  · rw [← hBspan]
    apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    rw [← hAspan]
    by_contra hi
    have hlim : ∀ j : Fin (r + 1), Tendsto
        (fun x ↦ d1_coord H ((Fin.cons (v i x) (fun q ↦ u q x) : Fin (r + 1) → H) j)) l
        (nhds (d1_coord H ((Fin.cons (v₀ i) u₀ : Fin (r + 1) → H) j))) := by
      intro j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · simpa using hv i
      · simpa using hu j
    have hli : LinearIndependent ℂ (Fin.cons (v₀ i) u₀) := hu₀.finCons hi
    have hev := LimitMixedHodgeTop2.eventually_linearIndependent hli hlim
    obtain ⟨x, hvx, hux, hxli⟩ := Filter.Eventually.exists (hvG.and (huG.and hev))
    have hmem : v i x ∈ Submodule.span ℂ (Set.range fun j ↦ u j x) := by
      rw [hux, ← hvx]
      exact Submodule.subset_span (Set.mem_range_self i)
    exact (linearIndependent_finCons.mp hxli).2 hmem

theorem LimitMixedHodgeTop3.tateN_sq : e1_tateN ^ 2 = 0 := by
  rw [e1_tateN, ← Matrix.toLin'_pow]
  ext v i
  fin_cases i <;> simp [pow_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem LimitMixedHodgeTop3.tateN_range :
    LinearMap.range e1_tateN = ℚ ∙ Pi.single 0 1 := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨y 1, ?_⟩
    ext i
    fin_cases i <;> simp [e1_tateN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Submodule.mem_span_singleton]
    rintro ⟨c, rfl⟩
    refine ⟨c • Pi.single 1 1, ?_⟩
    ext i
    fin_cases i <;> simp [e1_tateN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem LimitMixedHodgeTop3.tateN_ker :
    LinearMap.ker e1_tateN = ℚ ∙ Pi.single 0 1 := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    refine ⟨x 0, ?_⟩
    have h1 := congrFun hx 0
    ext i
    fin_cases i
    · simp [e1_tateN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simpa [e1_tateN, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1.symm
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i <;> simp [e1_tateN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem LimitMixedHodgeTop3.tate_weight (k : ℤ) :
    e1_weightFiltration e1_tateN 1 k =
      if k ≤ -1 then ⊥ else if k = 0 then ℚ ∙ Pi.single 0 1
      else if k = 1 then ℚ ∙ Pi.single 0 1 else ⊤ := by
  rw [e1_weightFiltration_weightOne LimitMixedHodgeTop3.tateN_sq,
    LimitMixedHodgeTop3.tateN_range, LimitMixedHodgeTop3.tateN_ker]

theorem LimitMixedHodgeTop3.subsingleton_hodge
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Subsingleton V]
    (n : ℤ) (G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) : d1_IsHodgeFiltration n G := by
  have hsub : ∀ p, G p = ⊥ := fun p ↦ Subsingleton.elim _ _
  refine ⟨fun p q hp ↦ by rw [hsub p, hsub q], ⟨0, ?_⟩, ⟨0, hsub 0⟩, fun p ↦ ?_⟩
  · rw [hsub 0]
    exact Subsingleton.elim _ _
  · rw [hsub p, hsub (n - p + 1), Submodule.map_bot]
    simpa [Subsingleton.elim (⊤ : Submodule ℂ (ℂ ⊗[ℚ] V)) ⊥] using
      (isCompl_bot_top : IsCompl (⊥ : Submodule ℂ (ℂ ⊗[ℚ] V)) ⊤)

theorem LimitMixedHodgeTop3.gr_hodge_of_eq
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (W : ℤ → Submodule ℚ V) (F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (k : ℤ)
    (hk : W (k - 1) = W k) : d1_IsHodgeFiltration k (e1_grFiltration W F k) := by
  let P := (W (k - 1)).comap (W k).subtype
  have hP : P = ⊤ := by
    ext x
    simp [P, hk]
  letI : Subsingleton (e1_Gr W k) := Submodule.Quotient.subsingleton_iff.mpr hP
  exact LimitMixedHodgeTop3.subsingleton_hodge k _

theorem LimitMixedHodgeTop3.tateFiltration_antitone : Antitone e1_tateFiltration := by
  intro a b hab
  by_cases hb : b ≤ 0
  · simp [e1_tateFiltration, hb, hab.trans hb]
  by_cases ha : a ≤ 0
  · simp [e1_tateFiltration, ha]
  by_cases hb1 : b = 1
  · have ha1 : a = 1 := by omega
    simp [e1_tateFiltration, ha, hb, ha1, hb1]
  · simp [e1_tateFiltration, hb, hb1]

theorem LimitMixedHodgeTop3.hodge_step
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] (r : ℤ) :
    d1_IsHodgeFiltration (2 * r)
      (fun p : ℤ ↦ if p ≤ r then (⊤ : Submodule ℂ (ℂ ⊗[ℚ] V)) else ⊥) := by
  refine ⟨?_, ⟨r, by simp⟩, ⟨r + 1, by simp⟩, fun p ↦ ?_⟩
  · intro a b hab
    by_cases hb : b ≤ r
    · simp [hb, hab.trans hb]
    · simp [hb]
  · by_cases hp : p ≤ r
    · have hq : ¬ (2 * r - p + 1 ≤ r) := by omega
      rw [if_pos hp, if_neg hq, Submodule.map_bot]
      exact isCompl_top_bot
    · have hq : 2 * r - p + 1 ≤ r := by omega
      rw [if_neg hp, if_pos hq, d1_map_sigmaQ_top]
      exact isCompl_bot_top

theorem LimitMixedHodgeTop3.tate_vectors_linearIndependent :
    LinearIndependent ℂ (fun i : Fin 2 ↦ (1 : ℂ) ⊗ₜ[ℚ] Pi.single i (1 : ℚ)) := by
  let E := TensorProduct.piScalarRight ℚ ℂ ℂ (Fin 2)
  have h : LinearIndependent ℂ
      (E.toLinearMap ∘ fun i : Fin 2 ↦ (1 : ℂ) ⊗ₜ[ℚ] Pi.single i (1 : ℚ)) := by
    convert (Pi.basisFun ℂ (Fin 2)).linearIndependent using 1 <;>
      ext i j <;> by_cases hij : i = j <;> simp [E, Function.comp_def, Pi.single_apply, hij]
  exact h.of_comp E.toLinearMap

theorem LimitMixedHodgeTop3.tate_spans_disjoint :
    Disjoint (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ)))
      (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ))) := by
  have h := LimitMixedHodgeTop3.tate_vectors_linearIndependent.disjoint_span_image
    (show Disjoint ({0} : Set (Fin 2)) {1} by simp)
  simpa using h

theorem LimitMixedHodgeTop3.tate_spans_sup :
    (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ))) ⊔
      (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ))) = ⊤ := by
  have h := LimitMixedHodgeTop3.tate_vectors_linearIndependent.span_eq_top_of_card_eq_finrank
    (by simp)
  rw [Submodule.span_range_eq_iSup] at h
  rw [← h]
  apply le_antisymm
  · apply sup_le
    · exact le_iSup
        (fun i : Fin 2 ↦ ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single i (1 : ℚ) : Fin 2 → ℚ))) 0
    · exact le_iSup
        (fun i : Fin 2 ↦ ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single i (1 : ℚ) : Fin 2 → ℚ))) 1
  · apply iSup_le
    intro i
    fin_cases i <;> simp

theorem LimitMixedHodgeTop3.tate_span_baseChange (i : Fin 2) :
    (ℚ ∙ (Pi.single i (1 : ℚ) : Fin 2 → ℚ)).baseChange ℂ =
      ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single i (1 : ℚ) : Fin 2 → ℚ)) := by
  rw [Submodule.baseChange_span]
  simp

theorem LimitMixedHodgeTop3.tate_comap_other :
    (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ))).comap
        ((ℚ ∙ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ)).subtype.baseChange ℂ) = ⊥ := by
  let f := (ℚ ∙ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ)).subtype
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (by simp [f])
  have hgf : g.baseChange ℂ ∘ₗ f.baseChange ℂ = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hg]
    simp
  have hf : Function.Injective (f.baseChange ℂ) := by
    intro x y hxy
    apply_fun g.baseChange ℂ at hxy
    simpa [← LinearMap.comp_apply, hgf] using hxy
  ext x
  simp only [Submodule.mem_comap, Submodule.mem_bot]
  constructor
  · intro hx
    apply hf
    rw [map_zero]
    have hm : f.baseChange ℂ x ∈
        (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ))) ⊓
          (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ))) := by
      refine ⟨?_, hx⟩
      rw [← LimitMixedHodgeTop3.tate_span_baseChange 0]
      exact ⟨x, rfl⟩
    exact (disjoint_iff_inf_le.mp LimitMixedHodgeTop3.tate_spans_disjoint) hm
  · rintro rfl
    simp

theorem LimitMixedHodgeTop3.tate_subtype_baseChange_ker :
    ((ℚ ∙ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ)).subtype.baseChange ℂ).ker = ⊥ := by
  let f := (ℚ ∙ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ)).subtype
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (by simp [f])
  have hgf : g.baseChange ℂ ∘ₗ f.baseChange ℂ = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hg]
    simp
  apply LinearMap.ker_eq_bot_of_injective
  intro x y hxy
  apply_fun g.baseChange ℂ at hxy
  rw [← LinearMap.comp_apply, hgf, LinearMap.id_apply,
    ← LinearMap.comp_apply, hgf, LinearMap.id_apply] at hxy
  exact hxy

theorem LimitMixedHodgeTop3.baseChange_subtype_ker
    {V : Type*} [AddCommGroup V] [Module ℚ V] (P : Submodule ℚ V) :
    (P.subtype.baseChange ℂ).ker = ⊥ := by
  obtain ⟨g, hg⟩ := P.subtype.exists_leftInverse_of_injective (by simp)
  have hgf : g.baseChange ℂ ∘ₗ P.subtype.baseChange ℂ = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hg]
    simp
  apply LinearMap.ker_eq_bot_of_injective
  intro x y hxy
  apply_fun g.baseChange ℂ at hxy
  rw [← LinearMap.comp_apply, hgf, LinearMap.id_apply,
    ← LinearMap.comp_apply, hgf, LinearMap.id_apply] at hxy
  exact hxy

theorem LimitMixedHodgeTop3.tate_gr_zero (p : ℤ) :
    e1_grFiltration (e1_weightFiltration e1_tateN 1) e1_tateFiltration 0 p =
      if p ≤ 0 then ⊤ else ⊥ := by
  unfold e1_grFiltration
  rw [show e1_weightFiltration e1_tateN 1 =
      fun k ↦ if k ≤ -1 then ⊥ else if k = 0 then ℚ ∙ Pi.single 0 1
        else if k = 1 then ℚ ∙ Pi.single 0 1 else ⊤ from
    funext LimitMixedHodgeTop3.tate_weight]
  simp only [show ¬ ((0 : ℤ) ≤ -1) by omega, if_neg, show (0 : ℤ) = 0 by rfl,
    if_pos, show (0 : ℤ) - 1 = -1 by omega,
    show (-1 : ℤ) ≤ -1 by omega]
  by_cases hp : p ≤ 0
  · simp only [hp, if_pos, e1_tateFiltration, Submodule.comap_top, Submodule.map_top]
    rw [LinearMap.range_eq_top]
    exact LinearMap.baseChange_surjective _ (Submodule.mkQ_surjective _)
  · have hp1 : p ≠ 1 → e1_tateFiltration p = ⊥ := by
      intro h
      simp [e1_tateFiltration, hp, h]
    by_cases hpone : p = 1
    · subst p
      change ((ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] Pi.single 1 1)).comap
        ((ℚ ∙ Pi.single 0 1).subtype.baseChange ℂ)).map
          (((⊥ : Submodule ℚ (Fin 2 → ℚ)).comap
            (ℚ ∙ Pi.single 0 1).subtype).mkQ.baseChange ℂ) = ⊥
      rw [LimitMixedHodgeTop3.tate_comap_other, Submodule.map_bot]
    · rw [hp1 hpone]
      rw [if_neg hp]
      change ((⊥ : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))).comap
        ((ℚ ∙ Pi.single 0 1).subtype.baseChange ℂ)).map
          (((⊥ : Submodule ℚ (Fin 2 → ℚ)).comap
            (ℚ ∙ Pi.single 0 1).subtype).mkQ.baseChange ℂ) = ⊥
      have hc : ((⊥ : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))).comap
          ((ℚ ∙ Pi.single 0 1).subtype.baseChange ℂ)) = ⊥ := by
        rw [Submodule.comap_bot]
        exact LimitMixedHodgeTop3.tate_subtype_baseChange_ker
      rw [hc, Submodule.map_bot]

theorem LimitMixedHodgeTop3.tate_gr_two (p : ℤ) :
    e1_grFiltration (e1_weightFiltration e1_tateN 1) e1_tateFiltration 2 p =
      if p ≤ 1 then ⊤ else ⊥ := by
  unfold e1_grFiltration
  rw [show e1_weightFiltration e1_tateN 1 =
      fun k ↦ if k ≤ -1 then ⊥ else if k = 0 then ℚ ∙ Pi.single 0 1
        else if k = 1 then ℚ ∙ Pi.single 0 1 else ⊤ from
    funext LimitMixedHodgeTop3.tate_weight]
  by_cases hp0 : p ≤ 0
  · simp only [e1_tateFiltration, if_pos hp0]
    rw [if_pos (hp0.trans (by omega))]
    change ((⊤ : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))).comap
      ((⊤ : Submodule ℚ (Fin 2 → ℚ)).subtype.baseChange ℂ)).map
        (((ℚ ∙ Pi.single 0 1).comap
          (⊤ : Submodule ℚ (Fin 2 → ℚ)).subtype).mkQ.baseChange ℂ) = ⊤
    rw [Submodule.comap_top, Submodule.map_top, LinearMap.range_eq_top]
    exact LinearMap.baseChange_surjective _ (Submodule.mkQ_surjective _)
  by_cases hp1 : p = 1
  · subst p
    simp only [e1_tateFiltration, if_neg (by omega : ¬ (1 : ℤ) ≤ 0), if_pos]
    change ((ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] Pi.single 1 1)).comap
      ((⊤ : Submodule ℚ (Fin 2 → ℚ)).subtype.baseChange ℂ)).map
        (((ℚ ∙ Pi.single 0 1).comap
          (⊤ : Submodule ℚ (Fin 2 → ℚ)).subtype).mkQ.baseChange ℂ) = ⊤
    apply Submodule.eq_top_of_finrank_eq
    have hcod : Module.finrank ℂ
        (ℂ ⊗[ℚ] ((⊤ : Submodule ℚ (Fin 2 → ℚ)) ⧸
          (ℚ ∙ Pi.single 0 1).comap
            (⊤ : Submodule ℚ (Fin 2 → ℚ)).subtype)) = 1 := by
      let P := (ℚ ∙ Pi.single 0 1).comap
        (⊤ : Submodule ℚ (Fin 2 → ℚ)).subtype
      have hP : Module.finrank ℚ P = 1 := by
        rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe le_top)]
        exact finrank_span_singleton (by simp)
      have hq := Submodule.finrank_quotient_add_finrank P
      rw [Module.finrank_baseChange]
      change Module.finrank ℚ (↑(⊤ : Submodule ℚ (Fin 2 → ℚ)) ⧸ P) = 1
      simp only [hP] at hq
      have ht : Module.finrank ℚ ↑(⊤ : Submodule ℚ (Fin 2 → ℚ)) = 2 := by simp
      omega
    rw [hcod]
    let S := ((ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] Pi.single 1 1)).comap
      ((⊤ : Submodule ℚ (Fin 2 → ℚ)).subtype.baseChange ℂ)).map
        (((ℚ ∙ Pi.single 0 1).comap
          (⊤ : Submodule ℚ (Fin 2 → ℚ)).subtype).mkQ.baseChange ℂ)
    have hpos : 0 < Module.finrank ℂ
        ↑S := by
      rw [Module.finrank_pos_iff]
      let x : ℂ ⊗[ℚ] ↑(⊤ : Submodule ℚ (Fin 2 → ℚ)) :=
        (1 : ℂ) ⊗ₜ[ℚ] ⟨Pi.single 1 1, by simp⟩
      let q := ((ℚ ∙ Pi.single 0 1).comap
        (⊤ : Submodule ℚ (Fin 2 → ℚ)).subtype).mkQ.baseChange ℂ
      have hx : x ∈ (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] Pi.single 1 1)).comap
          ((⊤ : Submodule ℚ (Fin 2 → ℚ)).subtype.baseChange ℂ) := by
        change ((⊤ : Submodule ℚ (Fin 2 → ℚ)).subtype.baseChange ℂ) x ∈
          (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] Pi.single 1 1) :
            Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)))
        simp [x]
      have hqx : q x ≠ 0 := by
        simp only [q, x, LinearMap.baseChange_tmul, one_smul, ne_eq]
        rw [Module.FaithfullyFlat.one_tmul_eq_zero_iff]
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change ¬ Pi.single 1 1 ∈ ℚ ∙ Pi.single 0 1
        rw [Submodule.mem_span_singleton]
        simp only [not_exists]
        intro c h
        have hc := congrFun h 1
        simp at hc
      change Nontrivial S
      exact ⟨⟨q x, ⟨x, hx, rfl⟩⟩, 0, by
        intro heq
        exact hqx (congrArg Subtype.val heq)⟩
    have hle := S.finrank_le
    change Module.finrank ℂ ↑S = 1
    omega
  · have hp : ¬ p ≤ 1 := by omega
    simp only [e1_tateFiltration, if_neg hp0, if_neg hp1, if_neg hp]
    change ((⊥ : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))).comap
      ((⊤ : Submodule ℚ (Fin 2 → ℚ)).subtype.baseChange ℂ)).map
        (((ℚ ∙ Pi.single 0 1).comap
          (⊤ : Submodule ℚ (Fin 2 → ℚ)).subtype).mkQ.baseChange ℂ) = ⊥
    rw [Submodule.comap_bot, LimitMixedHodgeTop3.baseChange_subtype_ker, Submodule.map_bot]

theorem LimitMixedHodgeTop3.tate_isMixedHodge :
    e1_IsMixedHodge (e1_weightFiltration e1_tateN 1) e1_tateFiltration := by
  have hW := e1_weightFiltration_isWeight
    (show IsNilpotent e1_tateN from ⟨2, LimitMixedHodgeTop3.tateN_sq⟩) 1
  refine ⟨hW.mono, hW.bot, hW.top, LimitMixedHodgeTop3.tateFiltration_antitone, fun k ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst k
    rw [show e1_grFiltration (e1_weightFiltration e1_tateN 1) e1_tateFiltration 0 =
      fun p ↦ if p ≤ 0 then ⊤ else ⊥ from funext LimitMixedHodgeTop3.tate_gr_zero]
    simpa using LimitMixedHodgeTop3.hodge_step (V := e1_Gr
      (e1_weightFiltration e1_tateN 1) 0) 0
  by_cases hk2 : k = 2
  · subst k
    rw [show e1_grFiltration (e1_weightFiltration e1_tateN 1) e1_tateFiltration 2 =
      fun p ↦ if p ≤ 1 then ⊤ else ⊥ from funext LimitMixedHodgeTop3.tate_gr_two]
    simpa using LimitMixedHodgeTop3.hodge_step (V := e1_Gr
      (e1_weightFiltration e1_tateN 1) 2) 1
  apply LimitMixedHodgeTop3.gr_hodge_of_eq
  rw [LimitMixedHodgeTop3.tate_weight, LimitMixedHodgeTop3.tate_weight]
  split_ifs <;> first | rfl | omega

theorem LimitMixedHodgeTop3.tateBad_gr_zero_one :
    e1_grFiltration (e1_weightFiltration e1_tateN 1) e1_tateBadFiltration 0 1 = ⊤ := by
  unfold e1_grFiltration
  rw [show e1_weightFiltration e1_tateN 1 =
      fun k ↦ if k ≤ -1 then ⊥ else if k = 0 then ℚ ∙ Pi.single 0 1
        else if k = 1 then ℚ ∙ Pi.single 0 1 else ⊤ from
    funext LimitMixedHodgeTop3.tate_weight]
  change ((ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] Pi.single 0 1)).comap
    ((ℚ ∙ Pi.single 0 1).subtype.baseChange ℂ)).map
      (((⊥ : Submodule ℚ (Fin 2 → ℚ)).comap
        (ℚ ∙ Pi.single 0 1).subtype).mkQ.baseChange ℂ) = ⊤
  have hc : (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ]
      (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ))).comap
      ((ℚ ∙ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ)).subtype.baseChange ℂ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    change ((ℚ ∙ Pi.single 0 1).subtype.baseChange ℂ) x ∈
      ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] Pi.single 0 1)
    rw [← LimitMixedHodgeTop3.tate_span_baseChange 0]
    exact ⟨x, rfl⟩
  rw [hc, Submodule.map_top, LinearMap.range_eq_top]
  exact LinearMap.baseChange_surjective _ (Submodule.mkQ_surjective _)

theorem LimitMixedHodgeTop3.tate_gr_zero_finrank :
    Module.finrank ℂ (ℂ ⊗[ℚ] e1_Gr (e1_weightFiltration e1_tateN 1) 0) = 1 := by
  rw [Module.finrank_baseChange]
  rw [show e1_weightFiltration e1_tateN 1 =
      fun k ↦ if k ≤ -1 then ⊥ else if k = 0 then ℚ ∙ Pi.single 0 1
        else if k = 1 then ℚ ∙ Pi.single 0 1 else ⊤ from
    funext LimitMixedHodgeTop3.tate_weight]
  let P := (⊥ : Submodule ℚ (Fin 2 → ℚ)).comap (ℚ ∙ Pi.single 0 1).subtype
  have hP0 : P = ⊥ := by
    change (⊥ : Submodule ℚ (Fin 2 → ℚ)).comap
      (ℚ ∙ Pi.single 0 1).subtype = ⊥
    rw [Submodule.comap_bot]
    exact LinearMap.ker_eq_bot_of_injective (Submodule.injective_subtype _)
  have hP : Module.finrank ℚ P = 0 := by rw [hP0]; simp
  have hq := Submodule.finrank_quotient_add_finrank P
  have ht : Module.finrank ℚ ↑(ℚ ∙ (Pi.single 0 1 : Fin 2 → ℚ)) = 1 :=
    finrank_span_singleton (by simp)
  change Module.finrank ℚ (↑(ℚ ∙ Pi.single 0 1) ⧸ P) = 1
  omega

theorem LimitMixedHodgeTop3.tateBad_not_isMixedHodge :
    ¬ e1_IsMixedHodge (e1_weightFiltration e1_tateN 1) e1_tateBadFiltration := by
  intro h
  have hG := h.graded 0
  have h1 : e1_grFiltration (e1_weightFiltration e1_tateN 1)
      e1_tateBadFiltration 0 1 = ⊤ := LimitMixedHodgeTop3.tateBad_gr_zero_one
  have h0 : e1_grFiltration (e1_weightFiltration e1_tateN 1)
      e1_tateBadFiltration 0 0 = ⊤ := by
    apply top_unique
    rw [← h1]
    exact hG.antitone (by omega)
  have hd := (hG.isCompl 1).disjoint.eq_bot
  rw [h1] at hd
  norm_num at hd
  rw [h0, d1_map_sigmaQ_top] at hd
  have hpos : 0 < Module.finrank ℂ
      (ℂ ⊗[ℚ] e1_Gr (e1_weightFiltration e1_tateN 1) 0) := by
    rw [LimitMixedHodgeTop3.tate_gr_zero_finrank]
    omega
  haveI : Nontrivial (ℂ ⊗[ℚ] e1_Gr (e1_weightFiltration e1_tateN 1) 0) :=
    Module.finrank_pos_iff.mp hpos
  exact top_ne_bot hd

theorem LimitMixedHodgeTop3.gr_eq_top_of_eq_top
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (W : ℤ → Submodule ℚ V) (F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (n p : ℤ) (hp : F p = ⊤) : e1_grFiltration W F n p = ⊤ := by
  unfold e1_grFiltration
  rw [hp, Submodule.comap_top, Submodule.map_top, LinearMap.range_eq_top]
  exact LinearMap.baseChange_surjective _ (Submodule.mkQ_surjective _)

theorem LimitMixedHodgeTop3.gr_eq_bot_of_eq_bot
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (W : ℤ → Submodule ℚ V) (F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (n p : ℤ) (hp : F p = ⊥) : e1_grFiltration W F n p = ⊥ := by
  unfold e1_grFiltration
  rw [hp, Submodule.comap_bot, LimitMixedHodgeTop3.baseChange_subtype_ker,
    Submodule.map_bot]

theorem LimitMixedHodgeTop3.gr_subsingleton_of_top
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    {W : ℤ → Submodule ℚ V} {F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)}
    {n a : ℤ} (hG : d1_IsHodgeFiltration n (e1_grFiltration W F n))
    (ha : F a = ⊤) (hn : n < 2 * a) : Subsingleton (e1_Gr W n) := by
  have htop := LimitMixedHodgeTop3.gr_eq_top_of_eq_top W F n a ha
  have hqtop : e1_grFiltration W F n (n - a + 1) = ⊤ := by
    apply top_unique
    rw [← htop]
    exact hG.antitone (by omega)
  have hd := (hG.isCompl a).disjoint.eq_bot
  rw [htop, hqtop, d1_map_sigmaQ_top, top_inf_eq] at hd
  exact ⟨fun x y ↦ by
    have hxmem : (1 : ℂ) ⊗ₜ[ℚ] x ∈
        (⊤ : Submodule ℂ (ℂ ⊗[ℚ] e1_Gr W n)) := trivial
    have hymem : (1 : ℂ) ⊗ₜ[ℚ] y ∈
        (⊤ : Submodule ℂ (ℂ ⊗[ℚ] e1_Gr W n)) := trivial
    rw [hd] at hxmem hymem
    have hx : (1 : ℂ) ⊗ₜ[ℚ] x = 0 := hxmem
    have hy : (1 : ℂ) ⊗ₜ[ℚ] y = 0 := hymem
    rw [Module.FaithfullyFlat.one_tmul_eq_zero_iff] at hx hy
    exact hx.trans hy.symm⟩

theorem LimitMixedHodgeTop3.gr_subsingleton_of_bot
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    {W : ℤ → Submodule ℚ V} {F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)}
    {n b : ℤ} (hG : d1_IsHodgeFiltration n (e1_grFiltration W F n))
    (hb : F b = ⊥) (hn : 2 * (b - 1) < n) : Subsingleton (e1_Gr W n) := by
  have hbot := LimitMixedHodgeTop3.gr_eq_bot_of_eq_bot W F n b hb
  have hqbot : e1_grFiltration W F n (n - b + 1) = ⊥ := by
    apply le_bot_iff.mp
    rw [← hbot]
    exact hG.antitone (by omega)
  have hd := (hG.isCompl b).sup_eq_top
  rw [hbot, hqbot, Submodule.map_bot, bot_sup_eq] at hd
  exact ⟨fun x y ↦ by
    have hxmem : (1 : ℂ) ⊗ₜ[ℚ] x ∈
        (⊤ : Submodule ℂ (ℂ ⊗[ℚ] e1_Gr W n)) := trivial
    have hymem : (1 : ℂ) ⊗ₜ[ℚ] y ∈
        (⊤ : Submodule ℂ (ℂ ⊗[ℚ] e1_Gr W n)) := trivial
    rw [← hd] at hxmem hymem
    have hx : (1 : ℂ) ⊗ₜ[ℚ] x = 0 := hxmem
    have hy : (1 : ℂ) ⊗ₜ[ℚ] y = 0 := hymem
    rw [Module.FaithfullyFlat.one_tmul_eq_zero_iff] at hx hy
    exact hx.trans hy.symm⟩

theorem LimitMixedHodgeTop3.eq_of_gr_subsingleton
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : ℤ → Submodule ℚ V) (hW : Monotone W) (n : ℤ)
    (h : Subsingleton (e1_Gr W n)) : W (n - 1) = W n := by
  letI := h
  have hP : (W (n - 1)).comap (W n).subtype = ⊤ :=
    Submodule.Quotient.subsingleton_iff.mp inferInstance
  apply le_antisymm
  · exact hW (by omega)
  · intro x hx
    have hm : (⟨x, hx⟩ : W n) ∈ (W (n - 1)).comap (W n).subtype := by
      rw [hP]
      trivial
    exact hm

theorem LimitMixedHodgeTop3.eq_steps_down
    {V : Type*} [AddCommGroup V] [Module ℚ V] (W : ℤ → Submodule ℚ V)
    (b c : ℤ) (hc : c ≤ b) (heq : ∀ n, n ≤ b → W (n - 1) = W n) : W c = W b := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, c = b - d := ⟨(b - c).toNat, by omega⟩
  subst c
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show b - ((d + 1 : ℕ) : ℤ) = (b - d) - 1 by push_cast; ring,
        heq (b - d) (by omega), ih (by omega)]

theorem LimitMixedHodgeTop3.eq_steps_up
    {V : Type*} [AddCommGroup V] [Module ℚ V] (W : ℤ → Submodule ℚ V)
    (u c : ℤ) (hc : u ≤ c) (heq : ∀ n, u < n → W (n - 1) = W n) : W u = W c := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, c = u + d := ⟨(c - u).toNat, by omega⟩
  subst c
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show u + ((d + 1 : ℕ) : ℤ) = (u + d) + 1 by push_cast; ring]
      calc
        W u = W (u + d) := ih (by omega)
        _ = W ((u + d) + 1) := by
          simpa only [add_sub_cancel_right] using heq ((u + d) + 1) (by omega)

theorem LimitMixedHodgeTop3.map_pow_le
    {V : Type*} [AddCommGroup V] [Module ℚ V] {N : Module.End ℚ V} {w : ℤ}
    {W : ℤ → Submodule ℚ V} (hW : e1_IsWeightFiltrationOf N w W)
    (m : ℕ) (r : ℤ) : (W r).map (N ^ m) ≤ W (r - 2 * m) := by
  induction m generalizing r with
  | zero => simpa [Module.End.one_eq_id]
  | succ m ih =>
      rintro y ⟨x, hx, rfl⟩
      have hxN : N x ∈ W (r - 2) := hW.map_le r ⟨x, hx, rfl⟩
      have hm := ih (r - 2) ⟨N x, hxN, rfl⟩
      convert hm using 1 <;> simp [pow_succ, Module.End.mul_apply] <;> push_cast <;> ring

theorem LimitMixedHodgeTop3.level_of_isMixedHodge
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {N : Module.End ℚ V} (hN : IsNilpotent N) {w a : ℤ} {k : ℕ}
    {F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)}
    (h : e1_IsMixedHodge (e1_weightFiltration N w) F)
    (ha : F a = ⊤) (hk : F (a + k + 1) = ⊥) : N ^ (k + 1) = 0 := by
  let W := e1_weightFiltration N w
  have hW := e1_weightFiltration_isWeight hN w
  have heqLower : ∀ n : ℤ, n < 2 * a → W (n - 1) = W n := by
    intro n hn
    apply LimitMixedHodgeTop3.eq_of_gr_subsingleton W h.mono n
    exact LimitMixedHodgeTop3.gr_subsingleton_of_top (h.graded n) ha hn
  have heqUpper : ∀ n : ℤ, 2 * (a + k) < n → W (n - 1) = W n := by
    intro n hn
    apply LimitMixedHodgeTop3.eq_of_gr_subsingleton W h.mono n
    exact LimitMixedHodgeTop3.gr_subsingleton_of_bot (h.graded n) hk (by push_cast at hn ⊢; omega)
  have hbot : W (2 * a - 1) = ⊥ := by
    obtain ⟨c, hc⟩ := h.bot
    change W c = ⊥ at hc
    by_cases hcb : c ≤ 2 * a - 1
    · rw [← hc, LimitMixedHodgeTop3.eq_steps_down W (2 * a - 1) c hcb]
      intro n hn
      exact heqLower n (by omega)
    · apply le_bot_iff.mp
      rw [← hc]
      exact h.mono (by omega)
  have htop : W (2 * (a + k)) = ⊤ := by
    obtain ⟨c, hc⟩ := h.top
    change W c = ⊤ at hc
    by_cases huc : 2 * (a + k) ≤ c
    · rw [← hc, LimitMixedHodgeTop3.eq_steps_up W (2 * (a + k)) c huc heqUpper]
    · apply top_unique
      rw [← hc]
      exact h.mono (by omega)
  apply LinearMap.ext
  intro x
  have hx : x ∈ W (2 * (a + k)) := by rw [htop]; trivial
  have hm := (LimitMixedHodgeTop3.map_pow_le hW (k + 1) (2 * (a + k)))
    ⟨x, hx, rfl⟩
  have hind : 2 * (a + (k : ℤ)) - 2 * ((k + 1 : ℕ) : ℤ) = 2 * a - 2 := by
    push_cast
    ring
  rw [hind] at hm
  have hm' : (N ^ (k + 1)) x ∈ W (2 * a - 1) := by
    exact h.mono (by omega) hm
  rw [hbot] at hm'
  simpa using hm'

theorem LimitMixedHodgeTop3.map_transport_cast
    {B : Type*} [TopologicalSpace B] (L : d1_LocalSystem B)
    (F : ℤ → (b : B) → Submodule ℂ (L.cFiber b)) (p : ℤ)
    {b b' b₀ : B} (h : b' = b) (g : Path.Homotopic.Quotient b' b₀) :
    (F p b').map (LinearEquiv.baseChange ℚ ℂ _ _ (L.transport g)).toLinearMap =
      (F p b).map
        (LinearEquiv.baseChange ℚ ℂ _ _ (L.transport (g.cast h.symm rfl))).toLinearMap := by
  subst b'
  simp

theorem LimitMixedHodgeTop3.transport_symm
    {B : Type*} [TopologicalSpace B] (L : d1_LocalSystem B)
    {b b' : B} (g : Path.Homotopic.Quotient b b') :
    L.transport g.symm = (L.transport g).symm := by
  apply LinearEquiv.ext
  intro x
  apply (L.transport g).injective
  rw [← L.d1per_transport_trans g.symm g x,
    Path.Homotopic.Quotient.symm_trans]
  change L.transport (Path.Homotopic.Quotient.mk (Path.refl b')) x = _
  rw [L.d1per_transport_refl, LinearEquiv.apply_symm_apply]

theorem LimitMixedHodgeTop3.periodMap_vadd
    (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ z : ℍ) (p : ℤ) :
    e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) p =
      (e1_periodMap V z₀ z p).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ) := by
  unfold e1_periodMap e1_liftTransport e1_monodromy
  rw [LimitMixedHodgeTop3.map_transport_cast V.L V.F p (e1_cover_vadd z)]
  rw [← Submodule.map_comp]
  congr 1
  rw [LimitMixedHodgeTop2.liftPath_vadd]
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul c x =>
      simp only [LinearEquiv.coe_coe, LinearEquiv.baseChange_tmul, LinearMap.comp_apply,
        LinearMap.baseChange_tmul]
      rw [V.L.d1per_transport_trans]
      rw [LimitMixedHodgeTop3.transport_symm]
  | add x y hx hy => simp only [map_add, hx, hy]

end HodgeLean.Foundations.Program
