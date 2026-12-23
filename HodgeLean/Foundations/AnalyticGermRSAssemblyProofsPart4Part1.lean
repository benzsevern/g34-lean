module

public import HodgeLean.Foundations.AnalyticGermRSAssemblyDefs
public import HodgeLean.Foundations.AnalyticGermLyingOver
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Topology.DerivedSet
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Algebra.Module.Submodule.Union
public import HodgeLean.Foundations.AnalyticGermRSAssemblyProofsPart3

@[expose] public section


/-! # Homogeneous cone projection and vertex extension

Implication from punctured homogeneous analytic cone data to a finite pure
cover of the cone, from a pure cone to a surjective finite proper whole-cone
projection, and from such a projection to vertex analyticity, glued over the
finite cover. The six confinement and sheet interfaces and the attained
dimension projection are preserved.
-/

noncomputable section
open Set Filter Topology Polynomial
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open scoped NNReal ENNReal MeasureTheory
namespace HodgeLean.Foundations

set_option linter.unusedVariables false in
/-- Near a point of a locally analytic set, local purity identifies the points
having a local component of a given dimension with the union of the zero sets
of the minimal primes of that dimension at the point. -/
theorem adim9b_local_parts_of_LP (n : ℕ)
    (hLP : ∀ (n e m : ℕ) (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
      (hdim : ringKrullDim (AnalyticGerm n ⧸ P) = (e : WithBot ℕ∞))
      (g : Fin m → AnalyticGerm n)
      (hgen : Ideal.span (Set.range g) = P)
      (f : Fin m → (Fin n → ℂ) → ℂ)
      (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin n → ℂ) ∈ U)
      (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
      (hrep : ∀ j, Germ.ofFun (f j) = (g j).val),
      ∃ W : Set (Fin n → ℂ), IsOpen W ∧ (0 : Fin n → ℂ) ∈ W ∧ W ⊆ U ∧
        ∀ y ∈ W, (∀ j, f j y = 0) →
          ∀ Q ∈ (adim2_ideal n
            (adim2_germ n {z | ∀ j, f j z = 0} y)).minimalPrimes,
            ringKrullDim (AnalyticGerm n ⧸ Q) = (e : WithBot ℕ∞))
    (A : Set (Fin (n + 1) → ℂ))
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin (n + 1) → ℂ) ∈ U)
    (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ) (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hA : ∀ z ∈ U, (z ∈ A ↔ ∀ j, f j z = 0)) :
    ∃ (F : Finset (Ideal (AnalyticGerm (n + 1))))
      (s : Ideal (AnalyticGerm (n + 1)) → Finset ((Fin (n + 1) → ℂ) → ℂ)),
      (∀ P ∈ F, P.IsPrime) ∧
      (∀ P ∈ F, adim2_ideal (n + 1)
        (adim2_germ (n + 1) {z | ∀ h ∈ s P, h z = 0} 0) = P) ∧
      ∀ᶠ y in 𝓝 (0 : Fin (n + 1) → ℂ), (∀ P ∈ F, ∀ h ∈ s P, AnalyticAt ℂ h y) ∧
        ∀ d : ℕ, ((y ∈ A ∧ ∃ Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A y)).minimalPrimes,
            ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) = (d : WithBot ℕ∞)) ↔
          ∃ P ∈ F, ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (d : WithBot ℕ∞) ∧
            ∀ h ∈ s P, h y = 0) := by
  classical
  obtain ⟨s0, hs0⟩ := adim9b_local_equations_of_representatives (n + 1) m A 0 U hU hU0 f hf hA
  obtain ⟨F, hF, hcover⟩ := adim3_minimal_prime_cover (n + 1) s0
  rw [← hs0] at hF hcover
  choose rep hrepa hrep using fun g : AnalyticGerm (n + 1) ↦ g.property
  let s : Ideal (AnalyticGerm (n + 1)) → Finset ((Fin (n + 1) → ℂ) → ℂ) :=
    fun P ↦ (adim2_generators (n + 1) P).image rep
  let Z : Ideal (AnalyticGerm (n + 1)) → Set (Fin (n + 1) → ℂ) :=
    fun P ↦ {z | ∀ h ∈ s P, h z = 0}
  have hFmin : ∀ P ∈ F, P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A 0)).minimalPrimes := by
    intro P hP
    rw [← hF]
    exact hP
  have hFprime : ∀ P ∈ F, P.IsPrime := fun P hP ↦ (hFmin P hP).isPrime
  have hZgerm : ∀ P, adim2_germ (n + 1) (Z P) 0 = adim2_zeroSet (n + 1) P := by
    intro P
    rw [adim9b_zeroSet_eq (n + 1) rep hrep P]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z ↦ by
      simp only [Z, s, zero_add, Set.mem_ofPred_eq, Finset.forall_mem_image]
  have hZideal : ∀ P ∈ F, adim2_ideal (n + 1) (adim2_germ (n + 1) (Z P) 0) = P := by
    intro P hP
    rw [hZgerm]
    exact adim9b_minimal_component_ideal (n + 1) _ F hF hcover P hP
  have hdimP : ∀ P ∈ F, ∃ e : ℕ,
      ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (e : WithBot ℕ∞) := by
    intro P hP
    obtain ⟨d, -, -, -, -, -, -, hd⟩ := adim5_finite_parameters (n + 1) P (hFprime P hP)
    exact ⟨d, hd.symm.trans (adim6_parameter_dimension d)⟩
  choose! e he using hdimP
  have hcov0 : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), (z ∈ A ↔ ∃ P ∈ F, z ∈ Z P) := by
    have h := Germ.coe_eq.mp (hcover.trans (adim9b_sup_zeroSet_eq (n + 1) rep hrep F))
    filter_upwards [h] with z hz
    have hz' : (0 + z ∈ A) = ∃ P ∈ F, ∀ g ∈ adim2_generators (n + 1) P, rep g z = 0 := hz
    rw [zero_add] at hz'
    rw [hz']
    simp only [Z, s, Set.mem_ofPred_eq, Finset.forall_mem_image]
  have han : ∀ᶠ y in 𝓝 (0 : Fin (n + 1) → ℂ), ∀ P ∈ F, ∀ h ∈ s P, AnalyticAt ℂ h y := by
    refine (eventually_all_finset F).mpr fun P _ ↦ (eventually_all_finset (s P)).mpr ?_
    intro h hh
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hh
    exact (hrepa g).eventually_analyticAt
  obtain ⟨V, hVsub, hV, hV0⟩ := mem_nhds_iff.mp han
  have hsV : ∀ P ∈ F, ∀ h ∈ s P, AnalyticOnNhd ℂ h V :=
    fun P hP h hh y hy ↦ hVsub hy P hP h hh
  have hlp : ∀ P ∈ F, ∀ᶠ y in 𝓝 (0 : Fin (n + 1) → ℂ), y ∈ Z P →
      ∀ Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) (Z P) y)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) = (e P : WithBot ℕ∞) := by
    intro P hP
    let G := adim2_generators (n + 1) P
    let g : Fin G.card → AnalyticGerm (n + 1) := fun j ↦ (G.equivFin.symm j).val
    have hrange : Set.range g = (G : Set (AnalyticGerm (n + 1))) := by
      ext b
      constructor
      · rintro ⟨j, rfl⟩
        exact (G.equivFin.symm j).property
      · intro hb
        exact ⟨G.equivFin ⟨b, hb⟩, by simp [g]⟩
    have hg : Ideal.span (Set.range g) = P := by
      rw [hrange]
      exact adim9b_span_generators (n + 1) P
    have hset : {z | ∀ j, rep (g j) z = 0} = Z P := by
      ext z
      constructor
      · intro hz h hh
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hh
        simpa [g] using hz (G.equivFin ⟨b, hb⟩)
      · intro hz j
        exact hz _ (Finset.mem_image_of_mem rep (G.equivFin.symm j).property)
    obtain ⟨W, hW, hW0, -, hWlp⟩ := hLP (n + 1) (e P) G.card P (hFprime P hP) (he P hP) g hg
      (fun j ↦ rep (g j)) V hV hV0
      (fun j ↦ hsV P hP _ (Finset.mem_image_of_mem rep (G.equivFin.symm j).property))
      (fun j ↦ hrep (g j))
    filter_upwards [hW.mem_nhds hW0] with y hy hyZ
    rw [← hset] at hyZ ⊢
    exact hWlp y hy hyZ
  have hT : ∀ P ∈ F, ∀ P' ∈ F, ∀ᶠ y in 𝓝 (0 : Fin (n + 1) → ℂ), P' ≠ P →
      y ∈ Z P ∩ Z P' → ∀ Q : Ideal (AnalyticGerm (n + 1)), Q.IsPrime →
        adim2_zeroSet (n + 1) Q ≤ adim2_germ (n + 1) (Z P ∩ Z P') y →
        ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) + 1 ≤ (e P : WithBot ℕ∞) := by
    intro P hP P' hP'
    by_cases hPP : P' = P
    · exact Eventually.of_forall fun y h ↦ absurd hPP h
    have hev := adim9b_prime_dimension_drop_near n (e P) (Z P ∩ Z P') V hV hV0 (s P ∪ s P')
      (by
        intro h hh
        rcases Finset.mem_union.mp hh with hh | hh
        · exact hsV P hP h hh
        · exact hsV P' hP' h hh)
      (by
        intro z _
        simp only [Z, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.forall_mem_union])
      (by
        intro Q hQ
        have hanti : ∀ (S T : adim2_SetGerm (n + 1)), S ≤ T →
            adim2_ideal (n + 1) T ≤ adim2_ideal (n + 1) S := fun S T hST a ha ↦ hST.trans ha
        have hPQ : P ≤ Q := by
          rw [← hZideal P hP]
          refine (hanti _ _ ?_).trans hQ.1.2
          exact Germ.coe_le.mpr (Eventually.of_forall fun z hz ↦ hz.1)
        have hP'Q : P' ≤ Q := by
          rw [← hZideal P' hP']
          refine (hanti _ _ ?_).trans hQ.1.2
          exact Germ.coe_le.mpr (Eventually.of_forall fun z hz ↦ hz.2)
        have hnot : ¬ P' ≤ P := fun hle ↦
          hPP (hle.antisymm ((hFmin P hP).2 (hFmin P' hP').1 hle))
        obtain ⟨b, hbP', hbP⟩ := Set.not_subset.mp hnot
        have := hFprime P hP
        rw [← he P hP]
        exact adim9b_krullDim_drop P Q hPQ b hbP (hP'Q hbP'))
    filter_upwards [hev] with y hy _ hyT
    exact hy hyT
  have hlp' := (eventually_all_finset F).mpr hlp
  have hT' : ∀ᶠ y in 𝓝 (0 : Fin (n + 1) → ℂ), ∀ P ∈ F, ∀ P' ∈ F, P' ≠ P →
      y ∈ Z P ∩ Z P' → ∀ Q : Ideal (AnalyticGerm (n + 1)), Q.IsPrime →
        adim2_zeroSet (n + 1) Q ≤ adim2_germ (n + 1) (Z P ∩ Z P') y →
        ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) + 1 ≤ (e P : WithBot ℕ∞) :=
    (eventually_all_finset F).mpr fun P hP ↦ (eventually_all_finset F).mpr (hT P hP)
  refine ⟨F, s, hFprime, hZideal, ?_⟩
  filter_upwards [han, hcov0.eventually_nhds, hlp', hT'] with y hyan hycov hylp hyT
  refine ⟨hyan, ?_⟩
  have hgermA : adim2_germ (n + 1) A y = F.sup (fun P ↦ adim2_germ (n + 1) (Z P) y) := by
    rw [adim9b_finset_sup_germ]
    apply Germ.coe_eq.mpr
    have hc : Tendsto (fun z : Fin (n + 1) → ℂ ↦ y + z) (𝓝 0) (𝓝 y) := by
      have h := (tendsto_id (x := 𝓝 (0 : Fin (n + 1) → ℂ))).const_add y
      rw [add_zero] at h
      exact h
    filter_upwards [hc.eventually hycov] with z hz
    exact propext hz
  have hIA : adim2_ideal (n + 1) (adim2_germ (n + 1) A y) =
      F.inf (fun P ↦ adim2_ideal (n + 1) (adim2_germ (n + 1) (Z P) y)) := by
    rw [hgermA, adim9b_ideal_finset_sup]
  have hstep : ∀ Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A y)).minimalPrimes,
      ∃ P ∈ F, Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) (Z P) y)).minimalPrimes ∧
        y ∈ Z P ∧ ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) = (e P : WithBot ℕ∞) := by
    intro Q hQ
    rw [hIA] at hQ
    obtain ⟨P, hP, hQP⟩ := adim9b_minimalPrime_of_finset_inf F _ Q hQ
    have hyZ : y ∈ Z P := by
      by_contra hyZ
      simp only [Z, Set.mem_ofPred_eq, not_forall] at hyZ
      obtain ⟨h, hh, hhy⟩ := hyZ
      have hev : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), h (y + z) ≠ 0 := by
        have hc : ContinuousAt (fun z : Fin (n + 1) → ℂ ↦ h (y + z)) 0 :=
          ((hyan P hP h hh).continuousAt).comp_of_eq
            (continuousAt_const.add continuousAt_id) (by simp)
        exact hc.eventually_ne (by simpa using hhy)
      have h1 : (1 : AnalyticGerm (n + 1)) ∈
          adim2_ideal (n + 1) (adim2_germ (n + 1) (Z P) y) := by
        change ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), y + z ∈ Z P → (1 : ℂ) = 0
        filter_upwards [hev] with z hz hzZ
        exact absurd (hzZ h hh) hz
      exact hQP.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr (hQP.1.2 h1))
    exact ⟨P, hP, hQP, hyZ, hylp P hP hyZ Q hQP⟩
  intro d
  constructor
  · rintro ⟨-, Q, hQ, hQd⟩
    obtain ⟨P, hP, -, hyZ, hQe⟩ := hstep Q hQ
    exact ⟨P, hP, (he P hP).trans (hQe.symm.trans hQd), hyZ⟩
  · rintro ⟨P, hP, hPd, hyZ⟩
    have hyA : y ∈ A := hycov.self_of_nhds.mpr ⟨P, hP, hyZ⟩
    refine ⟨hyA, ?_⟩
    obtain ⟨Q', hQ'⟩ := Ideal.nonempty_minimalPrimes
      (adim9b_germ_ideal_ne_top (n + 1) (Z P) y hyZ)
    have hQ'e := hylp P hP hyZ Q' hQ'
    have hIQ' : adim2_ideal (n + 1) (adim2_germ (n + 1) A y) ≤ Q' := by
      rw [hIA]
      exact (Finset.inf_le hP).trans hQ'.1.2
    have := hQ'.1.1
    obtain ⟨Q, hQ, hQQ'⟩ := Ideal.exists_minimalPrimes_le hIQ'
    obtain ⟨P0, hP0, hQP0, hyZ0, -⟩ := hstep Q hQ
    by_cases hP0P : P0 = P
    · rw [hP0P] at hQP0
      have hQeq : Q = Q' := hQQ'.antisymm (hQ'.2 hQP0.1 hQQ')
      refine ⟨Q, hQ, ?_⟩
      rw [hQeq, hQ'e, ← he P hP, hPd]
    · exfalso
      have hsub : adim2_zeroSet (n + 1) Q' ≤ adim2_germ (n + 1) (Z P ∩ Z P0) y := by
        refine adim9b_zeroSet_le_germ_of_equations Q' _ y (s P ∪ s P0) ?_
          (Eventually.of_forall fun z ↦ by
            simp only [Z, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.forall_mem_union]) ?_
        · intro h hh
          rcases Finset.mem_union.mp hh with hh | hh
          · exact hyan P hP h hh
          · exact hyan P0 hP0 h hh
        · intro h hh
          rcases Finset.mem_union.mp hh with hh' | hh'
          · apply hQ'.1.2
            change ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), y + z ∈ Z P → h (y + z) = 0
            exact Eventually.of_forall fun z hz ↦ hz h hh'
          · apply hQQ'
            apply hQP0.1.2
            change ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), y + z ∈ Z P0 → h (y + z) = 0
            exact Eventually.of_forall fun z hz ↦ hz h hh'
      have hbad := hyT P hP P0 hP0 hP0P ⟨hyZ, hyZ0⟩ Q' hQ'.1.1 hsub
      rw [hQ'e] at hbad
      have h2 : e P + 1 ≤ e P := by exact_mod_cast hbad
      omega

#print axioms adim9b_local_parts_of_LP

set_option linter.unusedVariables false in
/-- Near every point of the cone, local purity gives finite analytic equations
for each component-dimension part. -/
theorem adim9b_componentDimensionPart_equations_near_of_LP (n : ℕ)
    (C : Set (Fin (n + 1) → ℂ))
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (hLP : ∀ (n e m : ℕ) (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
      (hdim : ringKrullDim (AnalyticGerm n ⧸ P) = (e : WithBot ℕ∞))
      (g : Fin m → AnalyticGerm n)
      (hgen : Ideal.span (Set.range g) = P)
      (f : Fin m → (Fin n → ℂ) → ℂ)
      (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin n → ℂ) ∈ U)
      (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
      (hrep : ∀ j, Germ.ofFun (f j) = (g j).val),
      ∃ W : Set (Fin n → ℂ), IsOpen W ∧ (0 : Fin n → ℂ) ∈ W ∧ W ⊆ U ∧
        ∀ y ∈ W, (∀ j, f j y = 0) →
          ∀ Q ∈ (adim2_ideal n
            (adim2_germ n {z | ∀ j, f j z = 0} y)).minimalPrimes,
            ringKrullDim (AnalyticGerm n ⧸ Q) = (e : WithBot ℕ∞))
    (d : ℕ) :
    ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧
      ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ adim9_componentDimensionPart n C d ↔ ∀ j, f j z = 0) := by
  classical
  intro x hx
  obtain ⟨U, hU, hxU, hU0, m, f, hf, hC⟩ := hloc x hx
  let U' : Set (Fin (n + 1) → ℂ) := (fun z ↦ x + z) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_const.add continuous_id)
  have h0U' : (0 : Fin (n + 1) → ℂ) ∈ U' := by simpa [U'] using hxU
  obtain ⟨F, s, -, -, hev⟩ := adim9b_local_parts_of_LP n hLP {z | x + z ∈ C} U' hU' h0U' m
    (fun j z ↦ f j (x + z))
    (fun j z hz ↦ (hf j (x + z) hz).comp_of_eq (analyticAt_const.add analyticAt_id) rfl)
    (fun z hz ↦ hC (x + z) hz)
  obtain ⟨W, hWsub, hW, hW0⟩ := mem_nhds_iff.mp (hev.and (hU'.mem_nhds h0U'))
  obtain ⟨t, ht, htz⟩ := adim9b_union_zero_equations W (F.filter fun P ↦
      ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (d : WithBot ℕ∞)) s
    (fun P hP h hh y hy ↦ (hWsub hy).1.1 P (Finset.mem_filter.mp hP).1 h hh)
  refine ⟨(fun z ↦ z - x) ⁻¹' W, hW.preimage (continuous_id.sub continuous_const),
    by simpa using hW0, ?_, t.card, fun j z ↦ (t.equivFin.symm j).val (z - x), ?_, ?_⟩
  · intro z hz
    have hzU : x + (z - x) ∈ U := (hWsub hz).2
    rw [add_sub_cancel] at hzU
    exact hU0 hzU
  · intro j z hz
    exact (ht _ (t.equivFin.symm j).property (z - x) hz).comp_of_eq
      (analyticAt_id.sub analyticAt_const) rfl
  · intro z hz
    have hy := (hWsub hz).1.2 d
    have hgerm : adim2_germ (n + 1) C z =
        adim2_germ (n + 1) {w | x + w ∈ C} (z - x) := by
      unfold adim2_germ
      congr 1
      funext w
      change (z + w ∈ C) = (x + (z - x + w) ∈ C)
      rw [← add_assoc, add_sub_cancel]
    have hzC : z ∈ C ↔ z - x ∈ {w | x + w ∈ C} := by
      change z ∈ C ↔ x + (z - x) ∈ C
      rw [add_sub_cancel]
    rw [adim9_mem_componentDimensionPart_iff, hgerm, hzC, hy]
    constructor
    · rintro ⟨P, hP, hPd, hPz⟩ j
      exact (htz (z - x)).mpr ⟨P, Finset.mem_filter.mpr ⟨hP, hPd⟩, hPz⟩ _
        (t.equivFin.symm j).property
    · intro hj
      obtain ⟨P, hP, hPz⟩ := (htz (z - x)).mp fun h hh ↦ by
        simpa using hj (t.equivFin ⟨h, hh⟩)
      exact ⟨P, (Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2, hPz⟩

#print axioms adim9b_componentDimensionPart_equations_near_of_LP

set_option linter.unusedVariables false in
/-- Local analyticity of a component-dimension part, from local purity. -/
theorem adim9b_componentDimensionPart_locally_analytic_of_LP (n : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (hLP : ∀ (n e m : ℕ) (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
      (hdim : ringKrullDim (AnalyticGerm n ⧸ P) = (e : WithBot ℕ∞))
      (g : Fin m → AnalyticGerm n)
      (hgen : Ideal.span (Set.range g) = P)
      (f : Fin m → (Fin n → ℂ) → ℂ)
      (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin n → ℂ) ∈ U)
      (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
      (hrep : ∀ j, Germ.ofFun (f j) = (g j).val),
      ∃ W : Set (Fin n → ℂ), IsOpen W ∧ (0 : Fin n → ℂ) ∈ W ∧ W ⊆ U ∧
        ∀ y ∈ W, (∀ j, f j y = 0) →
          ∀ Q ∈ (adim2_ideal n
            (adim2_germ n {z | ∀ j, f j z = 0} y)).minimalPrimes,
            ringKrullDim (AnalyticGerm n ⧸ Q) = (e : WithBot ℕ∞))
    (d : ℕ) :
    ∀ x ∈ adim9_componentDimensionPart n C d,
      ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
        U ⊆ {z | z ≠ 0} ∧
        ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
          (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
          ∀ z ∈ U, (z ∈ adim9_componentDimensionPart n C d ↔ ∀ j, f j z = 0) :=
  fun x hx ↦ adim9b_componentDimensionPart_equations_near_of_LP n C hloc hLP d x hx.1

#print axioms adim9b_componentDimensionPart_locally_analytic_of_LP

set_option linter.unusedVariables false in
/-- A component-dimension part is closed in the punctured space, from local purity. -/
theorem adim9b_componentDimensionPart_closed_of_LP (n : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (hLP : ∀ (n e m : ℕ) (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
      (hdim : ringKrullDim (AnalyticGerm n ⧸ P) = (e : WithBot ℕ∞))
      (g : Fin m → AnalyticGerm n)
      (hgen : Ideal.span (Set.range g) = P)
      (f : Fin m → (Fin n → ℂ) → ℂ)
      (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin n → ℂ) ∈ U)
      (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
      (hrep : ∀ j, Germ.ofFun (f j) = (g j).val),
      ∃ W : Set (Fin n → ℂ), IsOpen W ∧ (0 : Fin n → ℂ) ∈ W ∧ W ⊆ U ∧
        ∀ y ∈ W, (∀ j, f j y = 0) →
          ∀ Q ∈ (adim2_ideal n
            (adim2_germ n {z | ∀ j, f j z = 0} y)).minimalPrimes,
            ringKrullDim (AnalyticGerm n ⧸ Q) = (e : WithBot ℕ∞))
    (d : ℕ) :
    IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} |
      z.val ∈ adim9_componentDimensionPart n C d} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  by_cases hzC : z.val ∈ C
  · obtain ⟨U, hU, hzU, -, m, f, hf, hiff⟩ :=
      adim9b_componentDimensionPart_equations_near_of_LP n C hloc hLP d z.val hzC
    have hnot : ¬ ∀ j, f j z.val = 0 := fun h ↦ hz ((hiff z.val hzU).mpr h)
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    refine ⟨Subtype.val ⁻¹' (U ∩ f j ⁻¹' {0}ᶜ), ?_, ?_, ⟨hzU, hj⟩⟩
    · rintro w ⟨hwU, hwj⟩ hw
      exact hwj ((hiff w.val hwU).mp hw j)
    · exact ((hf j).continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton).preimage
        continuous_subtype_val
  · exact ⟨{w | w.val ∉ C}, fun w hw hw' ↦ hw hw'.1, hclosed.isOpen_compl, hzC⟩

#print axioms adim9b_componentDimensionPart_closed_of_LP

set_option linter.unusedVariables false in
/-- Purity of a component-dimension part, from local purity. -/
theorem adim9b_componentDimensionPart_pure_of_LP (n : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (hLP : ∀ (n e m : ℕ) (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
      (hdim : ringKrullDim (AnalyticGerm n ⧸ P) = (e : WithBot ℕ∞))
      (g : Fin m → AnalyticGerm n)
      (hgen : Ideal.span (Set.range g) = P)
      (f : Fin m → (Fin n → ℂ) → ℂ)
      (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin n → ℂ) ∈ U)
      (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
      (hrep : ∀ j, Germ.ofFun (f j) = (g j).val),
      ∃ W : Set (Fin n → ℂ), IsOpen W ∧ (0 : Fin n → ℂ) ∈ W ∧ W ⊆ U ∧
        ∀ y ∈ W, (∀ j, f j y = 0) →
          ∀ Q ∈ (adim2_ideal n
            (adim2_germ n {z | ∀ j, f j z = 0} y)).minimalPrimes,
            ringKrullDim (AnalyticGerm n ⧸ Q) = (e : WithBot ℕ∞))
    (d : ℕ) :
    ∀ x ∈ adim9_componentDimensionPart n C d,
      ∀ P ∈ (adim2_ideal (n + 1)
        (adim2_germ (n + 1) (adim9_componentDimensionPart n C d) x)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (d : WithBot ℕ∞) := by
  classical
  intro x hx Q hQ
  obtain ⟨U, hU, hxU, -, m, f, hf, hC⟩ := hloc x hx.1
  let U' : Set (Fin (n + 1) → ℂ) := (fun z ↦ x + z) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_const.add continuous_id)
  have h0U' : (0 : Fin (n + 1) → ℂ) ∈ U' := by simpa [U'] using hxU
  obtain ⟨F, s, hFprime, hZideal, hev⟩ := adim9b_local_parts_of_LP n hLP {z | x + z ∈ C}
    U' hU' h0U' m (fun j z ↦ f j (x + z))
    (fun j z hz ↦ (hf j (x + z) hz).comp_of_eq (analyticAt_const.add analyticAt_id) rfl)
    (fun z hz ↦ hC (x + z) hz)
  let F' := F.filter fun P ↦ ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (d : WithBot ℕ∞)
  have hgerm : adim2_germ (n + 1) (adim9_componentDimensionPart n C d) x =
      F'.sup (fun P ↦ adim2_germ (n + 1) {z | ∀ h ∈ s P, h z = 0} 0) := by
    rw [adim9b_finset_sup_germ]
    apply Germ.coe_eq.mpr
    filter_upwards [hev] with w hw
    apply propext
    rw [zero_add]
    change x + w ∈ adim9_componentDimensionPart n C d ↔
      ∃ P ∈ F', ∀ h ∈ s P, h w = 0
    have hg : adim2_germ (n + 1) C (x + w) = adim2_germ (n + 1) {z | x + z ∈ C} w := by
      unfold adim2_germ
      congr 1
      funext v
      change ((x + w) + v ∈ C) = (x + (w + v) ∈ C)
      rw [add_assoc]
    rw [adim9_mem_componentDimensionPart_iff, hg]
    refine (hw.2 d).trans ?_
    constructor
    · rintro ⟨P, hP, hPd, hPz⟩
      exact ⟨P, Finset.mem_filter.mpr ⟨hP, hPd⟩, hPz⟩
    · rintro ⟨P, hP, hPz⟩
      exact ⟨P, (Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2, hPz⟩
  rw [hgerm, adim9b_ideal_finset_sup] at hQ
  obtain ⟨P, hP, hQP⟩ := adim9b_minimalPrime_of_finset_inf F' _ Q hQ
  obtain ⟨hPF, hPd⟩ := Finset.mem_filter.mp hP
  rw [hZideal P hPF] at hQP
  have hQeq : Q = P := (hQP.2 ⟨hFprime P hPF, le_rfl⟩ hQP.1.2).antisymm hQP.1.2
  rw [hQeq]
  exact hPd

#print axioms adim9b_componentDimensionPart_pure_of_LP

set_option linter.unusedVariables false in
/-- The conclusion of `adim9_cone_pure_cover_aux` from its premises and local purity:
the nonempty component-dimension parts, with dimensions shifted down by one. -/
theorem adim9b_cone_pure_cover_of_LP (n : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C) (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (hLP : ∀ (n e m : ℕ) (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
      (hdim : ringKrullDim (AnalyticGerm n ⧸ P) = (e : WithBot ℕ∞))
      (g : Fin m → AnalyticGerm n)
      (hgen : Ideal.span (Set.range g) = P)
      (f : Fin m → (Fin n → ℂ) → ℂ)
      (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin n → ℂ) ∈ U)
      (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
      (hrep : ∀ j, Germ.ofFun (f j) = (g j).val),
      ∃ W : Set (Fin n → ℂ), IsOpen W ∧ (0 : Fin n → ℂ) ∈ W ∧ W ⊆ U ∧
        ∀ y ∈ W, (∀ j, f j y = 0) →
          ∀ Q ∈ (adim2_ideal n
            (adim2_germ n {z | ∀ j, f j z = 0} y)).minimalPrimes,
            ringKrullDim (AnalyticGerm n ⧸ Q) = (e : WithBot ℕ∞)) :
    ∃ (k : ℕ) (Cι : Fin k → Set (Fin (n + 1) → ℂ)) (dι : Fin k → ℕ),
      insert 0 C = ⋃ i, insert 0 (Cι i) ∧
      ∀ i, Cι i ⊆ C ∧ dι i ≤ n ∧
        (0 : Fin (n + 1) → ℂ) ∉ Cι i ∧ (Cι i).Nonempty ∧
        IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ Cι i} ∧
        (∀ (t : ℂ), t ≠ 0 → ∀ z ∈ Cι i, t • z ∈ Cι i) ∧
        (∀ x ∈ Cι i, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
          U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
            (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
            ∀ z ∈ U, (z ∈ Cι i ↔ ∀ j, f j z = 0)) ∧
        ∀ x ∈ Cι i,
          ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) (Cι i) x)).minimalPrimes,
            ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = ((dι i + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  have hfin := adim9_nonempty_componentDimensionParts_finite n C hzero hclosed hscale hloc
  let D := hfin.toFinset
  have hcov := adim9b_componentDimensionParts_cover n C hzero hclosed hscale hloc
  refine ⟨D.card, fun i ↦ adim9_componentDimensionPart n C (D.equivFin.symm i).val,
    fun i ↦ (D.equivFin.symm i).val - 1, ?_, ?_⟩
  · ext z
    simp only [Set.mem_insert_iff, Set.mem_iUnion]
    constructor
    · rintro (rfl | hz)
      · obtain ⟨x, hx⟩ := hne
        rw [hcov] at hx
        obtain ⟨d, -, hd⟩ := mem_iUnion₂.mp hx
        have hdD : d ∈ D := hfin.mem_toFinset.mpr ⟨x, hd⟩
        exact ⟨D.equivFin ⟨d, hdD⟩, Or.inl rfl⟩
      · rw [hcov] at hz
        obtain ⟨d, -, hd⟩ := mem_iUnion₂.mp hz
        have hdD : d ∈ D := hfin.mem_toFinset.mpr ⟨z, hd⟩
        exact ⟨D.equivFin ⟨d, hdD⟩, Or.inr (by simpa using hd)⟩
    · rintro ⟨i, rfl | hz⟩
      · exact Or.inl rfl
      · exact Or.inr hz.1
  · intro i
    beta_reduce
    generalize D.equivFin.symm i = p
    obtain ⟨d, hdD⟩ := p
    have hne' : (adim9_componentDimensionPart n C d).Nonempty := hfin.mem_toFinset.mp hdD
    obtain ⟨hd1, hdn⟩ :=
      adim9_nonempty_componentDimensionPart_bounds n C hzero hclosed hscale hloc d hne'
    have hd' : d - 1 + 1 = d := by omega
    refine ⟨adim9_componentDimensionPart_subset n C d, show d - 1 ≤ n by omega,
      adim9_zero_not_mem_componentDimensionPart n C hzero d, hne',
      adim9b_componentDimensionPart_closed_of_LP n C hzero hclosed hscale hloc hLP d,
      fun t ht z hz ↦ adim9b_componentDimensionPart_scale n d C hscale t ht z hz,
      adim9b_componentDimensionPart_locally_analytic_of_LP n C hzero hclosed hscale hloc hLP d,
      ?_⟩
    change ∀ x ∈ adim9_componentDimensionPart n C d, ∀ P ∈ _, _ = ((d - 1 + 1 : ℕ) : WithBot ℕ∞)
    rw [hd']
    exact adim9b_componentDimensionPart_pure_of_LP n C hzero hclosed hscale hloc hLP d

#print axioms adim9b_cone_pure_cover_of_LP

/-- Each pure-dimensional part of a punctured homogeneous cone is again a
punctured homogeneous cone, and finitely many such parts cover the cone.
Source: Gunning--Rossi, III.C and III.D, decomposition of an analytic set into
irreducible components and its pure-dimensional parts; Chirka, Complex Analytic
Sets, §5.4, pure-dimensional parts; Griffiths--Harris, Chapter 1 §3, cones. -/
theorem adim9_cone_pure_cover_aux (n : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C) (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0)) :
    ∃ (k : ℕ) (Cι : Fin k → Set (Fin (n + 1) → ℂ)) (dι : Fin k → ℕ),
      insert 0 C = ⋃ i, insert 0 (Cι i) ∧
      ∀ i, Cι i ⊆ C ∧ dι i ≤ n ∧
        (0 : Fin (n + 1) → ℂ) ∉ Cι i ∧ (Cι i).Nonempty ∧
        IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ Cι i} ∧
        (∀ (t : ℂ), t ≠ 0 → ∀ z ∈ Cι i, t • z ∈ Cι i) ∧
        (∀ x ∈ Cι i, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
          U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
            (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
            ∀ z ∈ U, (z ∈ Cι i ↔ ∀ j, f j z = 0)) ∧
        ∀ x ∈ Cι i,
          ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) (Cι i) x)).minimalPrimes,
            ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = ((dι i + 1 : ℕ) : WithBot ℕ∞) := by
  exact adim9b_cone_pure_cover_of_LP n C hzero hne hclosed hscale hloc adim9b_local_purity

/-- Pullback of analytic germs along a linear map. -/
def adim9_pb {n d : ℕ}
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ)) : AnalyticGerm d →+* AnalyticGerm n := by
  have ht : Tendsto π (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, map_zero] using π.continuous.continuousAt (x := 0)
  let t : Germ (𝓝 (0 : Fin d → ℂ)) ℂ →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
    { toFun := fun g ↦ g.compTendsto π ht
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun g h ↦ Germ.inductionOn g fun _ ↦ Germ.inductionOn h fun _ ↦ rfl
      map_add' := fun g h ↦ Germ.inductionOn g fun _ ↦ Germ.inductionOn h fun _ ↦ rfl }
  refine
    { toFun := fun a ↦ ⟨t a.val, ?_⟩
      map_one' := Subtype.ext t.map_one
      map_zero' := Subtype.ext t.map_zero
      map_mul' := fun a b ↦ Subtype.ext (t.map_mul a.val b.val)
      map_add' := fun a b ↦ Subtype.ext (t.map_add a.val b.val) }
  obtain ⟨f, hf, hrep⟩ := a.property
  refine ⟨fun z ↦ f (π z), hf.comp_of_eq (π.analyticAt 0) (map_zero _), ?_⟩
  change _ = a.val.compTendsto π ht
  rw [← hrep]
  rfl

theorem adim9_pb_rep {n d : ℕ}
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (a : AnalyticGerm d) (f : (Fin d → ℂ) → ℂ) (hrep : Germ.ofFun f = a.val) :
    Germ.ofFun (fun z ↦ f (π z)) = (adim9_pb π a).val := by
  change _ = a.val.compTendsto π (by
    simpa only [ContinuousAt, map_zero] using π.continuous.continuousAt (x := 0))
  rw [← hrep]
  rfl

private theorem adim9_pb_pb {n m k : ℕ} (A : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ))
    (B : (Fin m → ℂ) →L[ℂ] (Fin k → ℂ)) (a : AnalyticGerm k) :
    adim9_pb A (adim9_pb B a) = adim9_pb (B.comp A) a := by
  obtain ⟨f, -, hrep⟩ := a.property
  apply Subtype.ext
  rw [← adim9_pb_rep A _ _ (adim9_pb_rep B a f hrep), ← adim9_pb_rep (B.comp A) a f hrep]
  rfl

private theorem adim9_pb_id {n : ℕ} (a : AnalyticGerm n) :
    adim9_pb (ContinuousLinearMap.id ℂ (Fin n → ℂ)) a = a := by
  obtain ⟨f, -, hrep⟩ := a.property
  apply Subtype.ext
  rw [← adim9_pb_rep _ a f hrep, ← hrep]
  rfl

private theorem adim9_value_ofFun {n : ℕ} (a : AnalyticGerm n) (f : (Fin n → ℂ) → ℂ)
    (hrep : Germ.ofFun f = a.val) : analyticGermValue n a = f 0 := by
  change a.val.value = f 0
  rw [← hrep]
  exact Filter.Germ.value_ofFun f 0

private theorem adim9_pb_value {n d : ℕ} (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (a : AnalyticGerm d) : analyticGermValue n (adim9_pb π a) = analyticGermValue d a := by
  obtain ⟨f, -, hrep⟩ := a.property
  rw [adim9_value_ofFun _ _ (adim9_pb_rep π a f hrep), adim9_value_ofFun a f hrep, map_zero]

/-- The coordinate germ `w ↦ w i`. -/
private def adim9_coord (d : ℕ) (i : Fin d) : AnalyticGerm d :=
  ⟨Germ.ofFun (fun w ↦ w i), fun w ↦ w i,
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i).analyticAt 0, rfl⟩

/-- Every prime containing the ideal and the coordinates of `L` contains the maximal ideal. -/
private def adim9_Primary {N d : ℕ} (P : Ideal (AnalyticGerm N))
    (L : (Fin N → ℂ) →L[ℂ] (Fin d → ℂ)) : Prop :=
  ∀ q : Ideal (AnalyticGerm N), q.IsPrime → P ≤ q →
    (∀ i, adim9_pb L (adim9_coord d i) ∈ q) → analyticGermMaximalIdeal N ≤ q

private theorem adim9_finite_of_injective {N d : ℕ} (P : Ideal (AnalyticGerm N))
    (L : (Fin N → ℂ) →L[ℂ] (Fin d → ℂ)) (hL : LinearMap.ker (L : (Fin N → ℂ) →ₗ[ℂ] (Fin d → ℂ)) = ⊥) :
    ((Ideal.Quotient.mk P).comp (adim9_pb L)).Finite := by
  obtain ⟨M, hM⟩ := LinearMap.exists_leftInverse_of_injective
    (L : (Fin N → ℂ) →ₗ[ℂ] (Fin d → ℂ)) hL
  let M' : (Fin d → ℂ) →L[ℂ] (Fin N → ℂ) := LinearMap.toContinuousLinearMap M
  have hML : M'.comp L = ContinuousLinearMap.id ℂ _ := by
    ext1 z
    exact LinearMap.congr_fun hM z
  apply RingHom.Finite.of_surjective
  intro b
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨adim9_pb M' b, ?_⟩
  simp only [RingHom.comp_apply, adim9_pb_pb, hML, adim9_pb_id]


private def adim9_drop (N : ℕ) : (Fin (N + 1) → ℂ) →L[ℂ] (Fin N → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.castSucc

private def adim9_axis (N : ℕ) : (Fin 1 → ℂ) →L[ℂ] (Fin (N + 1) → ℂ) :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).smulRight
    (Pi.single (Fin.last N) 1)

private theorem adim9_pb_drop_eq (N : ℕ)
    (ι : Polynomial (AnalyticGerm N) →+* AnalyticGerm (N + 1))
    (hι : IsWeierstrassEmbedding ι) (a : AnalyticGerm N) :
    ι (Polynomial.C a) = adim9_pb (adim9_drop N) a := by
  obtain ⟨f, -, hfa, hfι⟩ := hι.2.1 a
  apply Subtype.ext
  rw [← hfι, ← adim9_pb_rep _ a f hfa]
  rfl

/-- A prime ideal which is primary together with a map killing the last axis contains
an element regular in the last variable. -/
private theorem adim9_regular_of_primary {N d : ℕ} (J : Ideal (AnalyticGerm (N + 1)))
    (K : (Fin (N + 1) → ℂ) →L[ℂ] (Fin d → ℂ)) (hK : K (Pi.single (Fin.last N) 1) = 0)
    (hJ : adim9_Primary J K) : ∃ g ∈ J, IsRegularInLast g := by
  have : NoZeroDivisors (AnalyticGerm 1) := analyticGerm_noZeroDivisors_succ (n := 0)
  have : IsDomain (AnalyticGerm 1) := NoZeroDivisors.to_isDomain _
  by_contra hcon
  push Not at hcon
  set q := RingHom.ker (adim9_pb (adim9_axis N))
  have hq : q.IsPrime := RingHom.ker_isPrime _
  have haxis : ∀ (f : (Fin (N + 1) → ℂ) → ℂ) (t : Fin 1 → ℂ),
      f (adim9_axis N t) = f (Pi.single (Fin.last N) (t 0)) := by
    intro f t
    congr 1
    simp [adim9_axis, ← Pi.single_smul]
  have hJq : J ≤ q := by
    intro g hg
    obtain ⟨f, hf, hrep⟩ := g.property
    have hord : analyticOrderAt (fun w : ℂ ↦ f (Pi.single (Fin.last N) w)) 0 = ⊤ := by
      by_contra h
      exact hcon g hg ⟨f, hf, hrep, h⟩
    rw [analyticOrderAt_eq_top] at hord
    change adim9_pb (adim9_axis N) g = 0
    apply Subtype.ext
    rw [← adim9_pb_rep _ g f hrep]
    change (Germ.ofFun _ : Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ) = Germ.ofFun (fun _ ↦ 0)
    rw [Germ.coe_eq]
    have ht : Tendsto (fun t : Fin 1 → ℂ ↦ t 0) (𝓝 0) (𝓝 0) :=
      (continuous_apply 0).tendsto' _ _ rfl
    filter_upwards [ht.eventually hord] with t ht
    rw [haxis f t]
    exact ht
  have hℓ : ∀ i, adim9_pb K (adim9_coord d i) ∈ q := by
    intro i
    change adim9_pb (adim9_axis N) _ = 0
    rw [adim9_pb_pb]
    have h0 : K.comp (adim9_axis N) = 0 := by
      ext1 t
      simp [adim9_axis, hK]
    rw [h0]
    apply Subtype.ext
    rw [← adim9_pb_rep _ _ _ rfl]
    change (Germ.ofFun _ : Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ) = Germ.ofFun (fun _ ↦ 0)
    simp
  have hm := hJ q hq hJq hℓ
  have hlast : adim9_coord (N + 1) (Fin.last N) ∈ analyticGermMaximalIdeal N.succ := by
    change analyticGermValue _ _ = 0
    rw [adim9_value_ofFun _ _ rfl]
    rfl
  have h := hm hlast
  change adim9_pb (adim9_axis N) _ = 0 at h
  have h' := congrArg Subtype.val h
  rw [← adim9_pb_rep _ _ _ rfl] at h'
  change (Germ.ofFun _ : Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ) = Germ.ofFun (fun _ ↦ 0) at h'
  rw [Germ.coe_eq] at h'
  have hc : Tendsto (fun s : ℂ ↦ (fun _ : Fin 1 ↦ s)) (𝓝[≠] 0) (𝓝 0) :=
    (continuous_pi fun _ ↦ continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((hc.eventually h').and self_mem_nhdsWithin).exists
  change adim9_axis N (fun _ ↦ s) (Fin.last N) = 0 at hs
  simp only [adim9_axis, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hs
  exact hs0 hs


private def adim9_incl (N : ℕ) : (Fin N → ℂ) →L[ℂ] (Fin (N + 1) → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ Fin.lastCases 0 (fun j ↦ ContinuousLinearMap.proj j) i

private theorem adim9_factor_drop {N d : ℕ} (K : (Fin (N + 1) → ℂ) →L[ℂ] (Fin d → ℂ))
    (hK : K (Pi.single (Fin.last N) 1) = 0) :
    K = (K.comp (adim9_incl N)).comp (adim9_drop N) := by
  ext1 z
  have hz : z = adim9_incl N (adim9_drop N z) + z (Fin.last N) • Pi.single (Fin.last N) 1 := by
    funext i
    induction i using Fin.lastCases <;> simp [adim9_incl, adim9_drop]
  conv_lhs => rw [hz]
  simp [hK]

/-- Pullback along an invertible linear change of coordinates. -/
private def adim9_pbEquiv {n : ℕ} (T : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) :
    AnalyticGerm n ≃+* AnalyticGerm n :=
  RingEquiv.ofRingHom (adim9_pb (T : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
    (adim9_pb (T.symm : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
    (RingHom.ext fun a ↦ by simp [adim9_pb_pb, adim9_pb_id])
    (RingHom.ext fun a ↦ by simp [adim9_pb_pb, adim9_pb_id])

/-- Finite parameters along a linear map whose coordinates, together with a prime,
cut out only the closed point. -/
private theorem adim9_finite_of_primary (d : ℕ) : ∀ (N : ℕ) (P : Ideal (AnalyticGerm N)),
    P.IsPrime → ∀ (L : (Fin N → ℂ) →L[ℂ] (Fin d → ℂ)), adim9_Primary P L →
      ((Ideal.Quotient.mk P).comp (adim9_pb L)).Finite := by
  intro N
  induction N with
  | zero =>
    intro P _ L _
    exact adim9_finite_of_injective P L (Submodule.eq_bot_of_subsingleton)
  | succ N ih =>
    intro P hP L hPL
    by_cases hker : LinearMap.ker (L : (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ)) = ⊥
    · exact adim9_finite_of_injective P L hker
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hs0 : (Pi.single (Fin.last N) 1 : Fin (N + 1) → ℂ) ≠ 0 := by
      simp
    obtain ⟨T, hT⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℂ) hs0 hv0
    set K := L.comp (T : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N + 1) → ℂ)) with hKdef
    have hK : K (Pi.single (Fin.last N) 1) = 0 := by
      simp only [K, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hT]
      exact hv
    set e := adim9_pbEquiv T
    have he : ∀ a, e a = adim9_pb (T : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N + 1) → ℂ)) a :=
      fun _ ↦ rfl
    set J := P.map (e : AnalyticGerm (N + 1) →+* AnalyticGerm (N + 1))
    have hJ : J.IsPrime := Ideal.map_isPrime_of_equiv e
    have hJK : adim9_Primary J K := by
      intro q hq hJq hℓ
      have hq' : (q.comap (e : AnalyticGerm (N + 1) →+* AnalyticGerm (N + 1))).IsPrime :=
        Ideal.comap_isPrime _ _
      have hPq : P ≤ q.comap (e : AnalyticGerm (N + 1) →+* AnalyticGerm (N + 1)) :=
        Ideal.map_le_iff_le_comap.mp hJq
      have hℓ' : ∀ i, adim9_pb L (adim9_coord d i) ∈
          q.comap (e : AnalyticGerm (N + 1) →+* AnalyticGerm (N + 1)) := by
        intro i
        change e (adim9_pb L _) ∈ q
        rw [he, adim9_pb_pb]
        exact hℓ i
      have hm := hPL _ hq' hPq hℓ'
      intro x hx
      have hx' : e.symm x ∈ analyticGermMaximalIdeal (N + 1) := by
        change analyticGermValue _ (adim9_pb _ x) = 0
        rw [adim9_pb_value]
        exact hx
      have := hm hx'
      change e (e.symm x) ∈ q at this
      simpa using this
    obtain ⟨g, hgJ, hreg⟩ := adim9_regular_of_primary J K hK hJK
    have hgu : ¬ IsUnit g := fun h ↦ hJ.ne_top (Ideal.eq_top_of_isUnit_mem _ hgJ h)
    obtain ⟨ι, W, hι, hW, hassoc⟩ := spec_preparation_transfer hreg hgu
    have hιW : ι W ∈ J := by
      obtain ⟨c, hc⟩ := hassoc.dvd
      rw [hc]
      exact J.mul_mem_right c hgJ
    set Q := J.comap (ι.comp Polynomial.C)
    have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
    have hqf := adim4_contraction_finite N ι hι W hW J hιW
    set K' := K.comp (adim9_incl N)
    have hfac : K = K'.comp (adim9_drop N) := adim9_factor_drop K hK
    have hdrop := adim9_pb_drop_eq N ι hι
    have hφ : (Ideal.Quotient.mk J).comp (ι.comp Polynomial.C) =
        (Ideal.quotientMap J (ι.comp Polynomial.C) le_rfl).comp (Ideal.Quotient.mk Q) :=
      RingHom.ext fun a ↦ rfl
    have hφf : ((Ideal.Quotient.mk J).comp (ι.comp Polynomial.C)).Finite := by
      rw [hφ]
      exact hqf.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)
    have hQK' : adim9_Primary Q K' := by
      intro q' hq' hQq' hℓ'
      let := ((Ideal.Quotient.mk J).comp (ι.comp Polynomial.C)).toAlgebra
      have : Algebra.IsIntegral (AnalyticGerm N) (AnalyticGerm (N + 1) ⧸ J) :=
        ⟨hφf.to_isIntegral⟩
      obtain ⟨Qb, -, hQb, hQbu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q'
        (⊥ : Ideal (AnalyticGerm (N + 1) ⧸ J)) (by
          intro x hx
          apply hQq'
          change (Ideal.Quotient.mk J) (ι (Polynomial.C x)) ∈ (⊥ : Ideal _) at hx
          rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx
          exact hx)
      set q := Qb.comap (Ideal.Quotient.mk J)
      have hqp : q.IsPrime := Ideal.comap_isPrime _ _
      have hJq : J ≤ q := fun x hx ↦ by
        change Ideal.Quotient.mk J x ∈ Qb
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact Qb.zero_mem
      have hcomap : ∀ x, ι (Polynomial.C x) ∈ q ↔ x ∈ q' := by
        intro x
        rw [← hQbu]
        rfl
      have hℓK : ∀ i, adim9_pb K (adim9_coord d i) ∈ q := by
        intro i
        rw [hfac, ← adim9_pb_pb, ← hdrop]
        exact (hcomap _).mpr (hℓ' i)
      have hm := hJK q hqp hJq hℓK
      intro x hx
      apply (hcomap x).mp
      apply hm
      rw [hdrop]
      change analyticGermValue _ _ = 0
      rw [adim9_pb_value]
      exact hx
    have hfin' := ih Q hQ K' hQK'
    have hKfin : ((Ideal.Quotient.mk J).comp (adim9_pb K)).Finite := by
      have hcomp : (Ideal.Quotient.mk J).comp (adim9_pb K) =
          (Ideal.quotientMap J (ι.comp Polynomial.C) le_rfl).comp
            ((Ideal.Quotient.mk Q).comp (adim9_pb K')) := by
        refine RingHom.ext fun a ↦ ?_
        simp only [RingHom.comp_apply]
        rw [hfac, ← adim9_pb_pb, ← hdrop]
        rfl
      rw [hcomp]
      exact hqf.comp hfin'
    let E : (AnalyticGerm (N + 1) ⧸ P) ≃+* (AnalyticGerm (N + 1) ⧸ J) :=
      Ideal.quotientEquiv P J e rfl
    have hPE : (Ideal.Quotient.mk P).comp (adim9_pb L) =
        E.symm.toRingHom.comp ((Ideal.Quotient.mk J).comp (adim9_pb K)) := by
      refine RingHom.ext fun a ↦ ?_
      apply E.injective
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply, E, Ideal.quotientEquiv_apply, RingHom.toFun_eq_coe,
        Ideal.quotientMap_mk]
      rw [hKdef, ← adim9_pb_pb]
      rfl
    rw [hPE]
    exact (RingHom.Finite.of_surjective _ E.symm.surjective).comp hKfin

/-- A finite injective ring map preserves Krull dimension. -/
private theorem adim9_param_krullDim_eq {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Finite)
    (hinj : Function.Injective f) : ringKrullDim R = ringKrullDim S := by
  let : Algebra R S := f.toAlgebra
  have hint : Algebra.IsIntegral R S := ⟨hf.to_isIntegral⟩
  apply le_antisymm
  · rw [ringKrullDim, Order.krullDim]
    apply iSup_le
    intro l
    obtain ⟨Q, -, hQ, hQo⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal
      (⊥ : Ideal S) (by
        change RingHom.ker f ≤ l.head.asIdeal
        rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
        exact bot_le)
    have : Q.LiesOver l.head.asIdeal := ⟨hQo.symm⟩
    obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) fun I J hIJ ↦ by
      change Ideal.under R I.asIdeal < Ideal.under R J.asIdeal
      exact Ideal.IsIntegral.under_lt_under hIJ

/-- Finite parameters into a domain of the parameter dimension are injective. -/
private theorem adim9_param_injective (d : ℕ) {B : Type*} [CommRing B] [IsDomain B]
    (θ : AnalyticGerm (d + 1) →+* B) (hθ : θ.Finite)
    (hdim : ringKrullDim B = ((d + 1 : ℕ) : WithBot ℕ∞)) : Function.Injective θ := by
  let : NoZeroDivisors (AnalyticGerm (d + 1)) := analyticGerm_noZeroDivisors_succ
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have hfin : (RingHom.kerLift θ).Finite :=
    RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (RingHom.ker θ)) hθ
  have heq := adim9_param_krullDim_eq _ hfin (RingHom.kerLift_injective θ)
  have hle := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (RingHom.ker θ))
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_of_ne_zero ha0)
    (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  rw [heq, hdim, adim6_parameter_dimension] at hle
  have : (((d + 1 : ℕ) : ℕ∞) + 1 : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : ℕ∞) := hle
  norm_cast at this
  simp at this

/-- Finitely many elements of an ideal with analytic representatives extend to a generating
family with representatives analytic on one open neighbourhood inside a given one. -/
private theorem adim9_generators_extending (N k : ℕ) (q : Ideal (AnalyticGerm N))
    (h : Fin k → AnalyticGerm N) (hh : ∀ j, h j ∈ q) (F : Fin k → (Fin N → ℂ) → ℂ)
    (hFa : ∀ j, AnalyticAt ℂ (F j) 0) (hrep : ∀ j, Germ.ofFun (F j) = (h j).val)
    (O : Set (Fin N → ℂ)) (hO : O ∈ 𝓝 0) :
    ∃ (m : ℕ) (g : Fin (k + m) → AnalyticGerm N) (G : Fin (k + m) → (Fin N → ℂ) → ℂ)
      (U : Set (Fin N → ℂ)), Ideal.span (Set.range g) = q ∧
      (∀ j, Germ.ofFun (G j) = (g j).val) ∧ IsOpen U ∧ (0 : Fin N → ℂ) ∈ U ∧ U ⊆ O ∧
      (∀ j, AnalyticOnNhd ℂ (G j) U) ∧ ∀ j, G (Fin.castAdd m j) = F j := by
  have hfg : q.FG := (isNoetherianRing_iff_ideal_fg _).mp (adim_noetherian N) q
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  let g : Fin (k + m) → AnalyticGerm N := Fin.append h s
  have hgen : Ideal.span (Set.range g) = q := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      induction j using Fin.addCases with
      | left j => simpa [g] using hh j
      | right j =>
        simp only [g, Fin.append_right]
        rw [← hs]
        exact Submodule.subset_span ⟨j, rfl⟩
    · rw [← hs]
      apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨Fin.natAdd k j, by simp [g]⟩
  choose S hSa hSrep using fun j ↦ (s j).property
  let G : Fin (k + m) → (Fin N → ℂ) → ℂ := Fin.append F S
  have hGa : ∀ j, AnalyticAt ℂ (G j) 0 := by
    intro j
    induction j using Fin.addCases with
    | left j => simpa [G] using hFa j
    | right j => simpa [G] using hSa j
  have hGrep : ∀ j, Germ.ofFun (G j) = (g j).val := by
    intro j
    induction j using Fin.addCases with
    | left j => simpa [G, g] using hrep j
    | right j => simpa [G, g] using hSrep j
  have hev : ∀ᶠ z in 𝓝 (0 : Fin N → ℂ), z ∈ O ∧ ∀ j, AnalyticAt ℂ (G j) z :=
    (Filter.eventually_mem_set.mpr hO).and
      (Filter.eventually_all.mpr fun j ↦ (hGa j).eventually_analyticAt)
  obtain ⟨U, hUsub, hU, hU0⟩ := mem_nhds_iff.mp hev
  exact ⟨m, g, G, U, hgen, hGrep, hU, hU0, fun z hz ↦ (hUsub hz).1,
    fun j z hz ↦ (hUsub hz).2 j, fun j ↦ by simp [G]⟩

/-- A prime germ ideal other than the maximal ideal has common zeros of any finitely
many of its elements at nonzero points arbitrarily close to the origin. -/
private theorem adim9_prime_points (N : ℕ) (q : Ideal (AnalyticGerm N)) (hq : q.IsPrime)
    (hqm : ¬ analyticGermMaximalIdeal N ≤ q) (k : ℕ) (h : Fin k → AnalyticGerm N)
    (hh : ∀ j, h j ∈ q) (F : Fin k → (Fin N → ℂ) → ℂ) (hFa : ∀ j, AnalyticAt ℂ (F j) 0)
    (hrep : ∀ j, Germ.ofFun (F j) = (h j).val) (O : Set (Fin N → ℂ)) (hO : O ∈ 𝓝 0) :
    ∃ z ∈ O, z ≠ 0 ∧ ∀ j, F j z = 0 := by
  have hqle : q ≤ analyticGermMaximalIdeal N := by
    intro x hx
    by_contra hx'
    have hu : IsUnit x := by
      rw [analyticGerm_isUnit_iff]
      exact hx'
    exact hq.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)
  have hmmax : (analyticGermMaximalIdeal N).IsMaximal := by
    apply RingHom.ker_isMaximal_of_surjective
    intro c
    exact ⟨⟨Filter.Germ.ofFun (fun _ ↦ c), fun _ ↦ c, analyticAt_const, rfl⟩, rfl⟩
  have hdimq : ¬ ringKrullDim (AnalyticGerm N ⧸ q) ≤ 0 := by
    intro hle
    have : Ring.KrullDimLE 0 (AnalyticGerm N ⧸ q) :=
      (Ring.krullDimLE_iff).mpr (by exact_mod_cast hle)
    have hfield : IsField (AnalyticGerm N ⧸ q) := Ring.KrullDimLE.isField_of_isDomain
    have hqmax : q.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient q).mpr hfield
    exact hqm (hqmax.eq_of_le hmmax.ne_top hqle).symm.le
  obtain ⟨d, π, θ, -, hfin, hinj, hcomp, hdim⟩ := adim5_finite_parameters N q hq
  rw [adim6_parameter_dimension] at hdim
  have hd : d ≠ 0 := by
    rintro rfl
    rw [← hdim] at hdimq
    exact hdimq (by simp)
  obtain ⟨m, g, G, U, hgen, hGrep, hU, hU0, hUO, hGU, hGF⟩ :=
    adim9_generators_extending N k q h hh F hFa hrep O hO
  obtain ⟨W, V, hW, hW0, hWU, hV, hV0, p, hp, -, -, hsurj, -⟩ :=
    adim7_surjective_projection N d (k + m) q hq π θ hfin hinj hcomp g hgen G U hU hU0
      hGU hGrep
  have : Nontrivial (Fin d → ℂ) := by
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    infer_instance
  have hVn : V ∈ 𝓝[≠] (0 : Fin d → ℂ) := nhdsWithin_le_nhds (hV.mem_nhds hV0)
  have hmem : V ∩ {0}ᶜ ∈ 𝓝[≠] (0 : Fin d → ℂ) := Filter.inter_mem hVn self_mem_nhdsWithin
  obtain ⟨w, hwV, hw0⟩ := Filter.nonempty_of_mem hmem
  obtain ⟨z, hz⟩ := hsurj ⟨w, hwV⟩
  have hzw : π z.val = w := by rw [← hp z, hz]
  refine ⟨z.val, hUO (hWU z.2.1), fun h0 ↦ hw0 ?_, fun j ↦ ?_⟩
  · rw [← hzw, h0, map_zero]
    rfl
  · rw [← hGF j]
    exact z.2.2 (Fin.castAdd m j)


private theorem adim9_maximalIdeal_isMaximal (N : ℕ) :
    (analyticGermMaximalIdeal N).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨⟨Filter.Germ.ofFun (fun _ ↦ c), fun _ ↦ c, analyticAt_const, rfl⟩, rfl⟩

namespace AnalyticGermRSAssemblyProofsPart4Part1

/-- At a point of an analytic set isolated in its fibre, a linear map gives finite
parameters on some minimal prime of the germ. -/
theorem adim9_local_finite (n d : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (x : Fin (n + 1) → ℂ) (hx : x ∈ C) (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (hxU : x ∈ U) (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U) (hUC : ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hiso : ∀ᶠ y in 𝓝 x, y ∈ C → L y = L x → y = x) :
    ∃ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
      ((Ideal.Quotient.mk P).comp (adim9_pb L)).Finite := by
  have hT : Tendsto (fun z : Fin (n + 1) → ℂ ↦ x + z) (𝓝 0) (𝓝 x) :=
    (continuous_const.add continuous_id).tendsto' 0 x (add_zero x)
  let F : Fin m → (Fin (n + 1) → ℂ) → ℂ := fun j z ↦ f j (x + z)
  have hFa : ∀ j, AnalyticAt ℂ (F j) 0 := fun j ↦
    (hf j x hxU).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  let hg : Fin m → AnalyticGerm (n + 1) := fun j ↦ ⟨Germ.ofFun (F j), F j, hFa j, rfl⟩
  set I := adim2_ideal (n + 1) (adim2_germ (n + 1) C x)
  have hI : ∀ j, hg j ∈ I := by
    intro j
    change ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), (x + z ∈ C) → F j z = 0
    filter_upwards [hT.eventually (hU.mem_nhds hxU)] with z hz hzC
    exact (hUC _ hz).mp hzC j
  have hIm : I ≤ analyticGermMaximalIdeal (n + 1) := by
    intro g hgI
    obtain ⟨r, -, hrep⟩ := g.property
    have h' : adim2_germ (n + 1) C x ≤ adim2_zero (n + 1) g := hgI
    rw [adim2_zero, ← hrep] at h'
    change ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), (x + z ∈ C) → r z = 0 at h'
    change analyticGermValue _ g = 0
    rw [adim9_value_ofFun g r hrep]
    exact h'.self_of_nhds (by simpa using hx)
  have : (analyticGermMaximalIdeal (n + 1)).IsPrime :=
    (adim9_maximalIdeal_isMaximal (n + 1)).isPrime
  obtain ⟨P, hPmin, -⟩ := Ideal.exists_minimalPrimes_le hIm
  have hPprime : P.IsPrime := hPmin.1.1
  have hIP : I ≤ P := hPmin.1.2
  have hprim : adim9_Primary P L := by
    intro q hq hPq hℓ
    by_contra hqm
    let hfam : Fin (m + (d + 1)) → AnalyticGerm (n + 1) :=
      Fin.append hg (fun i ↦ adim9_pb L (adim9_coord (d + 1) i))
    let Ffam : Fin (m + (d + 1)) → (Fin (n + 1) → ℂ) → ℂ :=
      Fin.append F (fun i z ↦ L z i)
    have hfamq : ∀ j, hfam j ∈ q := by
      intro j
      induction j using Fin.addCases with
      | left j => simpa [hfam] using hPq (hIP (hI j))
      | right j => simpa [hfam] using hℓ j
    have hFfam : ∀ j, AnalyticAt ℂ (Ffam j) 0 := by
      intro j
      induction j using Fin.addCases with
      | left j => simpa [Ffam] using hFa j
      | right j =>
        simp only [Ffam, Fin.append_right]
        exact ((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin (d + 1) ↦ ℂ) j).comp L).analyticAt 0
    have hrepfam : ∀ j, Germ.ofFun (Ffam j) = (hfam j).val := by
      intro j
      induction j using Fin.addCases with
      | left j => simp [Ffam, hfam, hg]
      | right j =>
        simpa [Ffam, hfam] using adim9_pb_rep L (adim9_coord (d + 1) j) (fun w ↦ w j) rfl
    obtain ⟨z, hzO, hz0, hzF⟩ := adim9_prime_points (n + 1) q hq hqm _ hfam hfamq Ffam
      hFfam hrepfam {z | x + z ∈ U ∧ (x + z ∈ C → L (x + z) = L x → x + z = x)}
      (hT.eventually ((hU.eventually_mem hxU).and hiso))
    have hzC : x + z ∈ C := (hUC _ hzO.1).mpr fun j ↦ by
      simpa [Ffam, F] using hzF (Fin.castAdd _ j)
    have hLz : L z = 0 := funext fun i ↦ by simpa [Ffam] using hzF (Fin.natAdd _ i)
    have := hzO.2 hzC (by rw [map_add, hLz, add_zero])
    exact hz0 (by simpa using this)
  exact ⟨P, hPmin, adim9_finite_of_primary (d + 1) (n + 1) P hPprime L hprim⟩

end AnalyticGermRSAssemblyProofsPart4Part1

/-- At a point of an analytic set isolated in its fibre, a linear map gives finite
parameters on every minimal prime of the germ. -/
theorem adim9_local_finite_all (n d : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (x : Fin (n + 1) → ℂ) (_hx : x ∈ C) (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (hxU : x ∈ U) (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U) (hUC : ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hiso : ∀ᶠ y in 𝓝 x, y ∈ C → L y = L x → y = x) :
    ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
      ((Ideal.Quotient.mk P).comp (adim9_pb L)).Finite := by
  have hT : Tendsto (fun z : Fin (n + 1) → ℂ ↦ x + z) (𝓝 0) (𝓝 x) :=
    (continuous_const.add continuous_id).tendsto' 0 x (add_zero x)
  let F : Fin m → (Fin (n + 1) → ℂ) → ℂ := fun j z ↦ f j (x + z)
  have hFa : ∀ j, AnalyticAt ℂ (F j) 0 := fun j ↦
    (hf j x hxU).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  let hg : Fin m → AnalyticGerm (n + 1) := fun j ↦ ⟨Germ.ofFun (F j), F j, hFa j, rfl⟩
  set I := adim2_ideal (n + 1) (adim2_germ (n + 1) C x)
  have hI : ∀ j, hg j ∈ I := by
    intro j
    change ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), (x + z ∈ C) → F j z = 0
    filter_upwards [hT.eventually (hU.mem_nhds hxU)] with z hz hzC
    exact (hUC _ hz).mp hzC j
  intro P hPmin
  have hPprime : P.IsPrime := hPmin.1.1
  have hIP : I ≤ P := hPmin.1.2
  have hprim : adim9_Primary P L := by
    intro q hq hPq hℓ
    by_contra hqm
    let hfam : Fin (m + (d + 1)) → AnalyticGerm (n + 1) :=
      Fin.append hg (fun i ↦ adim9_pb L (adim9_coord (d + 1) i))
    let Ffam : Fin (m + (d + 1)) → (Fin (n + 1) → ℂ) → ℂ :=
      Fin.append F (fun i z ↦ L z i)
    have hfamq : ∀ j, hfam j ∈ q := by
      intro j
      induction j using Fin.addCases with
      | left j => simpa [hfam] using hPq (hIP (hI j))
      | right j => simpa [hfam] using hℓ j
    have hFfam : ∀ j, AnalyticAt ℂ (Ffam j) 0 := by
      intro j
      induction j using Fin.addCases with
      | left j => simpa [Ffam] using hFa j
      | right j =>
        simp only [Ffam, Fin.append_right]
        exact ((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin (d + 1) ↦ ℂ) j).comp L).analyticAt 0
    have hrepfam : ∀ j, Germ.ofFun (Ffam j) = (hfam j).val := by
      intro j
      induction j using Fin.addCases with
      | left j => simp [Ffam, hfam, hg]
      | right j =>
        simpa [Ffam, hfam] using adim9_pb_rep L (adim9_coord (d + 1) j) (fun w ↦ w j) rfl
    obtain ⟨z, hzO, hz0, hzF⟩ := adim9_prime_points (n + 1) q hq hqm _ hfam hfamq Ffam
      hFfam hrepfam {z | x + z ∈ U ∧ (x + z ∈ C → L (x + z) = L x → x + z = x)}
      (hT.eventually ((hU.eventually_mem hxU).and hiso))
    have hzC : x + z ∈ C := (hUC _ hzO.1).mpr fun j ↦ by
      simpa [Ffam, F] using hzF (Fin.castAdd _ j)
    have hLz : L z = 0 := funext fun i ↦ by simpa [Ffam] using hzF (Fin.natAdd _ i)
    have := hzO.2 hzC (by rw [map_add, hLz, add_zero])
    exact hz0 (by simpa using this)
  exact adim9_finite_of_primary (d + 1) (n + 1) P hPprime L hprim

/-- At a point of a pure analytic set isolated in its fibre, a linear map onto the
dimension of the set gives finite injective parameters on every minimal prime of the
germ and maps the set onto a neighbourhood of the image point. -/
theorem adim9_local_onto (n d : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (x : Fin (n + 1) → ℂ) (hx : x ∈ C) (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (hxU : x ∈ U) (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U) (hUC : ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (hpure : ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
      ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = ((d + 1 : ℕ) : WithBot ℕ∞))
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hiso : ∀ᶠ y in 𝓝 x, y ∈ C → L y = L x → y = x) :
    ∀ᶠ w in 𝓝 (L x), ∃ y ∈ C, L y = w := by
  have hT : Tendsto (fun z : Fin (n + 1) → ℂ ↦ x + z) (𝓝 0) (𝓝 x) :=
    (continuous_const.add continuous_id).tendsto' 0 x (add_zero x)
  let F : Fin m → (Fin (n + 1) → ℂ) → ℂ := fun j z ↦ f j (x + z)
  have hFa : ∀ j, AnalyticAt ℂ (F j) 0 := fun j ↦
    (hf j x hxU).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  let hg : Fin m → AnalyticGerm (n + 1) := fun j ↦ ⟨Germ.ofFun (F j), F j, hFa j, rfl⟩
  set I := adim2_ideal (n + 1) (adim2_germ (n + 1) C x)
  have hI : ∀ j, hg j ∈ I := by
    intro j
    change ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), (x + z ∈ C) → F j z = 0
    filter_upwards [hT.eventually (hU.mem_nhds hxU)] with z hz hzC
    exact (hUC _ hz).mp hzC j
  obtain ⟨P, hPmin, hfin⟩ := AnalyticGermRSAssemblyProofsPart4Part1.adim9_local_finite n d C x hx U hU hxU m f hf hUC L hiso
  have hPprime : P.IsPrime := hPmin.1.1
  have hIP : I ≤ P := hPmin.1.2
  have hdim := hpure P hPmin
  set θ := (Ideal.Quotient.mk P).comp (adim9_pb L)
  have hinj : Function.Injective θ := adim9_param_injective d θ hfin hdim
  have hcomp : ∀ (a : AnalyticGerm (d + 1)) (h : (Fin (d + 1) → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm (n + 1),
      Germ.ofFun (fun z ↦ h (L z)) = b.val → θ a = Ideal.Quotient.mk P b := by
    intro a h _ ha b hb
    change Ideal.Quotient.mk P (adim9_pb L a) = Ideal.Quotient.mk P b
    rw [show adim9_pb L a = b from Subtype.ext ((adim9_pb_rep L a h ha).symm.trans hb)]
  obtain ⟨mm, g, G, U', hgen, hGrep, hU', hU'0, hU'O, hGU, hGF⟩ :=
    adim9_generators_extending (n + 1) m P hg (fun j ↦ hIP (hI j)) F hFa (fun j ↦ rfl)
      {z | x + z ∈ U} (hT.eventually (hU.mem_nhds hxU))
  obtain ⟨W, V, -, -, hWU, hV, hV0, p, hp, -, -, hsurj, -⟩ :=
    adim7_surjective_projection (n + 1) (d + 1) (m + mm) P hPprime L θ hfin hinj hcomp g hgen
      G U' hU' hU'0 hGU hGrep
  have hVx : ∀ᶠ w in 𝓝 (L x), w - L x ∈ V := by
    have ht : Tendsto (fun w ↦ w - L x) (𝓝 (L x)) (𝓝 0) :=
      (continuous_id.sub continuous_const).tendsto' (L x) 0 (sub_self _)
    exact ht.eventually (hV.mem_nhds hV0)
  filter_upwards [hVx] with w hw
  obtain ⟨z, hz⟩ := hsurj ⟨w - L x, hw⟩
  have hzw : L z.val = w - L x := by rw [← hp z, hz]
  refine ⟨x + z.val, (hUC _ (hU'O (hWU z.2.1))).mpr fun j ↦ ?_, ?_⟩
  · have := z.2.2 (Fin.castAdd mm j)
    rw [hGF] at this
    exact this
  · rw [map_add, hzw, add_sub_cancel]

/-- A pure-dimensional punctured homogeneous cone has a finite proper linear
projection of the whole cone onto affine space of its own dimension.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Chapter 1 §3,
projection of a homogeneous cone from a disjoint linear centre;
Chirka, Complex Analytic Sets, §§3--4, dimension and generic projections. -/
theorem adim9_cone_pure_projection_aux (n : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C) (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (d : ℕ)
    (hpure : ∀ x ∈ C,
      ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ),
      Function.Surjective L ∧
      Function.Surjective
        (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val) ∧
      IsProperMap (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val) ∧
      (∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite) ∧
      (L ⁻¹' {0}) ∩ insert 0 C = {0} := by
  obtain ⟨r, hr, -, x₀, hx₀, P₀, hP₀, hatt⟩ :=
    adim9_cone_dimension_maximum n C hzero hne hclosed hscale hloc
  have hrd : r = d := by
    have h := (hpure x₀ hx₀ P₀ hP₀).symm.trans hatt
    have h' : ((d + 1 : ℕ) : ℕ∞) = ((r + 1 : ℕ) : ℕ∞) := WithBot.coe_injective h
    have h'' : d + 1 = r + 1 := by exact_mod_cast h'
    omega
  subst hrd
  have hle : ∀ x ∈ C,
      ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ P) ≤ ((r + 1 : ℕ) : WithBot ℕ∞) :=
    fun x hx P hP ↦ (hpure x hx P hP).le
  obtain ⟨K, hK, hKC⟩ := adim9_center_of_dimH (n + 1) (r + 1) (by omega) C hzero hscale
    (adim9_cone_dimH_le n r C hloc hle)
  obtain ⟨L, hsurj, hcentral⟩ := adim9_projection_of_disjoint_center (n + 1) (r + 1) C K hK hKC
  have hproper := adim9_cone_proper_of_central (n + 1) (r + 1) C hzero hne hclosed hscale L
    hcentral
  have hfib := adim9_cone_finite_fibres_of_proper (n + 1) (r + 1) C hloc L hproper hcentral
  refine ⟨L, hsurj, ?_, hproper, hfib, hcentral⟩
  set S := Set.range (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val)
  have hSc : IsClosed S := hproper.isClosedMap.isClosed_range
  have hS0 : (0 : Fin (r + 1) → ℂ) ∈ S := ⟨⟨0, mem_insert 0 C⟩, map_zero L⟩
  have hL0 : ∀ y ∈ C, L y ≠ 0 := by
    intro y hy hy0
    have : y ∈ (L ⁻¹' {0}) ∩ insert 0 C := ⟨hy0, mem_insert_of_mem 0 hy⟩
    rw [hcentral] at this
    exact hzero (by simpa using (show y = 0 from this) ▸ hy)
  have hSn : ∀ w ∈ S, w ≠ 0 → S ∈ 𝓝 w := by
    rintro w ⟨⟨y, hy⟩, rfl⟩ hw
    have hyC : y ∈ C := by
      rcases hy with rfl | hyC
      · exact absurd (map_zero L) hw
      · exact hyC
    have hiso : ∀ᶠ y' in 𝓝 y, y' ∈ C → L y' = L y → y' = y := by
      have hcl : IsClosed ({z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = L y} \ {y}) :=
        ((hfib (L y)).sdiff).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)] with y' hy' hy'C hy'L
      by_contra hne
      exact hy' ⟨⟨mem_insert_of_mem 0 hy'C, hy'L⟩, hne⟩
    obtain ⟨U, hU, hyU, -, m, f, hf, hUC⟩ := hloc y hyC
    filter_upwards [adim9_local_onto n r C y hyC U hU hyU m f hf hUC (hpure y hyC) L hiso]
      with w ⟨y', hy'C, hy'w⟩
    exact ⟨⟨y', mem_insert_of_mem 0 hy'C⟩, hy'w⟩
  have hconn : IsConnected ({0}ᶜ : Set (Fin (r + 1) → ℂ)) := by
    apply isConnected_compl_singleton_of_one_lt_rank
    rw [← Module.finrank_eq_rank, adim9_finrank_real_pi]
    exact_mod_cast (by omega : 1 < 2 * (r + 1))
  have hsub : ({0}ᶜ : Set (Fin (r + 1) → ℂ)) ⊆ S ∩ {0}ᶜ := by
    apply hconn.isPreconnected.subset_of_closure_inter_subset
    · rw [isOpen_iff_mem_nhds]
      rintro w ⟨hwS, hw0⟩
      exact Filter.inter_mem (hSn w hwS hw0) (isOpen_compl_singleton.mem_nhds hw0)
    · obtain ⟨x, hx⟩ := hne
      exact ⟨L x, hL0 x hx, ⟨⟨x, mem_insert_of_mem 0 hx⟩, rfl⟩, hL0 x hx⟩
    · rintro w ⟨hwcl, hw0⟩
      exact ⟨hSc.closure_subset_iff.mpr inter_subset_left hwcl, hw0⟩
  intro w
  by_cases hw : w = 0
  · rw [hw]
    exact hS0
  · exact (hsub hw).1

end HodgeLean.Foundations
end
