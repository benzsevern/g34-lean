module

public import HodgeLean.Foundations.Program.G34Native.MarkedSmoothingFieldComparisonProofs

@[expose] public section

noncomputable section
open scoped BigOperators Matrix TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
theorem weil_normalized_eigenspace_graph_marking_aux
    (m : ℕ) (q : ℚ) (hq : 0 < q) (P : wtr_Variety (m + 1))
    (υ : wtr_Domain (m + 1))
    (e₀ : HQ (weil_period_fibre m q hq υ).X 1 ≃ₗ[ℚ] HQ P.X 1)
    (hJ : ∀ x, e₀ ((weil_period_fibre m q hq υ).W.J x) = P.W.J (e₀ x))
    (hpol : exteriorPower.map 2 e₀.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq υ).X)
        (weil_period_fibre m q hq υ).pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol)
    (hP : wtr_PolarizedWeil (m + 1) P) :
    let g := (e₀.toLinearMap.baseChange ℂ ∘ₗ (weil_period_homologyEquiv m q hq υ).toLinearMap)
    let E := Module.End.eigenspace (P.W.J.baseChange ℂ) (Complex.I * (Real.sqrt 3 : ℂ))
    ∃ mark : ((Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ)) ≃ₗ[ℂ] E,
      (∀ v, (mark v : ℂ ⊗[ℚ] HQ P.X 1) = g
        ((∑ i, v.1 i • weil_period_eigen (weil_period_normalization m q) (-1) (Sum.inl i)) +
          ∑ i, v.2 i • weil_period_eigen (weil_period_normalization m q) (-1) (Sum.inr i))) ∧
      let L := (b60c_F P).comap (E.subtype ∘ₗ mark.toLinearMap)
      Module.finrank ℂ L = m + 1 ∧
      (∀ v ∈ L, v ≠ 0 → ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i)) ∧
      ∀ τ : wtr_Domain (m + 1), L = (Matrix.toLin' (wtr_toMat (m + 1) τ)).graph →
        (weil_period_F (weil_period_normalization m q) (wtr_toMat (m + 1) τ)).map g = b60c_F P := by
  classical
  let e₀C := LinearEquiv.baseChange ℚ ℂ _ _ e₀
  let g := (weil_period_homologyEquiv m q hq υ).trans e₀C
  have haction : ∀ x, g (weil_period_omegaC x) = -(P.W.J.baseChange ℂ) (g x) := by
    intro x
    change e₀C (weil_period_homologyEquiv m q hq υ (weil_period_omegaC x)) = _
    rw [weil_period_marking_action m q hq]
    change e₀C (-((weil_period_fibre m q hq υ).W.J.baseChange ℂ)
      (weil_period_homologyEquiv m q hq υ x)) = _
    rw [map_neg]
    exact congrArg Neg.neg (b60c_complex_action_intertwines (weil_period_fibre m q hq υ) P e₀ hJ _)
  have hE : ∀ x y, (polarizationForm (torusCohomology_cupProductOf P.X)
      hP.nondegenerate).baseChange ℂ (g x) (g y) = (weil_period_E (weil_period_diag m q)).baseChange ℂ x y := by
    intro x y
    exact (weil_complex_polarization_isometry (weil_period_fibre m q hq υ) P (weil_period_polarized m q hq υ) hP
      e₀ hpol _ _).trans (weil_period_marking_form m q hq υ x y)
  have hsigma : ∀ x, g (b2_conj (weil_period_Lattice (Fin (m+1) ⊕ Fin (m+1))) x) = HodgeBlocks.sigmaQ _ (g x) := by
    intro x
    change e₀C (weil_period_homologyEquiv m q hq υ (b2_conj (weil_period_Lattice (Fin (m+1) ⊕ Fin (m+1))) x)) = _
    rw [weil_period_marking_conj m q hq]
    exact (HodgeBlocks.sigmaQ_baseChange e₀.toLinearMap _).symm
  obtain ⟨τ₀, hτ₀⟩ := weil_chart_of_complex_marking (weil_period_diag m q) (weil_period_normalization m q)
    (weil_period_normalization_ne m q hq) (weil_period_normalization_sign m q hq) P hP g haction hE hsigma
  let r := weil_period_normalization m q
  let B := weil_chart_eigenBasis r (weil_period_normalization_ne m q hq)
  let a : ℂ := Complex.I * (Real.sqrt 3 : ℂ)
  let E := Module.End.eigenspace (P.W.J.baseChange ℂ) a
  let N : Submodule ℂ (ℂ ⊗[ℤ] weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1))) :=
    Module.End.eigenspace weil_period_omegaC (-a)
  have hmap : N.map g.toLinearMap = E :=
    weil_chart_marking_eigenspaces _ _ g haction a
  let f : ((Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ)) →ₗ[ℂ] _ :=
    { toFun := fun v =>
        (∑ i, v.1 i • weil_period_eigen r (-1) (Sum.inl i)) +
          ∑ i, v.2 i • weil_period_eigen r (-1) (Sum.inr i)
      map_add' := by
        intro u v
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro c v
        change (∑ i, (c * v.1 i) • weil_period_eigen r (-1) (Sum.inl i)) +
          ∑ i, (c * v.2 i) • weil_period_eigen r (-1) (Sum.inr i) = _
        simp only [RingHom.id_apply, smul_add, Finset.smul_sum, smul_smul] }
  have hcoords (v : (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ)) (i : Fin (m + 1) ⊕ Fin (m + 1)) :
      B.repr (f v) (0, i) = Sum.elim v.1 v.2 i := by
    have hb (j : Fin (m + 1) ⊕ Fin (m + 1)) : weil_period_eigen r (-1) j = B (0, j) := by
      symm
      simp only [B, weil_chart_eigenBasis_apply, ite_true]
    change B.repr ((∑ j, v.1 j • weil_period_eigen r (-1) (Sum.inl j)) +
      ∑ j, v.2 j • weil_period_eigen r (-1) (Sum.inr j)) (0, i) = _
    cases i <;>
      simp only [hb, map_add, map_sum, map_smul, Finsupp.add_apply, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq,
        true_and, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_false,
        smul_zero, Finset.sum_const_zero, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
  have hfN (v : (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ)) : f v ∈ N := by
    have he (i : Fin (m + 1) ⊕ Fin (m + 1)) : weil_period_eigen r (-1) i ∈ N := by
      apply Module.End.mem_eigenspace_iff.mpr
      change weil_period_omegaC (weil_period_eigen r (-1) i) = (-a) • weil_period_eigen r (-1) i
      simpa only [a, neg_one_mul, neg_mul, one_mul] using
        weil_period_omegaC_eigen r (-1) (Or.inr rfl) i
    exact N.add_mem (N.sum_mem fun i _ => N.smul_mem _ (he (Sum.inl i)))
      (N.sum_mem fun i _ => N.smul_mem _ (he (Sum.inr i)))
  let k := LinearMap.codRestrict E (g.toLinearMap ∘ₗ f)
    (fun v => hmap ▸ Submodule.mem_map_of_mem (hfN v))
  have hk : Function.Bijective k := by
    constructor
    · intro u v huv
      have heq : f u = f v := g.injective (congrArg Subtype.val huv)
      apply Prod.ext
      · funext i
        simpa only [hcoords, Sum.elim_inl] using congrArg (fun x => B.repr x (0, Sum.inl i)) heq
      · funext i
        simpa only [hcoords, Sum.elim_inr] using congrArg (fun x => B.repr x (0, Sum.inr i)) heq
    · intro y
      have hy : (y : ℂ ⊗[ℚ] HQ P.X 1) ∈ N.map g.toLinearMap := hmap.symm ▸ y.property
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
      have hxe : weil_period_omegaC x = (-a) • x := Module.End.mem_eigenspace_iff.mp hx
      have hrec := weil_chart_eigen_reconstruction r (weil_period_normalization_ne m q hq)
        0 x (by
          change weil_period_omegaC x =
            ((if (0 : Fin 2) = 0 then -1 else 1) * Complex.I * (Real.sqrt 3 : ℂ)) • x
          rw [if_pos rfl, neg_one_mul, neg_mul]
          exact hxe)
      rw [Fintype.sum_sum_type] at hrec
      refine ⟨(fun i => B.repr x (0, Sum.inl i), fun i => B.repr x (0, Sum.inr i)), Subtype.ext ?_⟩
      change g (f _) = (y : ℂ ⊗[ℚ] HQ P.X 1)
      have hfx : f (fun i => B.repr x (0, Sum.inl i), fun i => B.repr x (0, Sum.inr i)) = x := by
        change (∑ i, B.repr x (0, Sum.inl i) • weil_period_eigen r (-1) (Sum.inl i)) +
          ∑ i, B.repr x (0, Sum.inr i) • weil_period_eigen r (-1) (Sum.inr i) = x
        simpa only [B, weil_chart_eigenBasis_apply, ite_true] using hrec.symm
      exact (congrArg g hfx).trans hxy
  let mark := LinearEquiv.ofBijective k hk
  refine ⟨mark, fun _ => rfl, ?_⟩
  let T := E.subtype ∘ₗ mark.toLinearMap
  let L := (b60c_F P).comap T
  change Module.finrank ℂ L = m + 1 ∧ _ ∧ _
  have hT (v) : T v = g (f v) := rfl
  have hTL : L.map T = E ⊓ b60c_F P := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(mark v).property, hv⟩
    · intro hy
      let z : E := ⟨y, hy.1⟩
      have hz : T (mark.symm z) = y := congrArg Subtype.val (mark.apply_symm_apply z)
      exact ⟨mark.symm z, by change T (mark.symm z) ∈ b60c_F P; rw [hz]; exact hy.2, hz⟩
  letI := (torusCohomology_cupProductOf P.X).finite
  have hd : Module.finrank ℂ ↥(P.W.Vs ⊓ b60c_F P) = m + 1 := (weil_member_hodge_dimensions P hP).2.1
  have hdim : Module.finrank ℂ L = m + 1 := by
    rw [(L.equivMapOfInjective T (E.subtype_injective.comp mark.injective)).finrank_eq, hTL]
    have hEVs : E = P.W.Vs := by
      unfold E HodgeBlocks.WeilAction.Vs HodgeBlocks.WeilAction.omegaC
      norm_num [a]
    rw [hEVs]
    exact hd
  refine ⟨hdim, ?_, ?_⟩
  · intro v hv hv0
    have hxF : g (f v) ∈ b60c_F P := hv
    have hx0 : g (f v) ≠ 0 := by
      rw [← hT]
      intro hz
      exact hv0 ((E.subtype_injective.comp mark.injective) (hz.trans (map_zero T).symm))
    obtain ⟨pol, hpolForm⟩ := hP.positive
    have hp := pol.positive 1 0 (by norm_num) (g (f v)) hxF hx0
    rw [hpolForm, ← hsigma, hE] at hp
    have hp' : 0 < (Complex.I * (weil_period_E (weil_period_diag m q)).baseChange ℂ (f v)
        (b2_conj (weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1))) (f v))).re := by
      simpa only [HodgeBlocks.Iexp, sub_zero, zpow_one] using hp
    have hp'' := weil_chart_negative_positive (weil_period_diag m q) r
      (weil_period_normalization_ne m q hq) (weil_period_normalization_sign m q hq) (f v)
      (by simpa only [a, neg_mul] using Module.End.mem_eigenspace_iff.mp (hfN v)) hp'
    change (∑ i, Complex.normSq (B.repr (f v) (0, Sum.inr i))) <
      ∑ i, Complex.normSq (B.repr (f v) (0, Sum.inl i)) at hp''
    simpa only [hcoords, Sum.elim_inl, Sum.elim_inr] using hp''
  · intro τ hgraph
    change L = (Matrix.toLin' (wtr_toMat (m + 1) τ)).graph at hgraph
    have hmat : wtr_toMat (m + 1) τ = wtr_toMat (m + 1) τ₀ := by
      ext j i
      let v : (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) :=
        (Pi.single i 1, fun k => wtr_toMat (m + 1) τ₀ k i)
      have hf : f v = weil_period_frame r (wtr_toMat (m + 1) τ₀) (Sum.inl i) := by
        change (∑ k, Pi.single i 1 k • weil_period_eigen r (-1) (Sum.inl k)) +
          ∑ k, wtr_toMat (m + 1) τ₀ k i • weil_period_eigen r (-1) (Sum.inr k) = _
        simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, weil_period_frame, Sum.elim_inl]
      have hv : v ∈ L := by
        change g (f v) ∈ b60c_F P
        rw [← hτ₀, hf]
        exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      rw [hgraph] at hv
      change (fun k => wtr_toMat (m + 1) τ₀ k i) =
        (Matrix.toLin' (wtr_toMat (m + 1) τ)) (Pi.single i 1) at hv
      rw [Matrix.toLin'_apply, Matrix.mulVec_single_one] at hv
      exact congrFun hv.symm j
    rw [hmat]
    exact hτ₀

set_option maxHeartbeats 400000 in
theorem weil_hodge_marking_at_graph_period_aux
    (m : ℕ) (q : ℚ) (hq : 0 < q) (P : wtr_Variety (m + 1))
    (υ : wtr_Domain (m + 1))
    (e₀ : HQ (weil_period_fibre m q hq υ).X 1 ≃ₗ[ℚ] HQ P.X 1)
    (hJ : ∀ x, e₀ ((weil_period_fibre m q hq υ).W.J x) = P.W.J (e₀ x))
    (hpol : exteriorPower.map 2 e₀.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq υ).X)
        (weil_period_fibre m q hq υ).pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol)
    (τ : wtr_Domain (m + 1))
    (hframe : (weil_period_F (weil_period_normalization m q) (wtr_toMat (m + 1) τ)).map
      (e₀.toLinearMap.baseChange ℂ ∘ₗ (weil_period_homologyEquiv m q hq υ).toLinearMap) = b60c_F P) :
    let e := (weil_period_fibreMarking m q hq τ υ).trans e₀
    (∀ x, e ((weil_period_fibre m q hq τ).W.J x) = P.W.J (e x)) ∧
    (b60c_F (weil_period_fibre m q hq τ)).map (e.toLinearMap.baseChange ℂ) = b60c_F P ∧
    exteriorPower.map 2 e.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq τ).X)
        (weil_period_fibre m q hq τ).pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol := by
  let e := (weil_period_fibreMarking m q hq τ υ).trans e₀
  change (∀ x, e ((weil_period_fibre m q hq τ).W.J x) = P.W.J (e x)) ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro x
    change e₀ (weil_period_fibreMarking m q hq τ υ
      ((weil_period_fibre m q hq τ).W.J x)) = _
    rw [weil_period_fibreMarking_action, hJ]
    rfl
  · let e₀C := LinearEquiv.baseChange ℚ ℂ _ _ e₀
    have hcomp : e.toLinearMap.baseChange ℂ ∘ₗ
        (weil_period_homologyEquiv m q hq τ).toLinearMap =
        e₀.toLinearMap.baseChange ℂ ∘ₗ
          (weil_period_homologyEquiv m q hq υ).toLinearMap := by
      apply LinearMap.ext
      intro x
      change (LinearEquiv.baseChange ℚ ℂ _ _
        ((weil_period_fibreMarking m q hq τ υ).trans e₀))
          (weil_period_homologyEquiv m q hq τ x) = _
      rw [LinearEquiv.baseChange_trans]
      change e₀C ((LinearEquiv.baseChange ℚ ℂ _ _ (weil_period_fibreMarking m q hq τ υ))
        (weil_period_homologyEquiv m q hq τ x)) = e₀C (weil_period_homologyEquiv m q hq υ x)
      exact congrArg e₀C (weil_period_fibreMarking_comparison m q hq τ υ x)
    rw [← weil_period_marking_F m q hq τ, ← Submodule.map_comp, hcomp]
    exact hframe
  · change exteriorPower.map 2 (e₀.toLinearMap ∘ₗ (weil_period_fibreMarking m q hq τ υ).toLinearMap)
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq τ).X)
        (weil_period_fibre m q hq τ).pol) = _
    rw [exteriorPower.map_comp, LinearMap.comp_apply, weil_period_fibreMarking_polarization]
    exact hpol

#print axioms weil_normalized_eigenspace_graph_marking_aux
#print axioms weil_hodge_marking_at_graph_period_aux

end HodgeLean.Foundations.Program
