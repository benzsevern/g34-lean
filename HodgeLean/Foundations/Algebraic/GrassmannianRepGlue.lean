module

public import HodgeLean.Foundations.Algebraic.GrassmannianRepLocal

@[expose] public section

/-! # Grassmannian representability: gluing points over a Zariski cover

Let `S ⊆ A` be a finite set generating the unit ideal, and for each `s ∈ S` let `Yₛ` be a
normalized `k × n` matrix over `A_s`. If the kernels of the `Yₛ` agree up to powers of the
elements of `S`, the intersection of the kernels of `A ⊗ ℤⁿ → A_sᵏ` is a point of the
Grassmannian over `A` whose localization at each `s` is the kernel of `Yₛ`.
-/

noncomputable section

open CategoryTheory TensorProduct Module

namespace HodgeLean.Foundations.Algebraic

variable {k n : ℕ} {A : Type} [CommRing A]

/-- The `A`-linear map `A ⊗ ℤⁿ → Bᵏ` of a `k × n` matrix over an `A`-algebra `B`.
Source: Bourbaki, Algèbre, Ch. II, §10 (the linear map of a matrix). -/
def f5rep_locMat {B : Type} [CommRing B] [Algebra A B] (Y : Matrix (Fin k) (Fin n) B) :
    A ⊗[ℤ] (Fin n → ℤ) →ₗ[A] (Fin k → B) where
  toFun v := f5rep_matMap Y (f5rep_bcVec (algebraMap A B) v)
  map_add' u v := by rw [map_add, map_add]
  map_smul' a v := by
    rw [f5rep_bcVec_smul, map_smul, RingHom.id_apply, algebraMap_smul]

example {B : Type} [CommRing B] [Algebra A B] (Y : Matrix (Fin k) (Fin n) B)
    (v : A ⊗[ℤ] (Fin n → ℤ)) :
    f5rep_locMat Y v = f5rep_matMap Y (f5rep_bcVec (algebraMap A B) v) := rfl

theorem f5rep_locMat_apply {B : Type} [CommRing B] [Algebra A B] (Y : Matrix (Fin k) (Fin n) B)
    (v : A ⊗[ℤ] (Fin n → ℤ)) :
    f5rep_locMat Y v = f5rep_matMap Y (f5rep_bcVec (algebraMap A B) v) := rfl

theorem f5rep_exists_bcVec_eq (s : A) (w : f5rep_Loc s ⊗[ℤ] (Fin n → ℤ)) :
    ∃ (m : ℕ) (v : A ⊗[ℤ] (Fin n → ℤ)),
      algebraMap A (f5rep_Loc s) s ^ m • w = f5rep_bcVec (algebraMap A (f5rep_Loc s)) v := by
  have hj : ∀ j, ∃ (m : ℕ) (a : A), (f5rep_basis _ n).repr w j *
      algebraMap A (f5rep_Loc s) s ^ m = algebraMap A (f5rep_Loc s) a := fun j =>
    IsLocalization.Away.surj s _
  choose m a ha using hj
  refine ⟨∑ j, m j, ∑ j, (s ^ (∑ i, m i - m j) * a j) • f5rep_basis A n j, ?_⟩
  apply (f5rep_basis (f5rep_Loc s) n).repr.injective
  ext j
  rw [f5rep_repr_bcVec, map_smul, Finsupp.smul_apply, smul_eq_mul, map_sum]
  simp only [map_smul, Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [map_mul, ← ha, map_pow, mul_left_comm, ← pow_add,
    Nat.sub_add_cancel (Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) (Finset.mem_univ j)),
    mul_comm]

section Glue

variable (S : Set A) [Fintype S] (I : S → f5_PluckerIndex k n)
  (y : ∀ s : S, f5rep_ChartVar k n (I s) → f5rep_Loc s.1)

/-- The intersection of the kernels of the maps `A ⊗ ℤⁿ → A_sᵏ` of the normalized matrices.
Source: Atiyah–Macdonald, *Introduction to Commutative Algebra*, Ch. 3; Stacks Project, Tag 089R. -/
def f5rep_glueKer : Submodule A (A ⊗[ℤ] (Fin n → ℤ)) :=
  ⨅ s : S, LinearMap.ker (f5rep_locMat (f5rep_normMat (I s) (y s)))

example (s : S) : f5rep_glueKer S I y ≤
    LinearMap.ker (f5rep_locMat (f5rep_normMat (I s) (y s))) := iInf_le _ s

variable {S I y}

omit [Fintype S] in
theorem f5rep_glueKer_le (s : S) :
    f5rep_glueKer S I y ≤ LinearMap.ker (f5rep_locMat (f5rep_normMat (I s) (y s))) :=
  iInf_le _ s

variable (hcompat : ∀ s t : S, ∀ v, f5rep_locMat (A := A) (f5rep_normMat (I s) (y s)) v = 0 →
  ∃ m : ℕ, s.1 ^ m • f5rep_locMat (A := A) (f5rep_normMat (I t) (y t)) v = 0)
include hcompat

theorem f5rep_glueKer_of_locMat_eq_zero (s : S) {v : A ⊗[ℤ] (Fin n → ℤ)}
    (hv : f5rep_locMat (f5rep_normMat (I s) (y s)) v = 0) :
    ∃ m : ℕ, s.1 ^ m • v ∈ f5rep_glueKer S I y := by
  choose m hm using fun t => hcompat s t v hv
  refine ⟨∑ t, m t, ?_⟩
  simp only [f5rep_glueKer, Submodule.mem_iInf, LinearMap.mem_ker, map_smul]
  intro t
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t), pow_add, mul_smul, hm t, smul_zero]

omit hcompat in
/-- The map from the glued quotient to `A_sᵏ`.
Source: Atiyah–Macdonald, *Introduction to Commutative Algebra*, Ch. 3. -/
def f5rep_glueψ (s : S) :
    ((A ⊗[ℤ] (Fin n → ℤ)) ⧸ f5rep_glueKer S I y) →ₗ[A] (Fin k → f5rep_Loc s.1) :=
  (f5rep_glueKer S I y).liftQ _ (f5rep_glueKer_le s)

omit hcompat in
example (s : S) (v : A ⊗[ℤ] (Fin n → ℤ)) :
    f5rep_glueψ s (Submodule.Quotient.mk (p := f5rep_glueKer S I y) v) =
      f5rep_locMat (f5rep_normMat (I s) (y s)) v := rfl

omit hcompat in
theorem f5rep_glueψ_mk (s : S) (v : A ⊗[ℤ] (Fin n → ℤ)) :
    f5rep_glueψ s (Submodule.Quotient.mk (p := f5rep_glueKer S I y) v) =
      f5rep_locMat (f5rep_normMat (I s) (y s)) v := rfl

omit hcompat in
theorem f5rep_locMat_normMat_surj (s : S) (w : Fin k → f5rep_Loc s.1) :
    ∃ (m : ℕ) (v : A ⊗[ℤ] (Fin n → ℤ)),
      algebraMap A (f5rep_Loc s.1) s.1 ^ m • w = f5rep_locMat (f5rep_normMat (I s) (y s)) v := by
  obtain ⟨u, hu⟩ := f5rep_matMap_normMat_surjective (I s) (y s) w
  obtain ⟨m, v, hv⟩ := f5rep_exists_bcVec_eq s.1 u
  refine ⟨m, v, ?_⟩
  rw [f5rep_locMat_apply, ← hv, map_smul, hu]

theorem f5rep_glueψ_isLocalizedModule (s : S) :
    IsLocalizedModule (Submonoid.powers s.1) (f5rep_glueψ (I := I) (y := y) s) where
  map_units x := by
    rw [Module.End.isUnit_iff]
    obtain ⟨_, j, rfl⟩ := x
    have hu : IsUnit (algebraMap A (f5rep_Loc s.1) (s.1 ^ j)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := f5rep_Loc s.1) s.1).pow j
    constructor
    · intro u v huv
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply,
        ← algebraMap_smul (f5rep_Loc s.1) (s.1 ^ j) u,
        ← algebraMap_smul (f5rep_Loc s.1) (s.1 ^ j) v] at huv
      exact (hu.smul_left_cancel).mp huv
    · intro w
      refine ⟨hu.unit⁻¹.1 • w, ?_⟩
      rw [Module.algebraMap_end_apply, ← algebraMap_smul (f5rep_Loc s.1) (s.1 ^ j), smul_smul,
        IsUnit.mul_val_inv, one_smul]
  surj w := by
    obtain ⟨m, v, hv⟩ := f5rep_locMat_normMat_surj s w
    refine ⟨(Submodule.Quotient.mk v, ⟨s.1 ^ m, m, rfl⟩), ?_⟩
    change (s.1 ^ m) • w = _
    rw [← algebraMap_smul (f5rep_Loc s.1), map_pow, hv]
    rfl
  exists_of_eq {q₁ q₂} h := by
    obtain ⟨v₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨v₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    rw [f5rep_glueψ_mk, f5rep_glueψ_mk, ← sub_eq_zero, ← map_sub] at h
    obtain ⟨m, hm⟩ := f5rep_glueKer_of_locMat_eq_zero hcompat s h
    refine ⟨⟨s.1 ^ m, m, rfl⟩, ?_⟩
    simp only [Submonoid.smul_def]
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      ← smul_sub]
    exact hm

variable (hS : Ideal.span S = ⊤)
include hS

theorem f5rep_glue_finitePresentation :
    Module.FinitePresentation A ((A ⊗[ℤ] (Fin n → ℤ)) ⧸ f5rep_glueKer S I y) := by
  have := fun s => f5rep_glueψ_isLocalizedModule hcompat s
  exact Module.FinitePresentation.of_localizationSpan' S hS
    (Rₚ := fun s => f5rep_Loc s.1) (Mₚ := fun s => Fin k → f5rep_Loc s.1)
    (fun s => f5rep_glueψ s) (fun _ => inferInstance)

theorem f5rep_glue_flat : Module.Flat A ((A ⊗[ℤ] (Fin n → ℤ)) ⧸ f5rep_glueKer S I y) := by
  have := fun s => f5rep_glueψ_isLocalizedModule hcompat s
  refine Module.flat_of_isLocalized_span A _ S hS (fun s => Fin k → f5rep_Loc s.1)
    (fun s => f5rep_glueψ s) fun s => ?_
  have : Module.Flat A (f5rep_Loc s.1) := IsLocalization.flat _ (Submonoid.powers s.1)
  exact Module.Flat.trans A (f5rep_Loc s.1) _

theorem f5rep_glue_rank (p : PrimeSpectrum A) :
    rankAtStalk (R := A) ((A ⊗[ℤ] (Fin n → ℤ)) ⧸ f5rep_glueKer S I y) p = k := by
  have := f5rep_glue_finitePresentation hcompat hS
  have := f5rep_glue_flat hcompat hS
  obtain ⟨s, hsS, hsp⟩ : ∃ s ∈ S, s ∉ p.asIdeal := by
    by_contra! h
    exact p.isPrime.ne_top (eq_top_iff.mpr (hS ▸ Ideal.span_le.mpr h))
  have := f5rep_glueψ_isLocalizedModule hcompat ⟨s, hsS⟩
  have hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (f5rep_Loc s))) := by
    rw [PrimeSpectrum.localization_away_comap_range (f5rep_Loc s) s]; exact hsp
  obtain ⟨q, rfl⟩ := hp
  rw [← rankAtStalk_isBaseChange (IsLocalizedModule.isBaseChange (Submonoid.powers s)
    (f5rep_Loc s) (f5rep_glueψ (I := I) (y := y) ⟨s, hsS⟩)), f5rep_rankAtStalk_fin]

/-- The point of the Grassmannian glued from normalized matrices on a finite Zariski cover.
Source: Atiyah–Macdonald, *Introduction to Commutative Algebra*, Ch. 3; Stacks Project, Tag 089R. -/
def f5rep_gluePoint : f5rep_Gr k n A where
  toSubmodule := f5rep_glueKer S I y
  finite_quotient := by
    have := f5rep_glue_finitePresentation hcompat hS; infer_instance
  projective_quotient := by
    have := f5rep_glue_finitePresentation hcompat hS
    have := f5rep_glue_flat hcompat hS
    exact Module.Flat.projective_of_finitePresentation
  rankAtStalk_eq := f5rep_glue_rank hcompat hS

example : (f5rep_gluePoint hcompat hS).toSubmodule = f5rep_glueKer S I y := rfl

theorem f5rep_gluePoint_toSubmodule :
    (f5rep_gluePoint hcompat hS).toSubmodule = f5rep_glueKer S I y := rfl

theorem f5rep_map_gluePoint (s : S) :
    Module.Grassmannian.map (f5rep_loc s.1) (f5rep_gluePoint hcompat hS) =
      f5rep_chartPoint (I s) (y s) := by
  apply Module.Grassmannian.ext
  rw [f5rep_map_toSubmodule_eq_span, f5rep_loc_toRingHom, f5rep_gluePoint_toSubmodule]
  change _ = LinearMap.ker (f5rep_matMap (f5rep_normMat (I s) (y s)))
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact f5rep_glueKer_le s hv
  · intro w hw
    obtain ⟨m, v, hv⟩ := f5rep_exists_bcVec_eq s.1 w
    have h0 : f5rep_locMat (f5rep_normMat (I s) (y s)) v = 0 := by
      rw [f5rep_locMat_apply, ← hv, map_smul, LinearMap.mem_ker.mp hw, smul_zero]
    obtain ⟨m', hm'⟩ := f5rep_glueKer_of_locMat_eq_zero hcompat s h0
    have hu : IsUnit (algebraMap A (f5rep_Loc s.1) s.1 ^ (m' + m)) :=
      (IsLocalization.Away.algebraMap_isUnit (S := f5rep_Loc s.1) s.1).pow _
    have : w = (hu.unit⁻¹ : (f5rep_Loc s.1)ˣ).1 •
        f5rep_bcVec (algebraMap A (f5rep_Loc s.1)) (s.1 ^ m' • v) := by
      rw [f5rep_bcVec_smul, ← hv, map_pow, smul_smul, smul_smul, mul_assoc, ← pow_add,
        IsUnit.val_inv_mul, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hm', rfl⟩)

end Glue


/-! ### Every point lies in a chart near each prime -/

theorem f5rep_span_residue_eq_top (N : f5rep_Gr k n A) (p : PrimeSpectrum A) :
    Submodule.span p.asIdeal.ResidueField (Set.range fun j : Fin n =>
      (1 : p.asIdeal.ResidueField) ⊗ₜ[A] N.toSubmodule.mkQ (f5rep_basis A n j)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul c q =>
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [← (f5rep_basis A n).sum_repr v, map_sum, tmul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have h1 : ∀ (d : p.asIdeal.ResidueField) (q : (A ⊗[ℤ] (Fin n → ℤ)) ⧸ N.toSubmodule),
        d ⊗ₜ[A] q = d • ((1 : p.asIdeal.ResidueField) ⊗ₜ[A] q) := fun d q => by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [map_smul, tmul_smul, ← algebraMap_smul p.asIdeal.ResidueField, h1]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  | add x y hx hy => exact add_mem hx hy


theorem f5rep_exists_index_span (N : f5rep_Gr k n A) (p : PrimeSpectrum A) :
    ∃ I : f5_PluckerIndex k n, Submodule.span p.asIdeal.ResidueField (Set.range fun b : Fin k =>
      (1 : p.asIdeal.ResidueField) ⊗ₜ[A]
        N.toSubmodule.mkQ (f5rep_basis A n (I.1.orderEmbOfFin I.2 b))) = ⊤ := by
  classical
  set v : Fin n → p.asIdeal.ResidueField ⊗[A] ((A ⊗[ℤ] (Fin n → ℤ)) ⧸ N.toSubmodule) :=
    fun j => 1 ⊗ₜ[A] N.toSubmodule.mkQ (f5rep_basis A n j) with hv
  obtain ⟨ι', a, ha, hspan, hli⟩ := exists_linearIndependent' p.asIdeal.ResidueField v
  rw [f5rep_span_residue_eq_top] at hspan
  have : Finite ι' := Finite.of_injective a ha
  have : Fintype ι' := Fintype.ofFinite ι'
  have hcard : Fintype.card ι' = k := by
    rw [← Module.finrank_eq_card_basis (Module.Basis.mk hli hspan.ge),
      ← Module.rankAtStalk_eq, N.rankAtStalk_eq p]
  let I : f5_PluckerIndex k n := ⟨Finset.univ.map ⟨a, ha⟩, by simp [hcard]⟩
  refine ⟨I, ?_⟩
  have hr : (Set.range fun b : Fin k => v (I.1.orderEmbOfFin I.2 b)) = Set.range (v ∘ a) := by
    rw [show (fun b : Fin k => v (I.1.orderEmbOfFin I.2 b)) = v ∘ (I.1.orderEmbOfFin I.2) from rfl,
      Set.range_comp, Finset.range_orderEmbOfFin, Set.range_comp]
    simp [I]
  exact hr ▸ hspan


theorem f5rep_exists_index_ann (N : f5rep_Gr k n A) (p : PrimeSpectrum A) :
    ∃ I : f5_PluckerIndex k n, ∃ s ∉ p.asIdeal,
      ∀ q, s • q ∈ LinearMap.range (f5rep_chartβ I N) := by
  obtain ⟨I, hI⟩ := f5rep_exists_index_span N p
  refine ⟨I, ?_⟩
  set R := LinearMap.range (f5rep_chartβ I N)
  set φ := R.mkQ.baseChange p.asIdeal.ResidueField
  have hφ : ∀ x, φ x = 0 := by
    have hle : (⊤ : Submodule _ _) ≤ LinearMap.ker φ := by
      rw [← hI, Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.baseChange_tmul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range.mpr
          ⟨Pi.single b 1, f5rep_chartβ_single I N b⟩),
        tmul_zero]
    exact fun x => LinearMap.mem_ker.mp (hle Submodule.mem_top)
  have hsub : Subsingleton (p.asIdeal.ResidueField ⊗[A] (((A ⊗[ℤ] (Fin n → ℤ)) ⧸
      N.toSubmodule) ⧸ R)) := by
    refine ⟨fun x y => ?_⟩
    have hsurj : Function.Surjective φ := by
      rw [LinearMap.baseChange_eq_lTensor]
      exact LinearMap.lTensor_surjective _ (Submodule.mkQ_surjective _)
    obtain ⟨x, rfl⟩ := hsurj x
    obtain ⟨y, rfl⟩ := hsurj y
    rw [hφ, hφ]
  have hp : p ∉ Module.support A (((A ⊗[ℤ] (Fin n → ℤ)) ⧸ N.toSubmodule) ⧸ R) := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
    exact hsub
  rw [Module.mem_support_iff_of_finite, IsConcreteLE.not_le_iff_exists] at hp
  obtain ⟨s, hs, hsp⟩ := hp
  refine ⟨s, hsp, fun q => ?_⟩
  have := Module.mem_annihilator.mp hs (R.mkQ q)
  rwa [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

theorem f5rep_inChart_map_loc (N : f5rep_Gr k n A) (I : f5_PluckerIndex k n) (s : A)
    (hs : ∀ q, s • q ∈ LinearMap.range (f5rep_chartβ I N)) :
    f5rep_InChart I (Module.Grassmannian.map (f5rep_loc s) N) := by
  set N' := Module.Grassmannian.map (f5rep_loc s) N
  intro x
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨m, v, hv⟩ := f5rep_exists_bcVec_eq s w
  obtain ⟨c, hc⟩ := hs (N.toSubmodule.mkQ v)
  have hmem : s • v - ∑ b, c b • f5rep_basis A n (I.1.orderEmbOfFin I.2 b) ∈ N.toSubmodule := by
    rw [← Submodule.Quotient.eq, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, map_smul,
      map_sum, ← hc, f5rep_chartβ, Fintype.linearCombination_apply]
    simp only [map_smul]
  have h1 := f5rep_bcVec_mem_map (f5rep_loc s) N hmem
  rw [f5rep_loc_toRingHom, map_sub] at h1
  have hu : IsUnit (algebraMap A (f5rep_Loc s) s ^ (m + 1)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := f5rep_Loc s) s).pow _
  refine ⟨(hu.unit⁻¹ : (f5rep_Loc s)ˣ).1 • fun b => algebraMap A (f5rep_Loc s) (c b), ?_⟩
  rw [map_smul, f5rep_chartβ, Fintype.linearCombination_apply]
  have h2 : N'.toSubmodule.mkQ (algebraMap A (f5rep_Loc s) s ^ (m + 1) • w) =
      ∑ b, algebraMap A (f5rep_Loc s) (c b) •
        N'.toSubmodule.mkQ (f5rep_basis (f5rep_Loc s) n (I.1.orderEmbOfFin I.2 b)) := by
    rw [pow_succ', mul_smul, hv]
    have := (Submodule.Quotient.eq _).mpr h1
    rw [map_sum] at this
    simp only [f5rep_bcVec_smul, f5rep_bcVec_basis] at this
    rw [Submodule.mkQ_apply, this, ← Submodule.mkQ_apply, map_sum]
    simp only [map_smul]
    rfl
  rw [← h2, map_smul, smul_smul, IsUnit.val_inv_mul, one_smul]


/-- Near every prime, a point of the Grassmannian is a chart point. -/
theorem f5rep_exists_local_chartPoint (N : f5rep_Gr k n A) (p : PrimeSpectrum A) :
    ∃ s ∉ p.asIdeal, ∃ (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → f5rep_Loc s),
      Module.Grassmannian.map (f5rep_loc s) N = f5rep_chartPoint I y := by
  obtain ⟨I, s, hs, hann⟩ := f5rep_exists_index_ann N p
  have h := f5rep_inChart_map_loc N I s hann
  exact ⟨s, hs, I, f5rep_chartCoords h, (f5rep_chartPoint_chartCoords h).symm⟩

end HodgeLean.Foundations.Algebraic
