module

public import HodgeLean.Foundations.Program.G34Native.GaloisCurveCover
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryBranchRepresentatives
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryLabelEnumeration
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryResidualRotation
public import HodgeLean.Foundations.Representation.SupplierClassData
public import HodgeLean.Foundations.Program.RiemannSurfaceQuotient

@[expose] public section

/-! # Residual branch enumeration of a supplier chart on a Galois curve cover

General library form of G32's `s0_branch_enumeration`
(g32-lean v1.0.1, snapshot 9963f3d,
`HodgeLean/Foundations/Program/SchoenSelectedGeometryBranchEnumeration.lean:19`) and of its
ordering step `s0_branch_ordering` (same snapshot, `SchoenSelectedGeometryBranchOrdering.lean`).
The G32 statements are typed on the concrete family `b65z_SharedFamily` and on `g32p_Supplier`;
here the cover is any `GaloisCurveCover G n` and the character data any `SupplierChartData G`.
The exponent list is the cover's own double-coset list
`papersExpsList S.H S.χ (List.ofFn D.root)`. It equals the chart list
`supplier_chart_exponents S` whenever the roots are conjugate, entry by entry, to the chart's
class list (`supplierChart_exponents_eq_of_isConj`). Every exponent of an involution is `m/2`
(`papersExpsList_two_mul_of_sq`).
-/

noncomputable section
set_option maxHeartbeats 400000
open Manifold HodgeLean.Papers
open scoped ContDiff
namespace HodgeLean.Foundations.Program

/-- Summing a weight over the exponent list of a tuple, read back in `ZMod m`, is the sum of the
weights of the local exponent multisets.
Source: G34 v1.5, §4, paragraph after Definition 4.1 (the points of `C/H'` over `p_j`
correspond to `H' \ G / ⟨g_j⟩`); definitions `papersExpsList`, `papersExpsTuple`. -/
theorem papersExpsList_weight_sum {G : Type} [Group G] [Finite G] {m n : ℕ} [NeZero m]
    (H : Subgroup G) (χ : H →* Multiplicative (ZMod m)) (g : Fin n → G) (w : ZMod m → ℝ) :
    (((papersExpsList H χ (List.ofFn g)).map (fun a : ℕ ↦ (a : ZMod m))).map w).sum =
      ∑ i, ((papersExps H χ (g i)).map w).sum := by
  rw [List.map_map, papersExpsList, ← Multiset.sum_coe, ← Multiset.map_coe,
    Multiset.coe_toList, Multiset.map_map]
  have hc : (w ∘ fun a : ℕ ↦ (a : ZMod m)) ∘ ZMod.val = w := by
    funext a
    simp only [Function.comp_apply, ZMod.natCast_zmod_val]
  rw [hc, papersExpsTuple]
  let φ : Multiset (ZMod m) →+ ℝ :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom w)
  have hφ (M : Multiset (ZMod m)) : φ M = (M.map w).sum := rfl
  rw [← hφ, map_list_sum, List.map_map, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The residual branch indices of a tuple can be ordered by its literal exponent list.
Source: G34 v1.5, §4, paragraph after Definition 4.1; general form of G32's
`s0_branch_ordering` (g32-lean v1.0.1, `SchoenSelectedGeometryBranchOrdering.lean`), with the
tuple's own exponent list in place of the class-list exponents. -/
theorem papersExpsList_branch_ordering {G : Type} [Group G] [Finite G] {m n : ℕ} [NeZero m]
    (H : Subgroup G) (χ : H →* Multiplicative (ZMod m)) (g : Fin n → G) :
    ∃ e : Fin (papersExpsList H χ (List.ofFn g)).length ≃ s0_BranchIndex H χ g,
      ∀ i, s0_branchLabel H χ g (e i) = ((papersExpsList H χ (List.ofFn g))[i] : ZMod m) := by
  classical
  let _ := Fintype.ofFinite (s0_BranchIndex H χ g)
  let L := papersExpsList H χ (List.ofFn g)
  let l := L.map (fun a : ℕ ↦ (a : ZMod m))
  have hv (a : s0_BranchIndex H χ g) : s0_branchLabel H χ g a ≠ 0 := a.property
  have hl (b : ZMod m) (hb : b ∈ l) : b ≠ 0 := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    change a ∈ papersExpsList H χ (List.ofFn g) at ha
    rw [papersExpsList, Multiset.mem_toList] at ha
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
    simpa only [ZMod.natCast_zmod_val] using papersExpsTuple_ne_zero H χ (List.ofFn g) z hz
  have hs (w : ZMod m → ℝ) (hw : w 0 = 0) :
      ∑ a : s0_BranchIndex H χ g, w (s0_branchLabel H χ g a) = (l.map w).sum := by
    rw [s0_branchIndex_weight H χ g w hw]
    exact (papersExpsList_weight_sum H χ g w).symm
  obtain ⟨e, he⟩ := s0_label_enumeration (s0_branchLabel H χ g) l hv hl hs
  let d : Fin L.length ≃ Fin l.length := finCongr (List.length_map ..).symm
  refine ⟨d.trans e, fun i ↦ ?_⟩
  have hh := he (d i)
  simpa [l, d] using hh

/-- Residual branch generators of a supplier chart on a Galois curve cover follow a given
enumeration `L` of the cover's exponent list.
Source: G34 v1.5, §4.1 and Lemma 4.3 (Schoen's branch data of `C/ker χ → C/H'`); Schoen (1988),
§1; general form of G32's `s0_branch_enumeration` (g32-lean v1.0.1,
`SchoenSelectedGeometryBranchEnumeration.lean:19`). -/
theorem supplierChart_branch_enumeration_of_eq {G : Type} [Group G] [Finite G] {n : ℕ}
    (D : G34Native.GaloisCurveCover G n) (S : SupplierChartData G)
    [ChartedSpace ℂ (rsq_Quot S.χ.ker D.C)] [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker D.C)]
    (hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj S.χ.ker D.C))
    (hA : ∀ a : S.H ⧸ S.χ.ker, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun z : rsq_Quot S.χ.ker D.C ↦ a • z))
    (L : List ℕ) (hL : papersExpsList S.H S.χ (List.ofFn D.root) = L) :
    ∃ (y : Fin L.length → rsq_Quot S.χ.ker D.C) (r : Fin L.length → S.H ⧸ S.χ.ker),
      Function.Injective (fun i ↦ rsq_coarsen S.χ.ker (y i)) ∧
      (∀ i, b4_IsRotGen ℂ (y i) (r i) ∧
        QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective (r i) =
          Multiplicative.ofAdd (L[i] : ZMod S.m)) ∧
      (∀ z, MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
        ∃ i, rsq_coarsen S.χ.ker z = rsq_coarsen S.χ.ker (y i)) := by
  classical
  subst hL
  let C := D.C
  choose x hx hrot using D.rotation
  obtain ⟨hi, hc⟩ := s0_branch_representatives D.holomorphic_action S.H S.χ D.map D.galois
    D.branch D.branch_injective x hx D.root hrot D.unramified_elsewhere
  obtain ⟨d, hd⟩ := papersExpsList_branch_ordering S.H S.χ D.root
  let y := fun i ↦ rsq_proj S.χ.ker C (s0_branchLift S.H S.χ D.root x (d i))
  let r := fun i ↦ (QuotientGroup.mk
    (papersLocalMonodromy S.H (D.root (d i).val.1) (d i).val.2) : S.H ⧸ S.χ.ker)
  refine ⟨y, r, ?_, ?_, ?_⟩
  · exact hi.comp d.injective
  · intro i
    refine ⟨?_, ?_⟩
    · exact s0_residual_rotation (fun h : S.H ↦ D.holomorphic_action h) S.χ.ker hq hA _ _
        (g32y_papers_monodromy_rotGen (Module.finrank_self ℂ) D.holomorphic_action S.H _ _
          (hrot (d i).val.1) (d i).val.2)
    · change S.χ (papersLocalMonodromy S.H (D.root (d i).val.1) (d i).val.2) = _
      exact congrArg Multiplicative.ofAdd (hd i)
  · intro z
    induction z using Quotient.inductionOn' with
    | h z =>
      change MulAction.stabilizer (S.H ⧸ S.χ.ker) (rsq_proj S.χ.ker C z) ≠ ⊥ ↔
        ∃ i, rsq_proj S.H C z = rsq_coarsen S.χ.ker (y i)
      rw [hc z]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨d.symm a, ?_⟩
        simpa only [y, rsq_coarsen_mk, d.apply_symm_apply] using ha
      · rintro ⟨i, hi⟩
        exact ⟨d i, hi⟩

/-- The double-coset exponent list of a tuple conjugate, entry by entry, to the chart's class
list is the chart's exponent list.
Source: G34 v1.5, Lemma 4.2 (`lem:classdatum`: the exponents depend only on the classes
`𝒞_j`); `HodgeLean.SupplierClassData.exponents_invariant`. -/
theorem supplierChart_exponents_eq_of_isConj {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (gs : List G) (hc : List.Forall₂ IsConj gs S.classList) :
    papersExpsList S.H S.χ gs = supplier_chart_exponents S := by
  unfold supplier_chart_exponents papersExpsList
  rw [HodgeLean.SupplierClassData.exponents_invariant S.H S.χ gs S.classList S.classList hc
    (List.Perm.refl _)]

/-- Every exponent of a tuple of involutions is `m/2`: a nonzero exponent `a` with `2a ≡ 0`
modulo `m` satisfies `2a = m`.
Source: G34 v1.5, §4.1, paragraph after the proof of Lemma 4.3 ("every local monodromy is an
involution, so every branch point of every supplier cover has exponent `m/2`"). -/
theorem papersExpsList_two_mul_of_sq {G : Type} [Group G] [Finite G] {m : ℕ} [NeZero m]
    (H : Subgroup G) (χ : H →* Multiplicative (ZMod m)) (gs : List G)
    (hsq : ∀ g ∈ gs, g * g = 1) : ∀ a ∈ papersExpsList H χ gs, 2 * a = m := by
  classical
  have htuple : ∀ z ∈ papersExpsTuple H χ gs, z + z = 0 := by
    induction gs with
    | nil => simp [papersExpsTuple]
    | cons g gs ih =>
      intro z hz
      rw [papersExpsTuple_cons, Multiset.mem_add] at hz
      rcases hz with hz | hz
      · have hg : g * g = 1 := hsq g List.mem_cons_self
        simp only [papersExps, Multiset.mem_filter, Multiset.mem_map] at hz
        obtain ⟨⟨q, -, rfl⟩, -⟩ := hz
        have hsq' : papersLocalMonodromy H g q * papersLocalMonodromy H g q = 1 := by
          apply Subtype.ext
          simp only [Subgroup.coe_mul, Subgroup.coe_one, papersLocalMonodromy]
          set k := Function.minimalPeriod (g • ·) q.out
          set x := q.out.out
          have hk : g ^ k * g ^ k = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, sq, hg, one_pow]
          calc x⁻¹ * g ^ k * x * (x⁻¹ * g ^ k * x) = x⁻¹ * (g ^ k * g ^ k) * x := by group
            _ = 1 := by rw [hk, mul_one, inv_mul_cancel]
        rw [← toAdd_mul, ← map_mul, hsq', map_one, toAdd_one]
      · exact ih (fun g' hg' ↦ hsq g' (List.mem_cons_of_mem _ hg')) z hz
  intro a ha
  rw [papersExpsList, Multiset.mem_toList, Multiset.mem_map] at ha
  obtain ⟨z, hz, rfl⟩ := ha
  have hz0 : z ≠ 0 := papersExpsTuple_ne_zero H χ gs z hz
  have hpos : 0 < z.val := ZMod.val_pos.mpr hz0
  have hlt : z.val < m := ZMod.val_lt z
  have hdvd : m ∣ 2 * z.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat,
      two_mul]
    exact htuple z hz
  obtain ⟨k, hk⟩ := hdvd
  rcases k with _ | _ | k
  · omega
  · omega
  · nlinarith

/-- The analytic binders of `supplierChart_branch_enumeration_of_eq` are jointly satisfiable on
every Galois curve cover: `C/ker χ` carries a Riemann-surface structure for which the projection and
the residual action of `H'/ker χ` are holomorphic. Source: Miranda, *Algebraic Curves and Riemann
Surfaces*, Ch. III, Theorem 3.4 and §3 (citation not checked against the text);
`rsq_exists_manifold`, `rsq_contMDiff_of_comp`. -/
theorem supplierChart_branch_binders_exist {G : Type} [Group G] [Finite G] {n : ℕ}
    (D : G34Native.GaloisCurveCover G n) (S : SupplierChartData G) :
    ∃ cs : ChartedSpace ℂ (rsq_Quot S.χ.ker D.C), letI := cs
      IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker D.C) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj S.χ.ker D.C) ∧
      ∀ a : S.H ⧸ S.χ.ker, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun z : rsq_Quot S.χ.ker D.C ↦ a • z) := by
  have : FaithfulSMul S.χ.ker D.C :=
    ⟨fun h ↦ Subtype.ext (Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul h))⟩
  have hH : ∀ g : S.χ.ker, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : D.C ↦ g • x) :=
    fun g ↦ D.holomorphic_action ((g : S.H) : G)
  obtain ⟨cs, hman, hq⟩ := rsq_exists_manifold (Module.finrank_self ℂ) hH
  letI := cs
  have := hman
  refine ⟨cs, hman, hq, fun a ↦ ?_⟩
  induction a using QuotientGroup.induction_on with
  | H h =>
    apply rsq_contMDiff_of_comp (Module.finrank_self ℂ) hH hq
    exact hq.comp (D.holomorphic_action (h : G))

end HodgeLean.Foundations.Program
