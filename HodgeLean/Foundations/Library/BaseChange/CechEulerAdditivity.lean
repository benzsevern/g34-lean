module

public import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszulDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModuleSheafAffSES
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.AffineExactSequenceSections
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-! # Additivity of ordered Čech Euler values in short exact sequences

For a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of quasi-coherent modules on a separated scheme
over a field and an ordered affine cover, the Čech cochains form a short exact sequence of
complexes (`toOModulePresheafAffSES`). The connecting maps of the port
(`OModulePresheaf.AffSES.exists_connectingHom`) give one half of the exactness of the long exact
sequence; the other half (composites vanish, exactness at the middle term in positive degree) is
shown here. The alternating sum of dimensions of an exact sequence of finite-dimensional spaces
ending in zero vanishes (`euler_les`), which gives `orderedCechEulerShortExact_of_les`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy (HasOrderedCechEulerValue)
open HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszul (OrderedCechEulerShortExact)
open AlgebraicCurves.Cohomology.Sheaves.Proofs
open OModulePresheaf_AffSES_exists_connectingHom.AlgebraicGeometry.OModulePresheaf

namespace HodgeLean.Foundations.Library.BaseChange.CechEulerAdditivity

universe u

section LinearAlgebra

variable {k : Type u} [Field k]

/-- Rank-nullity in `ℤ`. -/
theorem finrank_eq_range_add_ker {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [Module.Finite k V] (g : V →ₗ[k] W) :
    (finrank k V : ℤ) = finrank k (LinearMap.range g) + finrank k (LinearMap.ker g) := by
  exact_mod_cast (LinearMap.finrank_range_add_finrank_ker g).symm

/-- The middle term of an exact sequence `U → V → W` of vector spaces with finite ends is finite. -/
theorem finite_of_range_eq_ker {U V W : Type u} [AddCommGroup U] [Module k U] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] [Module.Finite k U] [Module.Finite k W]
    (g : U →ₗ[k] V) (h : V →ₗ[k] W) (hgh : LinearMap.range g = LinearMap.ker h) :
    Module.Finite k V := by
  refine ⟨(⊤ : Submodule k V).fg_of_fg_map_of_fg_inf_ker h ?_ ?_⟩
  · exact IsNoetherian.noetherian _
  · rw [top_inf_eq, ← hgh]
    exact Module.Finite.iff_fg.mp inferInstance

/-- The middle term of an exact sequence `U → V → W` with zero ends is zero. -/
theorem subsingleton_of_range_eq_ker {U V W : Type u} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Subsingleton U] [Subsingleton W]
    (g : U →ₗ[k] V) (h : V →ₗ[k] W) (hgh : LinearMap.range g = LinearMap.ker h) :
    Subsingleton V := by
  have hmem : ∀ x : V, x ∈ LinearMap.range g := fun x => by
    rw [hgh]
    exact LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
  refine ⟨fun x y => ?_⟩
  obtain ⟨u, rfl⟩ := hmem x
  obtain ⟨u', rfl⟩ := hmem y
  rw [Subsingleton.elim u u']

/-- A linear map into a zero space has range of dimension zero. -/
theorem finrank_range_of_subsingleton {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Subsingleton W] (g : V →ₗ[k] W) :
    finrank k (LinearMap.range g) = 0 := by
  haveI : Subsingleton (LinearMap.range g) := ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
  exact Module.finrank_zero_of_subsingleton

/-- A truncated alternating sum does not change when the tail terms vanish. -/
theorem sum_range_eq_of_tail_zero {g : ℕ → ℤ} {N L : ℕ} (hNL : N ≤ L)
    (hg : ∀ q ≥ N, g q = 0) :
    ∑ q ∈ Finset.range L, g q = ∑ q ∈ Finset.range N, g q := by
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr hNL) ?_
  intro q _ hqN
  exact hg q (Nat.le_of_not_lt fun h => hqN (Finset.mem_range.mpr h))

/-- The Euler count of a long exact sequence
`0 → A₀ → B₀ → C₀ → A 0 → B 0 → C 0 → A 1 → ⋯` of vector spaces with finite `A` and `B` terms:
the `C` terms are finite, and once `A N = 0` the truncated Euler sum of the `C` terms is the
difference of those of the `B` and `A` terms.
Source: Stacks Project (2026), §33.33, Lemma 33.33.2 (additivity of Euler characteristics in
long exact sequences), citation not checked against the text. -/
theorem euler_les
    {A₀ B₀ C₀ : Type u} [AddCommGroup A₀] [Module k A₀] [AddCommGroup B₀] [Module k B₀]
    [AddCommGroup C₀] [Module k C₀]
    {A B C : ℕ → Type u} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)] [∀ q, AddCommGroup (C q)]
    [∀ q, Module k (C q)]
    [Module.Finite k A₀] [Module.Finite k B₀] [∀ q, Module.Finite k (A q)]
    [∀ q, Module.Finite k (B q)]
    (a₀ : A₀ →ₗ[k] B₀) (b₀ : B₀ →ₗ[k] C₀) (c₀ : C₀ →ₗ[k] A 0)
    (a : ∀ q, A q →ₗ[k] B q) (b : ∀ q, B q →ₗ[k] C q) (c : ∀ q, C q →ₗ[k] A (q + 1))
    (ha₀ : LinearMap.ker a₀ = ⊥) (hb₀ : LinearMap.range a₀ = LinearMap.ker b₀)
    (hc₀ : LinearMap.range b₀ = LinearMap.ker c₀)
    (ha₁ : LinearMap.range c₀ = LinearMap.ker (a 0))
    (hb : ∀ q, LinearMap.range (a q) = LinearMap.ker (b q))
    (hc : ∀ q, LinearMap.range (b q) = LinearMap.ker (c q))
    (ha : ∀ q, LinearMap.range (c q) = LinearMap.ker (a (q + 1))) :
    Module.Finite k C₀ ∧ (∀ q, Module.Finite k (C q)) ∧
      ∀ N, Subsingleton (A N) →
        (finrank k C₀ : ℤ) + ∑ q ∈ Finset.range N, (-1 : ℤ) ^ (q + 1) * (finrank k (C q) : ℤ) =
          ((finrank k B₀ : ℤ) +
              ∑ q ∈ Finset.range N, (-1 : ℤ) ^ (q + 1) * (finrank k (B q) : ℤ)) -
            ((finrank k A₀ : ℤ) +
              ∑ q ∈ Finset.range N, (-1 : ℤ) ^ (q + 1) * (finrank k (A q) : ℤ)) := by
  have hC₀ : Module.Finite k C₀ := finite_of_range_eq_ker b₀ c₀ hc₀
  have hC : ∀ q, Module.Finite k (C q) := fun q => finite_of_range_eq_ker (b q) (c q) (hc q)
  refine ⟨hC₀, hC, ?_⟩
  have dA₀ : (finrank k A₀ : ℤ) = finrank k (LinearMap.range a₀) := by
    rw [finrank_eq_range_add_ker a₀, ha₀, finrank_bot, Nat.cast_zero, add_zero]
  have dB₀ : (finrank k B₀ : ℤ) =
      finrank k (LinearMap.range b₀) + finrank k (LinearMap.range a₀) := by
    rw [finrank_eq_range_add_ker b₀, ← hb₀]
  have dC₀ : (finrank k C₀ : ℤ) =
      finrank k (LinearMap.range c₀) + finrank k (LinearMap.range b₀) := by
    rw [finrank_eq_range_add_ker c₀, ← hc₀]
  have dA₁ : (finrank k (A 0) : ℤ) =
      finrank k (LinearMap.range (a 0)) + finrank k (LinearMap.range c₀) := by
    rw [finrank_eq_range_add_ker (a 0), ← ha₁]
  have dB : ∀ q, (finrank k (B q) : ℤ) =
      finrank k (LinearMap.range (b q)) + finrank k (LinearMap.range (a q)) := fun q => by
    rw [finrank_eq_range_add_ker (b q), ← hb q]
  have dC : ∀ q, (finrank k (C q) : ℤ) =
      finrank k (LinearMap.range (c q)) + finrank k (LinearMap.range (b q)) := fun q => by
    haveI := hC q
    rw [finrank_eq_range_add_ker (c q), ← hc q]
  have dA : ∀ q, (finrank k (A (q + 1)) : ℤ) =
      finrank k (LinearMap.range (a (q + 1))) + finrank k (LinearMap.range (c q)) := fun q => by
    rw [finrank_eq_range_add_ker (a (q + 1)), ← ha q]
  have key : ∀ N, ((finrank k C₀ : ℤ) +
      ∑ q ∈ Finset.range (N + 1), (-1 : ℤ) ^ (q + 1) * (finrank k (C q) : ℤ)) -
      (((finrank k B₀ : ℤ) +
        ∑ q ∈ Finset.range (N + 1), (-1 : ℤ) ^ (q + 1) * (finrank k (B q) : ℤ)) -
      ((finrank k A₀ : ℤ) +
        ∑ q ∈ Finset.range (N + 1), (-1 : ℤ) ^ (q + 1) * (finrank k (A q) : ℤ))) =
      (-1 : ℤ) ^ (N + 1) * (finrank k (LinearMap.range (c N)) : ℤ) := by
    intro N
    induction N with
    | zero =>
      simp only [zero_add, Finset.sum_range_one]
      rw [dC₀, dB₀, dA₀, dC 0, dB 0, dA₁]
      ring
    | succ N ih =>
      rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1),
        Finset.sum_range_succ _ (N + 1)]
      rw [dC (N + 1), dB (N + 1), dA N]
      linear_combination ih
  intro N hN
  cases N with
  | zero =>
    have h0 : (finrank k (LinearMap.range c₀) : ℤ) = 0 := by
      exact_mod_cast finrank_range_of_subsingleton c₀
    rw [Finset.sum_range_zero, Finset.sum_range_zero, Finset.sum_range_zero, dC₀, dB₀, dA₀, h0]
    ring
  | succ M =>
    have h0 : (finrank k (LinearMap.range (c M)) : ℤ) = 0 := by
      exact_mod_cast finrank_range_of_subsingleton (c M)
    have hkey := key M
    rw [h0, mul_zero] at hkey
    linarith

end LinearAlgebra

section LongExactSequence

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} [IsSeparated f]
  {F₁ F₂ F₃ : OModulePresheaf f} (S : OModulePresheaf.AffSES F₁ F₂ F₃)
  (K : X.OrderedAffineCover)

/-- The connecting map vanishes on the image of cocycles of the middle term. -/
theorem delta0_kerMap_proj (i : ℕ) (y : LinearMap.ker (F₂.d K i)) :
    LES.delta0 K S i (S.proj.kerMap K i y) = 0 := by
  obtain ⟨k₀, f₀, hδ, -, -, hany⟩ := LES.delta0_spec K S i (S.proj.kerMap K i y)
  obtain ⟨h, hh⟩ := hany y.1 rfl
  rw [hδ]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ((LES.mem_comap_range_iff K _).mpr ⟨h, ?_⟩)
  apply (LES.cochain_ses K S (i + 1)).1
  rw [hh, LinearMap.mem_ker.mp y.2, zero_add]

/-- The inclusion kills the image of the connecting map. -/
theorem inc_HSuccMap_delta0 (i : ℕ) (z : LinearMap.ker (F₃.d K i)) :
    S.inc.HSuccMap K i (LES.delta0 K S i z) = 0 := by
  obtain ⟨k₀, f₀, hδ, -, hk₀, -⟩ := LES.delta0_spec K S i z
  rw [hδ, OModulePresheaf.AffHom.HSuccMap_mk]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((LES.mem_comap_range_iff K _).mpr ⟨f₀, hk₀.symm⟩)

/-- The projection kills the image of the inclusion in positive degree. -/
theorem proj_HSuccMap_inc_HSuccMap (i : ℕ) (x : F₁.HSucc K i) :
    S.proj.HSuccMap K i (S.inc.HSuccMap K i x) = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [OModulePresheaf.AffHom.HSuccMap_mk, OModulePresheaf.AffHom.HSuccMap_mk]
  have hz : S.inc.cochainMap K (i + 1) z.1 ∈ LinearMap.ker (S.proj.cochainMap K (i + 1)) := by
    rw [← (LES.cochain_ses K S (i + 1)).2.2]
    exact ⟨z.1, rfl⟩
  refine (Submodule.Quotient.mk_eq_zero _).mpr ((LES.mem_comap_range_iff K _).mpr ⟨0, ?_⟩)
  rw [map_zero]
  exact (LinearMap.mem_ker.mp hz).symm

/-- Exactness at the middle term in positive degree. -/
theorem ker_proj_HSuccMap_le (i : ℕ) :
    LinearMap.ker (S.proj.HSuccMap K i) ≤ LinearMap.range (S.inc.HSuccMap K i) := by
  intro x hx
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.mem_ker, OModulePresheaf.AffHom.HSuccMap_mk] at hx
  obtain ⟨w, hw⟩ := (LES.mem_comap_range_iff K _).mp ((Submodule.Quotient.mk_eq_zero _).mp hx)
  obtain ⟨w', hw'⟩ := (LES.cochain_ses K S i).2.1 w
  have hker : z.1 - F₂.d K i w' ∈ LinearMap.ker (S.proj.cochainMap K (i + 1)) := by
    rw [LinearMap.mem_ker, map_sub,
      ← LinearMap.comp_apply (S.proj.cochainMap K (i + 1)) (F₂.d K i),
      OModulePresheaf.AffHom.cochainMap_comp_d, LinearMap.comp_apply, hw', hw]
    exact sub_self _
  have hrange : z.1 - F₂.d K i w' ∈ LinearMap.range (S.inc.cochainMap K (i + 1)) := by
    rw [(LES.cochain_ses K S (i + 1)).2.2]
    exact hker
  obtain ⟨y, hy⟩ := hrange
  have hy0 : F₁.d K (i + 1) y = 0 := by
    apply (LES.cochain_ses K S (i + 1 + 1)).1
    rw [map_zero, ← LinearMap.comp_apply (S.inc.cochainMap K (i + 1 + 1)) (F₁.d K (i + 1)),
      OModulePresheaf.AffHom.cochainMap_comp_d, LinearMap.comp_apply, hy, map_sub,
      LES.d_d_apply, LinearMap.mem_ker.mp z.2, sub_zero]
  refine ⟨Submodule.Quotient.mk ⟨y, hy0⟩, ?_⟩
  rw [OModulePresheaf.AffHom.HSuccMap_mk]
  refine (Submodule.Quotient.eq _).mpr ((LES.mem_comap_range_iff K _).mpr ⟨-w', ?_⟩)
  change F₂.d K i (-w') = S.inc.cochainMap K (i + 1) y - z.1
  rw [hy, map_neg]
  abel

/-- The connecting map vanishes on the image of the projection in positive degree. -/
theorem delta_HSuccMap_proj (i : ℕ) (x : F₂.HSucc K i) :
    LES.delta K S i (S.proj.HSuccMap K i x) = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [OModulePresheaf.AffHom.HSuccMap_mk, LES.delta_mk]
  exact delta0_kerMap_proj S K (i + 1) y

/-- Exactness at the zeroth cohomology of the quotient. -/
theorem range_H0Map_proj_eq_ker_delta0 :
    LinearMap.range (S.proj.H0Map K) = LinearMap.ker (LES.delta0 K S 0) := by
  refine le_antisymm ?_ (LES.ker_delta0_le_range K S 0)
  rintro _ ⟨y, rfl⟩
  exact LinearMap.mem_ker.mpr (delta0_kerMap_proj S K 0 y)

/-- Exactness at the first cohomology of the submodule. -/
theorem range_delta0_eq_ker_inc :
    LinearMap.range (LES.delta0 K S 0) = LinearMap.ker (S.inc.HSuccMap K 0) := by
  refine le_antisymm ?_ (LES.ker_HSuccMap_zero_le_range_delta0 K S)
  rintro _ ⟨z, rfl⟩
  exact LinearMap.mem_ker.mpr (inc_HSuccMap_delta0 S K 0 z)

/-- Exactness at the middle term in positive degree, as an equality. -/
theorem range_inc_HSuccMap_eq_ker_proj (i : ℕ) :
    LinearMap.range (S.inc.HSuccMap K i) = LinearMap.ker (S.proj.HSuccMap K i) := by
  refine le_antisymm ?_ (ker_proj_HSuccMap_le S K i)
  rintro _ ⟨x, rfl⟩
  exact LinearMap.mem_ker.mpr (proj_HSuccMap_inc_HSuccMap S K i x)

/-- Exactness at the positive-degree cohomology of the quotient. -/
theorem range_proj_HSuccMap_eq_ker_delta (i : ℕ) :
    LinearMap.range (S.proj.HSuccMap K i) = LinearMap.ker (LES.delta K S i) := by
  refine le_antisymm ?_ (LES.ker_delta_le_range K S i)
  rintro _ ⟨x, rfl⟩
  exact LinearMap.mem_ker.mpr (delta_HSuccMap_proj S K i x)

/-- Exactness at the cohomology of the submodule in degree at least two. -/
theorem range_delta_eq_ker_inc (i : ℕ) :
    LinearMap.range (LES.delta K S i) = LinearMap.ker (S.inc.HSuccMap K (i + 1)) := by
  refine le_antisymm ?_ (LES.ker_HSuccMap_succ_le_range_delta K S i)
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LES.delta_mk]
  exact LinearMap.mem_ker.mpr (inc_HSuccMap_delta0 S K (i + 1) z)

end LongExactSequence

/-- Euler values are additive in short exact sequences of quasi-coherent modules on one ordered
affine cover of a separated scheme over a field. Source: Stacks Project (2026), Lemma 30.2.6 (Tag
01XD) and §33.33, Lemma 33.33.2, citation not checked against the text. -/
theorem orderedCechEulerShortExact_of_les : OrderedCechEulerShortExact.{u} := by
  intro k _ X f _ S hS _ h₂ h₃ K χ₁ χ₂ hχ₁ hχ₂
  haveI := h₂
  haveI := h₃
  let T := Scheme.Modules.toOModulePresheafAffSES f S hS
  obtain ⟨hA0, hA, N₁, hN₁, hv₁⟩ := hχ₁
  obtain ⟨hB0, hB, N₂, hN₂, hv₂⟩ := hχ₂
  haveI := hA0
  haveI := hB0
  haveI : ∀ q, Module.Finite k ((Scheme.Modules.toOModulePresheaf f S.X₁).HSucc K q) := hA
  haveI : ∀ q, Module.Finite k ((Scheme.Modules.toOModulePresheaf f S.X₂).HSucc K q) := hB
  obtain ⟨hC0, hC, heul⟩ := euler_les
    (A := fun q => (Scheme.Modules.toOModulePresheaf f S.X₁).HSucc K q)
    (B := fun q => (Scheme.Modules.toOModulePresheaf f S.X₂).HSucc K q)
    (C := fun q => (Scheme.Modules.toOModulePresheaf f S.X₃).HSucc K q)
    (T.inc.H0Map K) (T.proj.H0Map K)
    (LES.delta0 K T 0)
    (fun q => T.inc.HSuccMap K q) (fun q => T.proj.HSuccMap K q)
    (fun q => LES.delta K T q)
    (LinearMap.ker_eq_bot.mpr (OModulePresheaf.AffSES.H0Map_inc_injective T K))
    (OModulePresheaf.AffSES.H0Map_range_inc_eq_ker_proj T K)
    (range_H0Map_proj_eq_ker_delta0 T K) (range_delta0_eq_ker_inc T K)
    (range_inc_HSuccMap_eq_ker_proj T K) (range_proj_HSuccMap_eq_ker_delta T K)
    (range_delta_eq_ker_inc T K)
  have hsub₁ : ∀ q ≥ max N₁ N₂,
      Subsingleton ((Scheme.Modules.toOModulePresheaf f S.X₁).HSucc K q) :=
    fun q hq => hN₁ q (le_trans (le_max_left _ _) hq)
  refine ⟨hC0, hC, max N₁ N₂, fun q hq => ?_, ?_⟩
  · haveI := hN₂ q (le_trans (le_max_right _ _) hq)
    haveI := hN₁ (q + 1) (le_trans (le_max_left N₁ N₂) (le_trans hq (Nat.le_succ q)))
    exact subsingleton_of_range_eq_ker (T.proj.HSuccMap K q) (LES.delta K T q)
      (range_proj_HSuccMap_eq_ker_delta T K q)
  · have hE := heul (max N₁ N₂) (hsub₁ _ le_rfl)
    have hs₁ : ∑ q ∈ Finset.range (max N₁ N₂), (-1 : ℤ) ^ (q + 1) *
          (finrank k ((Scheme.Modules.toOModulePresheaf f S.X₁).HSucc K q) : ℤ) =
        ∑ q ∈ Finset.range N₁, (-1 : ℤ) ^ (q + 1) *
          (finrank k ((Scheme.Modules.toOModulePresheaf f S.X₁).HSucc K q) : ℤ) := by
      refine sum_range_eq_of_tail_zero (le_max_left _ _) fun q hq => ?_
      haveI := hN₁ q hq
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
    have hs₂ : ∑ q ∈ Finset.range (max N₁ N₂), (-1 : ℤ) ^ (q + 1) *
          (finrank k ((Scheme.Modules.toOModulePresheaf f S.X₂).HSucc K q) : ℤ) =
        ∑ q ∈ Finset.range N₂, (-1 : ℤ) ^ (q + 1) *
          (finrank k ((Scheme.Modules.toOModulePresheaf f S.X₂).HSucc K q) : ℤ) := by
      refine sum_range_eq_of_tail_zero (le_max_right _ _) fun q hq => ?_
      haveI := hN₂ q hq
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
    rw [hs₁, hs₂] at hE
    linarith [hE, hv₁, hv₂]

#print axioms euler_les
#print axioms ker_proj_HSuccMap_le
#print axioms orderedCechEulerShortExact_of_les

end HodgeLean.Foundations.Library.BaseChange.CechEulerAdditivity
