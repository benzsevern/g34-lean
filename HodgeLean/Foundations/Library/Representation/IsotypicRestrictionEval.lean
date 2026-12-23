module

public import HodgeLean.Foundations.RepFoundations
public import HodgeLean.Foundations.Library.Representation.SimpleCharacterIndex
public import HodgeLean.Foundations.Library.Representation.SupplierSimpleSubrepresentations

@[expose] public section

/-! # Evaluation of a multiplicity space through a restriction map

Let `r : V → Y` be a surjective linear map out of a representation `V` of a finite group, and let
`ε`, `κ` be two group-ring elements acting on `V` by `ε_V = ∑ ε g • ρ g` and `κ_V`. Suppose that
`r ∘ ε_V = d • r` with `d ≠ 0`, that `ker r ⊆ ker ε_V`, and that `κ_V` descends along `r` to an
endomorphism `J` of `Y`. If on a simple `τ` the element `ε` has rank one and `κ` acts by the scalar
`c`, and every other simple representation is killed by `ε` or has a `κ`-scalar different from
`c`, then for a generator `x` of the line `ε_τ(τ)` the map `φ ↦ r (φ x)` identifies
`Hom_G(τ, V)` with the `c`-eigenspace of `J`. -/

noncomputable section

namespace HodgeLean.Foundations

open CategoryTheory
open scoped TensorProduct

namespace IsotypicRestrictionEval

/-- An equivariant map intertwines the actions of a group-ring element.
Source: Serre, *Linear representations of finite groups* (1977), §6.1 (the group algebra acts on
every representation, and `G`-maps are `ℂ[G]`-linear) (citation not checked against the text). -/
theorem groupRing_intertwine {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (σ : FDRep ℂ G) (φ : rfd_mult σ ρ) (a : G → ℂ) (y : σ) :
    φ.1 ((∑ g, a g • σ.ρ g) y) = (∑ g, a g • ρ g) (φ.1 y) := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  exact LinearMap.congr_fun (φ.2 g) y

/-- An equivariant map out of a simple representation that kills a nonzero vector is zero. Source:
Serre, *Linear representations of finite groups* (1977), §2.2 (Schur's lemma) (citation not checked
against the text); `supplier_simple_subrepresentation`. -/
theorem eq_zero_of_apply_eq_zero {G V : Type} [Group G] [Fintype G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) (σ : FDRep ℂ G) [Simple σ] (φ : rfd_mult σ ρ)
    (x : σ) (hx : x ≠ 0) (h : φ.1 x = 0) : φ = 0 := by
  let K : Subrepresentation σ.ρ :=
    ⟨LinearMap.ker φ.1, fun g v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← LinearMap.comp_apply, φ.2 g, LinearMap.comp_apply, hv, map_zero]⟩
  have hK : K.toSubmodule ≠ ⊥ := by
    intro h0
    have hmem : x ∈ K.toSubmodule := LinearMap.mem_ker.mpr h
    rw [h0, Submodule.mem_bot] at hmem
    exact hx hmem
  have htop := Program.G34Native.supplier_simple_subrepresentation σ K hK
  apply Subtype.ext
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ K.toSubmodule := htop ▸ Submodule.mem_top
  exact LinearMap.mem_ker.mp hv

/-- An equivariant map out of an isomorphic copy factors through the isomorphism.
Source: `FDRep.Iso.conj_ρ`. -/
theorem mem_range_of_iso {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (σ τ : FDRep ℂ G) (e : σ ≅ τ) (φ : rfd_mult σ ρ) (y : σ) :
    ∃ ψ : rfd_mult τ ρ, ∃ z : τ, ψ.1 z = φ.1 y := by
  let L := FDRep.isoToLinearEquiv e
  refine ⟨⟨φ.1 ∘ₗ (L.symm : τ →ₗ[ℂ] σ), fun g => ?_⟩, L y, ?_⟩
  · rw [FDRep.Iso.conj_ρ e g]
    refine LinearMap.ext fun z => ?_
    change φ.1 (L.symm (L (σ.ρ g (L.symm z)))) = ρ g (φ.1 (L.symm z))
    rw [LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (φ.2 g) (L.symm z)
  · change φ.1 (L.symm (L y)) = φ.1 y
    rw [LinearEquiv.symm_apply_apply]

end IsotypicRestrictionEval

open IsotypicRestrictionEval in
set_option maxHeartbeats 400000 in
/-- **Evaluation identifies a multiplicity space with an eigenspace of a quotient action.** With the
hypotheses of the module docstring, some `x ∈ τ` makes `φ ↦ r (φ x)` injective on `Hom_G(τ, V)` with
image the `c`-eigenspace `{y | J y = c • y}` of `J`. Source: Serre, *Linear representations of
finite groups* (1977), §2.6 (isotypic decomposition, `V = ⊕ τ ⊗ Hom_G(τ, V)`) and §2.2 (Schur's
lemma) (citation not checked against the text); `rfd_eval_surjective`,
`Module.End.eigenspaces_iSupIndep`. -/
theorem exists_eval_restrict_eigenspace
    {G V Y : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup Y] [Module ℂ Y]
    (ρ : Representation ℂ G V) (τ : FDRep ℂ G) [Simple τ]
    (r : V →ₗ[ℂ] Y) (J : Module.End ℂ Y) (ε κ : G → ℂ) (d c : ℂ) (hd : d ≠ 0)
    (hsurj : Function.Surjective r)
    (hrε : ∀ v, r ((∑ g, ε g • ρ g) v) = d • r v)
    (hker : ∀ v, r v = 0 → (∑ g, ε g • ρ g) v = 0)
    (hJ : ∀ v, J (r v) = r ((∑ g, κ g • ρ g) v))
    (hτκ : (∑ g, κ g • τ.ρ g) = c • LinearMap.id)
    (hτε : Module.finrank ℂ (LinearMap.range (∑ g, ε g • τ.ρ g)) = 1)
    (hother : ∀ σ : FDRep ℂ G, Simple σ → ¬ Nonempty (σ ≅ τ) →
      (∑ g, ε g • σ.ρ g) = 0 ∨ ∃ μ, μ ≠ c ∧ (∑ g, κ g • σ.ρ g) = μ • LinearMap.id) :
    ∃ x : τ, Function.Injective (fun φ : rfd_mult τ ρ => r (φ.1 x)) ∧
      ∀ y, J y = c • y ↔ ∃ φ : rfd_mult τ ρ, r (φ.1 x) = y := by
  classical
  set Eτ : Module.End ℂ τ := ∑ g, ε g • τ.ρ g with hEτ
  set Eρ : Module.End ℂ V := ∑ g, ε g • ρ g with hEρ
  set Kρ : Module.End ℂ V := ∑ g, κ g • ρ g with hKρ
  -- the square of `ε_V` is `d • ε_V`
  have hsq : ∀ v, Eρ (Eρ v) = d • Eρ v := by
    intro v
    have h0 : r (Eρ v - d • v) = 0 := by
      rw [map_sub, map_smul, hrε, sub_self]
    have h1 := hker _ h0
    rw [map_sub, map_smul, sub_eq_zero] at h1
    exact h1
  -- a generator of the line `ε_τ(τ)`
  obtain ⟨v₀, hv₀, hspan⟩ := finrank_eq_one_iff'.mp hτε
  obtain ⟨y₀, hy₀⟩ := LinearMap.mem_range.mp v₀.2
  set x₀ : τ := (v₀ : τ) with hx₀
  have hx₀ne : x₀ ≠ 0 := fun h => hv₀ (Subtype.ext h)
  have hy₀' : Eτ y₀ = x₀ := hy₀
  have hline : ∀ y : τ, ∃ a : ℂ, Eτ y = a • x₀ := by
    intro y
    obtain ⟨a, ha⟩ := hspan ⟨Eτ y, LinearMap.mem_range_self _ y⟩
    exact ⟨a, (congrArg Subtype.val ha).symm⟩
  let Φ : rfd_mult τ ρ →ₗ[ℂ] Y :=
    r ∘ₗ (LinearMap.applyₗ (R := ℂ) x₀) ∘ₗ (rfd_mult τ ρ).subtype
  have hΦ : ∀ φ, Φ φ = r (φ.1 x₀) := fun _ => rfl
  -- every `r (φ y)` lies in the range of `Φ`
  have hrange_τ : ∀ (φ : rfd_mult τ ρ) (y : τ), r (φ.1 y) ∈ LinearMap.range Φ := by
    intro φ y
    obtain ⟨a, ha⟩ := hline y
    refine ⟨(d⁻¹ * a) • φ, ?_⟩
    rw [hΦ]
    have h1 : d • r (φ.1 y) = r (Eρ (φ.1 y)) := (hrε _).symm
    rw [← groupRing_intertwine ρ τ φ ε y, ← hEτ, ha, map_smul, map_smul] at h1
    change r (((d⁻¹ * a) • φ.1) x₀) = r (φ.1 y)
    rw [LinearMap.smul_apply, map_smul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hd, one_smul]
  -- the range of `Φ` lies in the eigenspace
  have hΦeig : ∀ φ, Φ φ ∈ Module.End.eigenspace J c := by
    intro φ
    rw [Module.End.mem_eigenspace_iff, hΦ, hJ, ← groupRing_intertwine ρ τ φ κ x₀, hτκ,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, map_smul]
  -- the other eigenspaces
  let B : Submodule ℂ Y := ⨆ (μ : ℂ) (_ : μ ≠ c), Module.End.eigenspace J μ
  have hdisj : Disjoint (Module.End.eigenspace J c) B :=
    Module.End.eigenspaces_iSupIndep J c
  have hgen : ∀ (σ : FDRep ℂ G), Simple σ → ∀ (φ : rfd_mult σ ρ) (y : σ),
      r (φ.1 y) ∈ LinearMap.range Φ ⊔ B := by
    intro σ hσ φ y
    by_cases hiso : Nonempty (σ ≅ τ)
    · obtain ⟨e⟩ := hiso
      obtain ⟨ψ, z, hψ⟩ := mem_range_of_iso ρ σ τ e φ y
      rw [← hψ]
      exact Submodule.mem_sup_left (hrange_τ ψ z)
    · rcases hother σ hσ hiso with h0 | ⟨μ, hμ, hκμ⟩
      · have h1 : d • r (φ.1 y) = 0 := by
          rw [← hrε, ← groupRing_intertwine ρ σ φ ε y, h0, LinearMap.zero_apply, map_zero,
            map_zero]
        rw [smul_eq_zero] at h1
        rcases h1 with h1 | h1
        · exact absurd h1 hd
        · rw [h1]
          exact Submodule.zero_mem _
      · refine Submodule.mem_sup_right ?_
        have hmem : r (φ.1 y) ∈ Module.End.eigenspace J μ := by
          rw [Module.End.mem_eigenspace_iff, hJ, ← groupRing_intertwine ρ σ φ κ y, hκμ,
            LinearMap.smul_apply, LinearMap.id_apply, map_smul, map_smul]
        exact (le_iSup₂ (f := fun (ν : ℂ) (_ : ν ≠ c) => Module.End.eigenspace J ν) μ hμ) hmem
  -- every vector of `V` maps into `range Φ ⊔ B`
  have hall : ∀ v : V, r v ∈ LinearMap.range Φ ⊔ B := by
    intro v
    obtain ⟨t, rfl⟩ := rfd_eval_surjective (simpleCharacterRep G) ρ
      (fun σ hσ => simpleCharacterRep_covers G σ hσ) v
    rw [← Finset.univ_sum_single t, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    generalize t i = w
    induction w using TensorProduct.inductionOn with
    | tmul y φ =>
      rw [rfd_eval_single_tmul]
      exact hgen _ inferInstance φ y
    | add a b ha hb =>
      rw [Pi.single_add, map_add, map_add]
      exact Submodule.add_mem _ ha hb
  refine ⟨x₀, ?_, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · -- injectivity
    change Function.Injective Φ
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    rw [LinearMap.mem_ker, hΦ] at hφ
    have h1 : Eρ (φ.1 x₀) = 0 := hker _ hφ
    have h2 : Eρ (φ.1 x₀) = d • φ.1 x₀ := by
      rw [← hy₀', hEτ, groupRing_intertwine ρ τ φ ε y₀, ← hEρ, hsq]
    rw [h2, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 hd
    · exact eq_zero_of_apply_eq_zero ρ τ φ x₀ hx₀ne h1
  · -- the eigenspace lies in the range
    replace hy : y ∈ Module.End.eigenspace J c := Module.End.mem_eigenspace_iff.mpr hy
    obtain ⟨v, rfl⟩ := hsurj y
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hall v)
    have hbeig : b ∈ Module.End.eigenspace J c := by
      have : b = r v - a := by rw [← hab, add_sub_cancel_left]
      rw [this]
      obtain ⟨φ, rfl⟩ := ha
      exact Submodule.sub_mem _ hy (hΦeig φ)
    have hb0 : b = 0 := (Submodule.disjoint_def.mp hdisj) b hbeig hb
    obtain ⟨φ, hφ⟩ := ha
    refine ⟨φ, ?_⟩
    rw [← hΦ, hφ, ← hab, hb0, add_zero]
  · rintro ⟨φ, rfl⟩
    exact Module.End.mem_eigenspace_iff.mp (hΦeig φ)

open IsotypicRestrictionEval in
set_option maxHeartbeats 400000 in
/-- `exists_eval_restrict_eigenspace` with the image stated as membership in the eigenspace.
Source: `exists_eval_restrict_eigenspace`, `Module.End.mem_eigenspace_iff`. -/
theorem exists_eval_restrict_eigenspace_mem
    {G V Y : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup Y] [Module ℂ Y]
    (ρ : Representation ℂ G V) (τ : FDRep ℂ G) [Simple τ]
    (r : V →ₗ[ℂ] Y) (J : Module.End ℂ Y) (ε κ : G → ℂ) (d c : ℂ) (hd : d ≠ 0)
    (hsurj : Function.Surjective r)
    (hrε : ∀ v, r ((∑ g, ε g • ρ g) v) = d • r v)
    (hker : ∀ v, r v = 0 → (∑ g, ε g • ρ g) v = 0)
    (hJ : ∀ v, J (r v) = r ((∑ g, κ g • ρ g) v))
    (hτκ : (∑ g, κ g • τ.ρ g) = c • LinearMap.id)
    (hτε : Module.finrank ℂ (LinearMap.range (∑ g, ε g • τ.ρ g)) = 1)
    (hother : ∀ σ : FDRep ℂ G, Simple σ → ¬ Nonempty (σ ≅ τ) →
      (∑ g, ε g • σ.ρ g) = 0 ∨ ∃ μ, μ ≠ c ∧ (∑ g, κ g • σ.ρ g) = μ • LinearMap.id) :
    ∃ x : τ, Function.Injective (fun φ : rfd_mult τ ρ => r (φ.1 x)) ∧
      ∀ y, y ∈ Module.End.eigenspace J c ↔ ∃ φ : rfd_mult τ ρ, r (φ.1 x) = y := by
  obtain ⟨x, hinj, hrange⟩ := exists_eval_restrict_eigenspace ρ τ r J ε κ d c hd hsurj hrε hker
    hJ hτκ hτε hother
  exact ⟨x, hinj, fun y => Module.End.mem_eigenspace_iff.trans (hrange y)⟩

open IsotypicRestrictionEval in
set_option maxHeartbeats 400000 in
/-- **Base-change form of `exists_eval_restrict_eigenspace`.** The restriction map and the quotient
action are complexifications `r = i_ℂ`, `J = (J₀)_ℂ` of rational maps `i : V₀ → Y₀`, `J₀ : Y₀ → Y₀`,
and the group-ring sums of `ε`, `κ` on `ℂ ⊗ V₀` are complexifications of rational endomorphisms
`E₀`, `K₀`. With `i ∘ E₀ = d • i`, `E₀ = s₀ ∘ i`, `i ∘ s₀ = d • id` and `J₀ ∘ i = i ∘ K₀`, some
`x ∈ τ` makes `φ ↦ i_ℂ (φ x)` injective on `Hom_G(τ, ℂ ⊗ V₀)` with image the `c`-eigenspace of
`(J₀)_ℂ`. The image clause is stated on `(J₀)_ℂ` itself, so a caller with a Weil action `W` passes
`J₀ := W.J` and reads the clause as membership in `W`'s eigenspaces over `W`'s own carrier. Source:
Serre, *Linear representations of finite groups* (1977), §2.6 and §2.2 (citation not checked against
the text); `exists_eval_restrict_eigenspace_mem`, `LinearMap.baseChange_comp`. -/
theorem exists_eval_restrict_eigenspace'
    {G V₀ Y₀ : Type} [Group G] [Fintype G]
    [AddCommGroup V₀] [Module ℚ V₀] [FiniteDimensional ℂ (ℂ ⊗[ℚ] V₀)]
    [AddCommGroup Y₀] [Module ℚ Y₀]
    (ρ : Representation ℂ G (ℂ ⊗[ℚ] V₀)) (τ : FDRep ℂ G) [Simple τ]
    (i : V₀ →ₗ[ℚ] Y₀) (s₀ : Y₀ →ₗ[ℚ] V₀) (J₀ : Module.End ℚ Y₀) (E₀ K₀ : Module.End ℚ V₀)
    (ε κ : G → ℂ) (d : ℕ) (c : ℂ) (hd : d ≠ 0)
    (hE : (∑ g, ε g • ρ g) = E₀.baseChange ℂ) (hK : (∑ g, κ g • ρ g) = K₀.baseChange ℂ)
    (hiE : ∀ v, i (E₀ v) = d • i v) (hEs : E₀ = s₀ ∘ₗ i) (his : ∀ y, i (s₀ y) = d • y)
    (hJ : ∀ v, J₀ (i v) = i (K₀ v))
    (hτκ : (∑ g, κ g • τ.ρ g) = c • LinearMap.id)
    (hτε : Module.finrank ℂ (LinearMap.range (∑ g, ε g • τ.ρ g)) = 1)
    (hother : ∀ σ : FDRep ℂ G, Simple σ → ¬ Nonempty (σ ≅ τ) →
      (∑ g, ε g • σ.ρ g) = 0 ∨ ∃ μ, μ ≠ c ∧ (∑ g, κ g • σ.ρ g) = μ • LinearMap.id) :
    ∃ x : τ, Function.Injective (fun φ : rfd_mult τ ρ => i.baseChange ℂ (φ.1 x)) ∧
      ∀ y, y ∈ Module.End.eigenspace (J₀.baseChange ℂ) c ↔
        ∃ φ : rfd_mult τ ρ, i.baseChange ℂ (φ.1 x) = y := by
  have hnsmul : ∀ {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
      (f : M →ₗ[ℚ] N), (d • f).baseChange ℂ = d • f.baseChange ℂ := by
    intro M N _ _ _ _ f
    change LinearMap.baseChangeHom ℚ ℂ M N (d • f) = d • LinearMap.baseChangeHom ℚ ℂ M N f
    exact map_nsmul _ d f
  have hiE' : (i ∘ₗ E₀).baseChange ℂ = d • i.baseChange ℂ := by
    rw [← hnsmul]
    exact congrArg (LinearMap.baseChange ℂ) (LinearMap.ext hiE)
  have his' : (i ∘ₗ s₀).baseChange ℂ = d • LinearMap.id := by
    rw [show i ∘ₗ s₀ = d • LinearMap.id from LinearMap.ext his, hnsmul, LinearMap.baseChange_id]
  have hJ' : (J₀ ∘ₗ i).baseChange ℂ = (i ∘ₗ K₀).baseChange ℂ :=
    congrArg (LinearMap.baseChange ℂ) (LinearMap.ext hJ)
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  refine exists_eval_restrict_eigenspace_mem ρ τ (i.baseChange ℂ) (J₀.baseChange ℂ) ε κ (d : ℂ) c
    hd' ?_ ?_ ?_ ?_ hτκ hτε hother
  · intro y
    refine ⟨s₀.baseChange ℂ ((d : ℂ)⁻¹ • y), ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, his', LinearMap.smul_apply,
      LinearMap.id_apply, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hd', one_smul]
  · intro v
    rw [hE, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hiE', LinearMap.smul_apply,
      Nat.cast_smul_eq_nsmul ℂ]
  · intro v hv
    rw [hE, hEs, LinearMap.baseChange_comp, LinearMap.comp_apply, hv, map_zero]
  · intro v
    rw [hK, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, hJ']

#print axioms exists_eval_restrict_eigenspace
#print axioms exists_eval_restrict_eigenspace_mem
#print axioms exists_eval_restrict_eigenspace'

end HodgeLean.Foundations
