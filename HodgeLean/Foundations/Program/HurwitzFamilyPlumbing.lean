module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyPlumbingProofs

/-! # Plumbing data of a Hurwitz family atlas
Implication from a Hurwitz family atlas (`HurwitzFamilyAtlas`, unit i.1) with compact Hausdorff
fibres, proper projection and an open embedding as base coordinate to:
* (i.2a) outer data `rf4_OuterData` of the reference fibre `C c`, over the outer region of radius
  `ρ`, with one disc for every point over a branch value, root annulus charts `f = c_x + uⁿ`,
  and every piece chart outside the closed `ρ/2`-discs (`exists_outerData`);
* (i.2b) a trivialisation `V × C c ≃ₜ π⁻¹ V` of the family over a neighbourhood `V` of `c`,
  stationary on the outer region of radius `ρ/2` (the sphere map of `X` there is the cover map of
  `C c`) (`exists_stationary_trivialisation`), composed of (i.2b-1) the covering trivialisation
  over the outer region (`exists_outer_trivialisation`) and (i.2b-2) its extension over the discs
  (`trivialisation_of_outer`);
* (i.3) from these, a family plumbing datum `AtlasFamilyPlumbing` over a neighbourhood `U ⊆ V`,
  with moving disc values `ε_x(u) = p u j_x − p (β c) j_x`
  (`atlasFamilyPlumbing_of_trivialisation`);
and, compiled from the three, the plumbing datum of every Hurwitz family atlas near every point
(`exists_atlasFamilyPlumbing`), the input of `relForm_extension_of_plumbing`. These are the
`HurwitzFamilyAtlas` forms of G32's `rf7_outer_data`, `rf7_pieces`, `rf7_moving_root` and
`b65z_family_plumbing`, whose total space is the product `b6t_polydisc b × C`. Not claimed: any
Hurwitz family atlas of a specific family; for G34 that is unit i.1 (`PrintedWindowHurwitzFamily`). The closure of this file has no `Papers` module. -/

public section

noncomputable section

open scoped Manifold ContDiff Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas
open HodgeLean.Foundations.Program.HolomorphicRelativeFrames

namespace HodgeLean.Foundations.Program.HurwitzFamilyPlumbing

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- **A separation radius for finitely many distinct points.** For pairwise distinct `q j`, some
`ρ > 0` has `6ρ < ‖q j − q j'‖` for all `j ≠ j'`: take a seventh of the least distance.
Source: Mathlib `Finset.min'_le`, `Finset.min'_mem`. -/
theorem exists_separation_radius {r : ℕ} (q : Fin r → ℂ) (hq : Function.Injective q) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ j j', j ≠ j' → 6 * ρ < ‖q j - q j'‖ := by
  classical
  let S : Finset ℝ := (Finset.univ.filter (fun x : Fin r × Fin r ↦ x.1 ≠ x.2)).image
    (fun x ↦ ‖q x.1 - q x.2‖)
  have hmem : ∀ j j', j ≠ j' → ‖q j - q j'‖ ∈ S := fun j j' h ↦
    Finset.mem_image.2 ⟨(j, j'), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
  have hpos : ∀ s ∈ S, 0 < s := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
    have hne : x.1 ≠ x.2 := (Finset.mem_filter.1 hx).2
    exact norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hne (hq h))
  rcases S.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun j j' hjj' ↦ ?_⟩
    have h' := hmem j j' hjj'
    rw [h] at h'
    exact absurd h' (Finset.notMem_empty _)
  · refine ⟨S.min' h / 7, by linarith [hpos _ (S.min'_mem h)], fun j j' hjj' ↦ ?_⟩
    have h1 := S.min'_le _ (hmem j j' hjj')
    have h2 := hpos _ (S.min'_mem h)
    linarith

example : ∃ ρ : ℝ, 0 < ρ ∧ ∀ j j' : Fin 2, j ≠ j' →
    6 * ρ < ‖(![0, 1] : Fin 2 → ℂ) j - ![0, 1] j'‖ :=
  exists_separation_radius _ fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

end HodgeLean.Foundations.Program.HurwitzFamilyPlumbing

/-! The four results below live in the namespace of `HurwitzFamilyAtlas`, so that
`A.exists_outerData` and the rest resolve by dot notation. -/

namespace HodgeLean.Foundations.Program.HurwitzFamilyAtlas

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ} {f : ∀ b, C b → OnePoint ℂ}
    {σ : X → OnePoint ℂ} {p : E → Fin r → ℂ}

/-- **Outer data of the reference fibre (unit i.2a).** For a Hurwitz family atlas with
compact Hausdorff fibres, a fibre `C c` and a radius `ρ > 0` with `6ρ` below the distance of any two
branch values `p (β c) j`, there are outer data `D` of `C c` over the outer region
`O = f_c⁻¹(ℙ¹ ∖ ⋃ⱼ D̄(p (β c) j, ρ))` of radius `D.r = ρ`, an enumeration `ram` of the discs by the
points of `C c` over the branch values, with `idx k` the branch value under `ram k` and centre
`D.c k = p (β c) (idx k)`, such that the annulus chart of disc `k` has its source in the component
through `ram k` of `f_c⁻¹ D(D.c k, 3ρ)` and satisfies `f_c = D.c k + uⁿ` there (`n = D.deg k`), and
every piece chart has its source in the outer region of radius `ρ/2`. Proof route (the G32 bodies of
`rf7_covering`, `rf7_component_props`, `rf7_base_root`, `rf7_pieces` and `rf7_outer_data`,
`RelativeFrameFamily.lean`, read on one fibre): `f_c` is a finite branched covering; on the component
of `f_c⁻¹ D(D.c k, 3ρ)` through `ram k` a power chart of `A` gives the normalised root `u`; finitely
many sheet charts of `f_c` cover the compact closure of the outer region. Source: Forster, *Lectures
on Riemann Surfaces* (1981), Thm. 2.1 (local form `z ↦ zⁿ`) and §4 (proper holomorphic maps are
branched coverings; citation not checked against the text); `rf7_outer_data`, `rf7_pieces`
(`RelativeFrameFamily.lean`, the G32 instance); weil-qsqrt3 v1.5, §8.1, proof of Lemma 8.1, TeX l.
472 (a tame cover is `z ↦ z^e` near a branch point; checked against source). -/
theorem HurwitzFamilyAtlas.exists_outerData [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) :
    ∃ (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
      (ram : Fin D.m ≃ {x : C c // ∃ j, f c x = (p (β c) j : OnePoint ℂ)})
      (idx : Fin D.m → Fin r),
      D.r = ρ ∧
      (∀ k, f c (ram k).val = (p (β c) (idx k) : OnePoint ℂ) ∧ D.c k = p (β c) (idx k)) ∧
      (∀ k, (D.P.chart (D.ann k)).source ⊆ connectedComponentIn
          (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (3 * ρ))) (ram k).val ∧
        ∀ y ∈ (D.P.chart (D.ann k)).source,
          f c y = ((D.c k + D.P.chart (D.ann k) y ^ D.deg k : ℂ) : OnePoint ℂ)) ∧
      ∀ i, (D.P.chart i).source ⊆ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) :=
  HurwitzFamilyPlumbingProofs.exists_outerData_aux A c hρ hsep

/-- The outer data have one disc for every point of `C c` over a branch value: the enumeration
`ram` is a bijection, so a fibre with such a point has `0 < D.m`. -/
example [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) (x : C c) (j : Fin r)
    (hx : f c x = (p (β c) j : OnePoint ℂ)) :
    ∃ D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ), 0 < D.m := by
  obtain ⟨D, ram, -, -⟩ := A.exists_outerData c hρ hsep
  refine ⟨D, Nat.pos_of_ne_zero fun h0 ↦ ?_⟩
  exact (Fin.cast h0 (ram.symm ⟨x, j, hx⟩)).elim0

/-- **The outer trivialisation (unit i.2b-1).** Under the hypotheses of
`exists_stationary_trivialisation`: there is an open preconnected `V ∋ c` on which every branch value
moves by less than `ρ/2`, and a homeomorphism `Ψ` from `V × O_{ρ/2}` (`O_{ρ/2}` the outer region of
radius `ρ/2` of `C c`) onto the points of `X` over `V` whose sphere value lies outside the closed
`ρ/2`-discs about the branch values of `C c`, over `V` and with `σ (Ψ (t, y)) = f_c y`. Proof route:
on `π⁻¹ V ∩ σ⁻¹ S`, `S = ℙ¹ ∖ ⋃ⱼ D̄(p (β c) j, ρ/2)`, no branch value of a fibre over `V` lies in `S`,
so `(π, σ)` is a local homeomorphism (fibred charts, `unramified`) and proper (`hπ`), hence a covering
of `V × S`; for `V` the preimage under `β` of a ball inside `β '' B`, lifting along the straight
segments to `c` identifies it with `V × f_c⁻¹ S = V × O_{ρ/2}`. Source: Forster, *Lectures on Riemann
Surfaces* (1981), §4 (proper local homeomorphisms are coverings, lifting of paths; citation not
checked against the text); weil-qsqrt3 v1.5, §6, proof of Theorem 6.2, TeX l. 369 (over a small simply
connected polydisc the covers form an analytic family; checked against source). -/
theorem HurwitzFamilyAtlas.exists_outer_trivialisation [FiniteDimensional ℂ E]
    [TopologicalSpace B] [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) :
    ∃ V : Set B, IsOpen V ∧ c ∈ V ∧ IsPreconnected V ∧
      (∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) ∧
      ∃ Ψ : ↥V × ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) ≃ₜ
          {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
            ρ / 2 < dist z (p (β c) j)},
        (∀ q, π (Ψ q).val = q.1.val) ∧ ∀ q, σ (Ψ q).val = f c q.2.val :=
  HurwitzFamilyPlumbingProofs.exists_outer_trivialisation_aux A hβ hπ c hρ hsep

/-- The outer trivialisation reaches every point of `X` over `V` outside the discs: such a point
`x` over `t` is `Ψ (t, y)` for some `y` of the outer region of `C c`. -/
example [FiniteDimensional ℂ E] [TopologicalSpace B] [T2Space X] [∀ b, T2Space (C b)]
    [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) :
    ∃ V : Set B, c ∈ V ∧ ∀ x : X, π x ∈ V →
      (∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)) →
      ∃ y : outerRegion f (fun b ↦ p (β b)) c (ρ / 2), σ x = f c y.val := by
  obtain ⟨V, -, hcV, -, -, Ψ, -, hΨσ⟩ := A.exists_outer_trivialisation hβ hπ c hρ hsep
  refine ⟨V, hcV, fun x hxV hx ↦ ⟨(Ψ.symm ⟨x, hxV, hx⟩).2, ?_⟩⟩
  rw [← hΨσ, Homeomorph.apply_symm_apply]

/-- **Extension of the outer trivialisation over the discs (unit i.2b-2).** Given the
output of `exists_outer_trivialisation` (an open preconnected `V ∋ c` with branch values moving by
less than `ρ/2`, and `Ψ` over `V`, stationary for the sphere map, from `V × O_{ρ/2}` onto the part of
`π⁻¹ V` outside the closed `ρ/2`-discs), there is an open `V'`, `c ∈ V' ⊆ V`, and a homeomorphism
`Φ : V' × C c ≃ₜ π⁻¹ V'` over `V'` with `σ (Φ (t, y)) = f_c y` on the outer region of radius `ρ/2`.
Proof route: by `hsep` each closed disc `D̄(p (β c) j, ρ/2)` contains the single branch value
`p (β t) j` of the fibre over `t`, so each component of its preimage in a fibre is a closed disc on
which `(σ − p (β t) j)^{1/n}` (a power chart of `A`, continued) is a coordinate identifying it with a
region star-shaped about `0`; `Ψ` gives the boundary circles, and the radial (Alexander) extension,
continuous in `t` on a smaller `V'`, gives `Φ` inside the discs. Source: `b6t_sphere`
(`HurwitzTransportDefs`, the radial push of the G32 instance); Forster, *Lectures on Riemann
Surfaces* (1981), Thm. 2.1 (local form `z ↦ zⁿ`; citation not checked against the text); weil-qsqrt3
v1.5, §6, proof of Theorem 6.2, TeX l. 369 (analytic family over a small simply connected polydisc;
checked against source). -/
theorem HurwitzFamilyAtlas.trivialisation_of_outer [FiniteDimensional ℂ E]
    [TopologicalSpace B] [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V) (hVc : IsPreconnected V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Ψ : ↥V × ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) ≃ₜ
      {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
        ρ / 2 < dist z (p (β c) j)})
    (hΨπ : ∀ q, π (Ψ q).val = q.1.val) (hΨσ : ∀ q, σ (Ψ q).val = f c q.2.val) :
    ∃ V' : Set B, IsOpen V' ∧ c ∈ V' ∧ V' ⊆ V ∧
      ∃ Φ : ↥V' × C c ≃ₜ {x : X // π x ∈ V'},
        (∀ q, π (Φ q).val = q.1.val) ∧
        ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) →
          σ (Φ q).val = f c q.2 :=
  HurwitzFamilyPlumbingProofs.trivialisation_of_outer_aux A hβ hπ c hρ hsep hV hcV hVc hsmall Ψ
    hΨπ hΨσ

/-- The extension lies over a neighbourhood of `c` inside `V`, on which the branch values still
move by less than `ρ/2`. -/
example [FiniteDimensional ℂ E] [TopologicalSpace B] [T2Space X] [∀ b, T2Space (C b)]
    [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) :
    ∃ V' : Set B, IsOpen V' ∧ c ∈ V' ∧ ∀ t ∈ V', ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2 := by
  obtain ⟨V, hV, hcV, hVc, hsmall, Ψ, hΨπ, hΨσ⟩ := A.exists_outer_trivialisation hβ hπ c hρ hsep
  obtain ⟨V', hV', hcV', hV'V, -⟩ :=
    A.trivialisation_of_outer hβ hπ c hρ hsep hV hcV hVc hsmall Ψ hΨπ hΨσ
  exact ⟨V', hV', hcV', fun t ht ↦ hsmall t (hV'V ht)⟩

/-- **The stationary trivialisation (unit i.2b, composite of i.2b-1 and i.2b-2).** For a Hurwitz
family atlas with compact Hausdorff fibres, Hausdorff total space, proper projection and an open
embedding `β` of the base into a finite-dimensional space, every `c` and every radius `ρ > 0` with
`6ρ` below the distance of any two branch values of `C c`: there is an open `V ∋ c` on which every
branch value moves by less than `ρ/2`, and a homeomorphism `Φ : V × C c ≃ₜ π⁻¹ V` over `V` that
is stationary on the outer region of radius `ρ/2`: there `σ (Φ (t, y)) = f_c y`. So each fibre map
`y ↦ Φ (t, y)` is holomorphic on that region, where `σ` and `f_c` are local coordinates.
Body: `exists_outer_trivialisation` (the covering over the outer region), then
`trivialisation_of_outer` (the radial extension over the discs).
Source: `HurwitzFamilyAtlas.exists_outer_trivialisation`,
`HurwitzFamilyAtlas.trivialisation_of_outer`; weil-qsqrt3 v1.5, §6, proof of Theorem 6.2,
TeX l. 369 (analytic family over a small simply connected polydisc; checked against source). -/
theorem HurwitzFamilyAtlas.exists_stationary_trivialisation [FiniteDimensional ℂ E]
    [TopologicalSpace B] [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) :
    ∃ V : Set B, IsOpen V ∧ c ∈ V ∧
      (∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) ∧
      ∃ Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V},
        (∀ q, π (Φ q).val = q.1.val) ∧
        ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) →
          σ (Φ q).val = f c q.2 := by
  obtain ⟨V, hV, hcV, hVc, hsmall, Ψ, hΨπ, hΨσ⟩ := A.exists_outer_trivialisation hβ hπ c hρ hsep
  obtain ⟨V', hV', hcV', hV'V, Φ, hΦπ, hΦσ⟩ :=
    A.trivialisation_of_outer hβ hπ c hρ hsep hV hcV hVc hsmall Ψ hΨπ hΨσ
  exact ⟨V', hV', hcV', fun t ht ↦ hsmall t (hV'V ht), Φ, hΦπ, hΦσ⟩

/-- The trivialisation reaches every point over `V`: each point `x` over `t ∈ V` is `Φ (t, y)`
for some `y` of the reference fibre, so it is a real constraint (constant topology near `c`). -/
example [FiniteDimensional ℂ E] [TopologicalSpace B] [T2Space X] [∀ b, T2Space (C b)]
    [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) :
    ∃ V : Set B, c ∈ V ∧ ∃ Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V},
      ∀ t : V, ∀ x : X, π x = t.val → ∃ y : C c, (Φ (t, y)).val = x := by
  obtain ⟨V, -, hcV, -, Φ, hΦπ, -⟩ := A.exists_stationary_trivialisation hβ hπ c hρ hsep
  refine ⟨V, hcV, Φ, fun t x hx ↦ ?_⟩
  have hxV : π x ∈ V := hx ▸ t.2
  have hq : (Φ (Φ.symm ⟨x, hxV⟩)).val = x := by rw [Homeomorph.apply_symm_apply]
  have ht : (Φ.symm ⟨x, hxV⟩).1 = t := Subtype.ext (by rw [← hΦπ, hq, hx])
  refine ⟨(Φ.symm ⟨x, hxV⟩).2, ?_⟩
  have hpair : (t, (Φ.symm ⟨x, hxV⟩).2) = Φ.symm ⟨x, hxV⟩ := Prod.ext ht.symm rfl
  rw [hpair]
  exact hq

/-- **The family plumbing datum from the outer data and the stationary trivialisation (unit i.3).** Given
the outputs of `exists_outerData` (outer data `D` of `C c` of radius `ρ`, the enumeration `ram` of the points over the
branch values, the branch indices `idx`, the root annulus charts, piece charts outside the `ρ/2`-discs) and of
`exists_stationary_trivialisation` (an open `V ∋ c` with branch values moving by less than `ρ/2`, a trivialisation `Φ`
stationary on the outer region of radius `ρ/2`), there is an open `U`, `c ∈ U ⊆ V`, and a family plumbing datum
`AtlasFamilyPlumbing` of the atlas over `U` with outer data `D` and moving disc values
`ε u k = p u (idx k) − p (β c) (idx k)`. The plumbing homeomorphism of the fibre over `t` is the fibre map of `Φ`; its
disc coordinate for disc `k` is the moving root `w` with `σ = p (β c) (idx k) + ε + wⁿ` on the component of
`f_t⁻¹ D(D.c k, 3ρ)` that `Φ` attaches to `ram k`, normalised to the principal root `rf4_rootMap n ε u` on the annulus
by a root of unity. Proof route: the body of `b65z_family_plumbing` (`PathCoverFamilyAnalytic.lean`), with
`b65z_disc_root`, `rf7_moving_root` and `rf8_principal_equivariance` (`RelativeFrameAssembly`), read in the charts of
`A` (the field `HurwitzFamilyAtlas.power_chart`, in plumbing form `HurwitzFamilyAtlas.moving_power_chart`,
`HurwitzFamilyAtlas.lean`) instead of the product total. Source: `b65z_family_plumbing`, `b65z_disc_root` (the G32
instance); Ahlfors, *Complex Analysis*, 3rd ed., Ch. 3, §4 (principal branch of the power; citation not checked against
the text, as cited at `rf4_rootMap`); weil-qsqrt3 v1.5, §8.1, proof of Lemma 8.1, TeX l. 472 (a tame cover is `z ↦ z^e`
near a branch point; checked against source); Fulton, *Hurwitz schemes and irreducibility of moduli of algebraic
curves*, Ann. of Math. 90 (1969), 542–575 (local structure of Hurwitz families; citation not checked against the text).
-/
theorem HurwitzFamilyAtlas.atlasFamilyPlumbing_of_trivialisation [FiniteDimensional ℂ E]
    [TopologicalSpace B] [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
    (ram : Fin D.m ≃ {x : C c // ∃ j, f c x = (p (β c) j : OnePoint ℂ)})
    (idx : Fin D.m → Fin r) (hDr : D.r = ρ)
    (hram : ∀ k, f c (ram k).val = (p (β c) (idx k) : OnePoint ℂ) ∧ D.c k = p (β c) (idx k))
    (hann : ∀ k, (D.P.chart (D.ann k)).source ⊆ connectedComponentIn
        (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (3 * ρ))) (ram k).val ∧
      ∀ y ∈ (D.P.chart (D.ann k)).source,
        f c y = ((D.c k + D.P.chart (D.ann k) y ^ D.deg k : ℂ) : OnePoint ℂ))
    (hsrc : ∀ i, (D.P.chart i).source ⊆ outerRegion f (fun b ↦ p (β b)) c (ρ / 2))
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V}) (hΦπ : ∀ q, π (Φ q).val = q.1.val)
    (hΦσ : ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) → σ (Φ q).val = f c q.2) :
    ∃ U : Set B, IsOpen U ∧ c ∈ U ∧ U ⊆ V ∧
      ∃ F : AtlasFamilyPlumbing A.toHolomorphicFamilyAtlas U D,
        ∀ u k, F.ε u k = p u (idx k) - p (β c) (idx k) :=
  HurwitzFamilyPlumbingProofs.atlasFamilyPlumbing_of_trivialisation_aux A hβ hπ c hρ hsep D ram
    idx hDr hram hann hsrc hV hcV hsmall Φ hΦπ hΦσ

/-- **The plumbing datum of a Hurwitz family atlas (application of units i.2 and i.3).** Every
Hurwitz family atlas with compact Hausdorff fibres, Hausdorff total, proper projection and an open
embedding as base coordinate has, near every `c`, a family plumbing datum with reference curve
`C c`: a radius `ρ > 0`, outer data `D` over the outer region of radius `ρ` whose disc centres
are branch values `p (β c) (idx k)`, an open `U ∋ c`, and `F : AtlasFamilyPlumbing` over `U`
with moving disc values `ε u k = p u (idx k) − p (β c) (idx k)`; every branch value of `C c` that
some point of `C c` lies over is the branch value `idx k` of some disc (so `ε` sees every branch
value of the fibre). This is the input `F` of `relForm_extension_of_plumbing`, and the Hurwitz form
of `exists_atlasFamilyPlumbing`.
Source: `exists_separation_radius`, `HurwitzFamilyAtlas.branch_injective`,
`HurwitzFamilyAtlas.exists_outerData`, `HurwitzFamilyAtlas.exists_stationary_trivialisation`,
`HurwitzFamilyAtlas.atlasFamilyPlumbing_of_trivialisation`. -/
theorem HurwitzFamilyAtlas.exists_atlasFamilyPlumbing [FiniteDimensional ℂ E]
    [TopologicalSpace B] [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) :
    ∃ (ρ : ℝ) (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
      (idx : Fin D.m → Fin r) (U : Set B), 0 < ρ ∧ IsOpen U ∧ c ∈ U ∧
      (∀ k, D.c k = p (β c) (idx k)) ∧
      (∀ j, (∃ x : C c, f c x = (p (β c) j : OnePoint ℂ)) → ∃ k, idx k = j) ∧
      ∃ F : AtlasFamilyPlumbing A.toHolomorphicFamilyAtlas U D,
        ∀ u k, F.ε u k = p u (idx k) - p (β c) (idx k) := by
  obtain ⟨ρ, hρ, hsep⟩ :=
    HurwitzFamilyPlumbing.exists_separation_radius (p (β c)) (A.branch_injective c)
  obtain ⟨D, ram, idx, hDr, hram, hann, hsrc⟩ := A.exists_outerData c hρ hsep
  obtain ⟨V, hV, hcV, hsmall, Φ, hΦπ, hΦσ⟩ :=
    A.exists_stationary_trivialisation hβ hπ c hρ hsep
  obtain ⟨U, hU, hcU, -, F, hF⟩ := A.atlasFamilyPlumbing_of_trivialisation hβ hπ c hρ hsep D ram
    idx hDr hram hann hsrc hV hcV hsmall Φ hΦπ hΦσ
  have hidx : ∀ j, (∃ x : C c, f c x = (p (β c) j : OnePoint ℂ)) → ∃ k, idx k = j := by
    rintro j ⟨x, hx⟩
    have hk := (hram (ram.symm ⟨x, j, hx⟩)).1
    rw [Equiv.apply_symm_apply] at hk
    exact ⟨ram.symm ⟨x, j, hx⟩, A.branch_injective c (OnePoint.coe_injective (hk.symm.trans hx))⟩
  exact ⟨ρ, D, idx, U, hρ, hU, hcU, fun k ↦ (hram k).2, hidx, F, hF⟩

/-- The datum has the shape of the conclusion of `exists_atlasFamilyPlumbing` (the target
of the u3 split) for the underlying holomorphic family atlas, and every fibre near `c` is
homeomorphic to `C c`. -/
example [FiniteDimensional ℂ E] [TopologicalSpace B] [T2Space X] [∀ b, T2Space (C b)]
    [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) :
    (∃ (O : Set (C c)) (D : rf4_OuterData (C c) O) (U : Set B), IsOpen U ∧ c ∈ U ∧
      Nonempty (AtlasFamilyPlumbing A.toHolomorphicFamilyAtlas U D)) ∧
    ∃ U : Set B, IsOpen U ∧ c ∈ U ∧ ∀ b ∈ U, Nonempty (C b ≃ₜ C c) := by
  obtain ⟨ρ, D, -, U, -, hU, hc, -, -, F, -⟩ := A.exists_atlasFamilyPlumbing hβ hπ c
  exact ⟨⟨_, D, U, hU, hc, ⟨F⟩⟩,
    U, hU, hc, fun b hb ↦ ⟨F.fibreHomeomorph ⟨b, hb⟩ ⟨c, hc⟩⟩⟩

end HodgeLean.Foundations.Program.HurwitzFamilyAtlas
