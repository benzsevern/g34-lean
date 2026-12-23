module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part04

@[expose] public section
set_option maxHeartbeats 400000
noncomputable section
open Manifold Set Filter Topology
open TauCeti.Contour
open MeasureTheory
open scoped ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]

/-- RiemannRochTop: a contractible subset stays contractible inside an intermediate subspace. -/
lemma RiemannRochTop_contractible_nested_subset
    {X : Type} [TopologicalSpace X] (S B : Set X) (hSB : S ⊆ B)
    [ContractibleSpace S] : ContractibleSpace {x : B // (x : X) ∈ S} := by
  let e : {x : B // (x : X) ∈ S} ≃ₜ S :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, hSB x.property⟩, x.property⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.contractibleSpace

/-- RiemannRochTop: slit-domain stems turn upper boundary chains into the class of the full boundary loop. -/
lemma RiemannRochTop_upper_diamond_slit_chain_class (A : Set ℂ) (hA : A.Finite)
    (R L : ℝ) (hRL : 2 * R < L) (hbound : ∀ z ∈ A, ‖z‖ ≤ R)
    {n : ℕ} (p : Fin (n + 1) → {z : ℂ // z ∉ A})
    (d : (k : Fin n) → Path (p k.castSucc) (p k.succ))
    (a : (k : Fin (n + 1)) → Path (p 0) (p k))
    (γ : Path (p 0) (p (Fin.last n))) (β : Path (p (Fin.last n)) (p 0))
    (hγ : ∀ t, |(γ t : ℂ).re| + (γ t : ℂ).im = L)
    (hd : ∀ k t, |(d k t : ℂ).re| + (d k t : ℂ).im = L)
    (ha : ∀ k t b, b ∈ A → (a k t : ℂ).re = b.re → (a k t : ℂ).im < b.im)
    (hβ : ∀ t b, b ∈ A → (β t : ℂ).re = b.re → (β t : ℂ).im < b.im) :
    FundamentalGroup.fromPath ⟦γ.trans β⟧ =
      (List.ofFn (fun k ↦ FundamentalGroup.fromPath
        ⟦(a k.castSucc).trans ((d k).trans (a k.succ).symm)⟧)).reverse.prod := by
  let S₀ := {z : ℂ | ∀ b ∈ A, z.re = b.re → z.im < b.im}
  let S := {z : {z : ℂ // z ∉ A} | ∀ b ∈ A, (z : ℂ).re = b.re → (z : ℂ).im < b.im}
  have hSdata := RiemannRochTop_finite_slit_domain A hA
  letI : ContractibleSpace S₀ := hSdata.2.2
  letI : ContractibleSpace S := RiemannRochTop_contractible_nested_subset S₀ Aᶜ hSdata.2.1
  have hp : p 0 ∈ S := by simpa [S] using ha 0 0
  have hzero := RiemannRochTop_paths_homotopic_in_subset S (a 0) (Path.refl (p 0))
    (ha 0) (fun _ ↦ hp)
  have hlast := RiemannRochTop_paths_homotopic_in_subset S (a (Fin.last n)).symm β
    (fun t ↦ ha (Fin.last n) (unitInterval.symm t)) hβ
  have hh := (hzero.hcomp ((Path.Homotopic.refl γ).hcomp hlast)).trans
    (Path.Homotopic.refl_trans (γ.trans β))
  exact (congrArg FundamentalGroup.fromPath (Quotient.sound hh.symm)).trans
    (RiemannRochTop_upper_diamond_chain_class A R L hRL hbound (p 0) p d a γ hγ hd)

/-- RiemannRochTop: upper diamond chains with slit-domain gaps factor into their reference cut classes. -/
lemma RiemannRochTop_upper_diamond_excursion_chain_class (A : Set ℂ) (hA : A.Finite)
    (R L : ℝ) (hRL : 2 * R < L) (hbound : ∀ z ∈ A, ‖z‖ ≤ R)
    (o : {z : ℂ // z ∉ A}) {n : ℕ}
    (p : Fin (n + 1) → {z : ℂ // z ∉ A}) (q : Fin n → {z : ℂ // z ∉ A})
    (g : (k : Fin n) → Path (p k.castSucc) (q k))
    (d : (k : Fin n) → Path (q k) (p k.succ))
    (a : (k : Fin (n + 1)) → Path o (p k)) (α : (k : Fin n) → Path o (q k))
    (γ : Path (p 0) (p (Fin.last n)))
    (hγ : ∀ t, |(γ t : ℂ).re| + (γ t : ℂ).im = L)
    (hgg : ∀ k t, |(g k t : ℂ).re| + (g k t : ℂ).im = L)
    (hdg : ∀ k t, |(d k t : ℂ).re| + (d k t : ℂ).im = L)
    (ha : ∀ k t b, b ∈ A → (a k t : ℂ).re = b.re → (a k t : ℂ).im < b.im)
    (hg : ∀ k t b, b ∈ A → (g k t : ℂ).re = b.re → (g k t : ℂ).im < b.im)
    (hα : ∀ k t b, b ∈ A → (α k t : ℂ).re = b.re → (α k t : ℂ).im < b.im) :
    FundamentalGroup.fromPath ⟦(a 0).trans (γ.trans (a (Fin.last n)).symm)⟧ =
      (List.ofFn (fun k ↦ FundamentalGroup.fromPath
        ⟦((α k).trans (d k)).trans (a k.succ).symm⟧)).reverse.prod := by
  let S₀ := {z : ℂ | ∀ b ∈ A, z.re = b.re → z.im < b.im}
  let S := {z : {z : ℂ // z ∉ A} | ∀ b ∈ A, (z : ℂ).re = b.re → (z : ℂ).im < b.im}
  have hSdata := RiemannRochTop_finite_slit_domain A hA
  letI : ContractibleSpace S₀ := hSdata.2.2
  letI : ContractibleSpace S := RiemannRochTop_contractible_nested_subset S₀ Aᶜ hSdata.2.1
  have hgd : ∀ k t, |(((g k).trans (d k)) t : ℂ).re| +
      (((g k).trans (d k)) t : ℂ).im = L := by
    intro k t
    let T := {z : {z : ℂ // z ∉ A} | |(z : ℂ).re| + (z : ℂ).im = L}
    have hr : Set.range ((g k).trans (d k)) ⊆ T := by
      rw [Path.trans_range]
      exact Set.union_subset (Set.range_subset_iff.mpr (hgg k))
        (Set.range_subset_iff.mpr (hdg k))
    exact hr ⟨t, rfl⟩
  have hc := RiemannRochTop_upper_diamond_chain_class A R L hRL hbound o p
    (fun k ↦ (g k).trans (d k)) a γ hγ hgd
  have heq : ∀ k : Fin n, FundamentalGroup.fromPath
      ⟦(a k.castSucc).trans (((g k).trans (d k)).trans (a k.succ).symm)⟧ =
      FundamentalGroup.fromPath ⟦((α k).trans (d k)).trans (a k.succ).symm⟧ := by
    intro k
    exact RiemannRochTop_based_segment_prefix_class S (a k.castSucc) (g k) (α k)
      (d k) (a k.succ).symm (ha k.castSucc) (hg k) (hα k)
  exact hc.trans (congrArg (fun f : Fin n → FundamentalGroup {z : ℂ // z ∉ A} o ↦
    (List.ofFn f).reverse.prod) (funext heq))

/-- RiemannRochTop: ordered cut representatives multiply to the based upper boundary path through the last cut. -/
lemma RiemannRochTop_upper_diamond_ordered_product (A : Set ℂ) (hA : A.Finite) (R L : ℝ)
    (hRL : 2 * R < L) (hbound : ∀ z ∈ A, ‖z‖ ≤ R)
    {n : ℕ} (e : Fin (n + 1) ≃ A) (he : StrictMono (fun k ↦ (e k : ℂ).re))
    (ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ k : Fin n, (e k.castSucc : ℂ).re + ε ≤ (e k.succ : ℂ).re - ε)
    (o x : {z : ℂ // z ∉ A}) (hx : (x : ℂ).re < (e 0 : ℂ).re)
    (hxg : |(x : ℂ).re| + (x : ℂ).im = L)
    (p q : Fin (n + 1) → {z : ℂ // z ∉ A})
    (hp : ∀ k, (p k : ℂ).re = (e k : ℂ).re - ε)
    (hq : ∀ k, (q k : ℂ).re = (e k : ℂ).re + ε)
    (d : (k : Fin (n + 1)) → Path (p k) (q k))
    (α : (k : Fin (n + 1)) → Path o (p k)) (β : (k : Fin (n + 1)) → Path (q k) o)
    (a₀ : Path o x)
    (hdg : ∀ k t, |(d k t : ℂ).re| + (d k t : ℂ).im = L)
    (hα : ∀ k t b, b ∈ A → (α k t : ℂ).re = b.re → (α k t : ℂ).im < b.im)
    (hβ : ∀ k t b, b ∈ A → (β k t : ℂ).re = b.re → (β k t : ℂ).im < b.im)
    (ha₀ : ∀ t b, b ∈ A → (a₀ t : ℂ).re = b.re → (a₀ t : ℂ).im < b.im)
    (γ : Path x (q (Fin.last n)))
    (hγ : ∀ t, |(γ t : ℂ).re| + (γ t : ℂ).im = L) :
    FundamentalGroup.fromPath ⟦a₀.trans (γ.trans (β (Fin.last n)))⟧ =
      (List.ofFn (fun k ↦ FundamentalGroup.fromPath
        ⟦((α k).trans (d k)).trans (β k)⟧)).reverse.prod := by
  have hpg : ∀ k, |(p k : ℂ).re| + (p k : ℂ).im = L := by
    intro k; simpa using hdg k 0
  have hqg : ∀ k, |(q k : ℂ).re| + (q k : ℂ).im = L := by
    intro k; simpa using hdg k 1
  obtain ⟨g, hgg, hg⟩ := RiemannRochTop_upper_diamond_ordered_gaps A R L hRL hbound
    e he ε hε hgap x hx hxg p q hp hq hpg hqg
  let v : Fin (n + 2) → {z : ℂ // z ∉ A} := Fin.cases x q
  let a : (k : Fin (n + 2)) → Path o (v k) := Fin.cases a₀ (fun k ↦ (β k).symm)
  have ha : ∀ k t b, b ∈ A → (a k t : ℂ).re = b.re → (a k t : ℂ).im < b.im := by
    intro k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · exact ha₀
    · exact fun t ↦ hβ i (unitInterval.symm t)
  have h := RiemannRochTop_upper_diamond_excursion_chain_class A hA R L hRL hbound o
    v p g d a α γ hγ hgg hdg ha hg hα
  change FundamentalGroup.fromPath ⟦a₀.trans (γ.trans (β (Fin.last n)).symm.symm)⟧ =
    (List.ofFn (fun k ↦ FundamentalGroup.fromPath
      ⟦((α k).trans (d k)).trans (β k).symm.symm⟧)).reverse.prod at h
  simpa only [Path.symm_symm] using h

/-- RiemannRochTop: a terminal upper boundary segment in the slit domain can be absorbed into a return stem. -/
lemma RiemannRochTop_upper_diamond_terminal_stem_class (A : Set ℂ) (hA : A.Finite)
    (R L : ℝ) (hRL : 2 * R < L) (hbound : ∀ z ∈ A, ‖z‖ ≤ R)
    {o x q y : {z : ℂ // z ∉ A}} (a : Path o x)
    (γ : Path x y) (δ : Path x q) (t : Path q y) (b : Path y o) (c : Path q o)
    (hγ : ∀ u, |(γ u : ℂ).re| + (γ u : ℂ).im = L)
    (hδ : ∀ u, |(δ u : ℂ).re| + (δ u : ℂ).im = L)
    (htg : ∀ u, |(t u : ℂ).re| + (t u : ℂ).im = L)
    (ht : ∀ u z, z ∈ A → (t u : ℂ).re = z.re → (t u : ℂ).im < z.im)
    (hb : ∀ u z, z ∈ A → (b u : ℂ).re = z.re → (b u : ℂ).im < z.im)
    (hc : ∀ u z, z ∈ A → (c u : ℂ).re = z.re → (c u : ℂ).im < z.im) :
    FundamentalGroup.fromPath ⟦a.trans (γ.trans b)⟧ =
      FundamentalGroup.fromPath ⟦a.trans (δ.trans c)⟧ := by
  let S₀ := {z : ℂ | ∀ b ∈ A, z.re = b.re → z.im < b.im}
  let S := {z : {z : ℂ // z ∉ A} | ∀ b ∈ A, (z : ℂ).re = b.re → (z : ℂ).im < b.im}
  let T := {z : {z : ℂ // z ∉ A} | |(z : ℂ).re| + (z : ℂ).im = L}
  have hSdata := RiemannRochTop_finite_slit_domain A hA
  letI : ContractibleSpace S₀ := hSdata.2.2
  letI : ContractibleSpace S := RiemannRochTop_contractible_nested_subset S₀ Aᶜ hSdata.2.1
  have hδt : Set.range (δ.trans t) ⊆ T := by
    rw [Path.trans_range]
    exact Set.union_subset (Set.range_subset_iff.mpr hδ) (Set.range_subset_iff.mpr htg)
  have htb : Set.range (t.trans b) ⊆ S := by
    rw [Path.trans_range]
    exact Set.union_subset (Set.range_subset_iff.mpr ht) (Set.range_subset_iff.mpr hb)
  have htop := RiemannRochTop_upper_diamond_paths_homotopic A R L hRL hbound γ (δ.trans t)
    hγ (fun u ↦ hδt ⟨u, rfl⟩)
  have hreturn := RiemannRochTop_paths_homotopic_in_subset S (t.trans b) c
    (fun u ↦ htb ⟨u, rfl⟩) hc
  apply congrArg FundamentalGroup.fromPath
  apply Quotient.sound
  exact (Path.Homotopic.refl a).hcomp
    ((htop.hcomp (Path.Homotopic.refl b)).trans
      ((Path.Homotopic.trans_assoc δ t b).trans
        ((Path.Homotopic.refl δ).hcomp hreturn)))

/-- RiemannRochTop: the full upper diamond boundary gives the ordered product of its cut excursions. -/
lemma RiemannRochTop_upper_diamond_full_product (A : Set ℂ) (hA : A.Finite)
    (R L : ℝ) (hRL : 2 * R < L) (hbound : ∀ z ∈ A, ‖z‖ ≤ R)
    {n : ℕ} (e : Fin (n + 1) ≃ A) (he : StrictMono (fun k ↦ (e k : ℂ).re))
    (ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ k : Fin n, (e k.castSucc : ℂ).re + ε ≤ (e k.succ : ℂ).re - ε)
    (o x y : {z : ℂ // z ∉ A})
    (hx : (x : ℂ).re < (e 0 : ℂ).re) (hy : (e (Fin.last n) : ℂ).re < (y : ℂ).re)
    (hxg : |(x : ℂ).re| + (x : ℂ).im = L)
    (hyg : |(y : ℂ).re| + (y : ℂ).im = L)
    (p q : Fin (n + 1) → {z : ℂ // z ∉ A})
    (hp : ∀ k, (p k : ℂ).re = (e k : ℂ).re - ε)
    (hq : ∀ k, (q k : ℂ).re = (e k : ℂ).re + ε)
    (d : (k : Fin (n + 1)) → Path (p k) (q k))
    (α : (k : Fin (n + 1)) → Path o (p k)) (β : (k : Fin (n + 1)) → Path (q k) o)
    (a₀ : Path o x) (b₀ : Path y o)
    (hdg : ∀ k t, |(d k t : ℂ).re| + (d k t : ℂ).im = L)
    (hα : ∀ k t b, b ∈ A → (α k t : ℂ).re = b.re → (α k t : ℂ).im < b.im)
    (hβ : ∀ k t b, b ∈ A → (β k t : ℂ).re = b.re → (β k t : ℂ).im < b.im)
    (ha₀ : ∀ t b, b ∈ A → (a₀ t : ℂ).re = b.re → (a₀ t : ℂ).im < b.im)
    (hb₀ : ∀ t b, b ∈ A → (b₀ t : ℂ).re = b.re → (b₀ t : ℂ).im < b.im)
    (γ : Path x y) (hγ : ∀ t, |(γ t : ℂ).re| + (γ t : ℂ).im = L) :
    FundamentalGroup.fromPath ⟦a₀.trans (γ.trans b₀)⟧ =
      (List.ofFn (fun k ↦ FundamentalGroup.fromPath
        ⟦((α k).trans (d k)).trans (β k)⟧)).reverse.prod := by
  have hqg : |(q (Fin.last n) : ℂ).re| + (q (Fin.last n) : ℂ).im = L := by
    simpa using hdg (Fin.last n) 1
  obtain ⟨δ, _, hδ⟩ := RiemannRochTop_upper_diamond_graph_path A R L hRL hbound
    x (q (Fin.last n)) hxg hqg
  obtain ⟨t, htg, ht⟩ := RiemannRochTop_upper_diamond_tail_path A R L hRL hbound
    e he (q (Fin.last n)) y hqg hyg (Or.inr ⟨by rw [hq]; linarith, hy⟩)
  exact (RiemannRochTop_upper_diamond_terminal_stem_class A hA R L hRL hbound
    a₀ γ δ t b₀ (β (Fin.last n)) hγ hδ htg ht hb₀ (hβ (Fin.last n))).trans
    (RiemannRochTop_upper_diamond_ordered_product A hA R L hRL hbound e he ε hε hgap
      o x hx hxg p q hp hq d α β a₀ hdg hα hβ ha₀ δ hδ)

/-- RiemannRochTop: a reversed outer circle is represented by an upper boundary path with slit-domain stems. -/
lemma RiemannRochTop_outer_circle_upper_reference (A : Set ℂ) (R L : ℝ)
    (hL : 0 ≤ L) (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    {o x : {z : ℂ // z ∉ A}} (γ : Path x x)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) =
      Complex.exp (((t : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) * (L : ℂ))
    (k : Path o x)
    (hk : ∀ t b, b ∈ A → (k t : ℂ).re = b.re → (k t : ℂ).im < b.im) :
    ∃ y : {z : ℂ // z ∉ A}, ∃ a : Path o y, ∃ d : Path y x,
      (y : ℂ) = -(L : ℂ) ∧
      (∀ t b, b ∈ A → (a t : ℂ).re = b.re → (a t : ℂ).im < b.im) ∧
      (∀ t, |(d t : ℂ).re| + (d t : ℂ).im = L) ∧
      FundamentalGroup.fromPath ⟦(k.trans γ.symm).trans k.symm⟧ =
        FundamentalGroup.fromPath ⟦a.trans (d.trans k.symm)⟧ := by
  obtain ⟨y, u, l, hy, hu, hl, hhom⟩ :=
    RiemannRochTop_outer_circle_diamond_halves A R L hL hRL hA γ hγ
  refine ⟨y, k.trans l.symm, u.symm, hy, ?_, ?_, ?_⟩
  · intro t b hb he
    have hr : (k.trans l.symm) t ∈ Set.range (k.trans l.symm) := ⟨t, rfl⟩
    rw [Path.trans_range] at hr
    rcases hr with ⟨v, hv⟩ | ⟨v, hv⟩
    · simpa only [hv] using hk v b hb (by simpa only [hv] using he)
    · have hg := hl (unitInterval.symm v)
      have hslit := RiemannRochTop_lower_diamond_slit A R L hRL hA
        (l (unitInterval.symm v) : ℂ) hg b hb
      change (l.symm v : ℂ).re = b.re → (l.symm v : ℂ).im < b.im at hslit
      simpa only [hv] using hslit (by simpa only [hv] using he)
  · exact fun t ↦ hu (unitInterval.symm t)
  · apply congrArg FundamentalGroup.fromPath
    apply Quotient.sound
    have hr := hhom.symm₂.symm
    rw [Path.trans_symm] at hr
    exact (((Path.Homotopic.refl k).hcomp hr).hcomp (Path.Homotopic.refl k.symm)).trans
      (((Path.Homotopic.trans_assoc k l.symm u.symm).symm.hcomp
        (Path.Homotopic.refl k.symm)).trans
        (Path.Homotopic.trans_assoc (k.trans l.symm) u.symm k.symm))

/-- RiemannRochTop: reversed outer circles give the ordered product of clockwise cut excursions. -/
lemma RiemannRochTop_outer_circle_cut_product (A : Set ℂ) (hA : A.Finite)
    (R L : ℝ) (hRL : 2 * R < L) (hbound : ∀ z ∈ A, ‖z‖ ≤ R)
    {n : ℕ} (e : Fin (n + 1) ≃ A) (he : StrictMono (fun k ↦ (e k : ℂ).re))
    (ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ k : Fin n, (e k.castSucc : ℂ).re + ε ≤ (e k.succ : ℂ).re - ε)
    (o x : {z : ℂ // z ∉ A}) (γ : Path x x)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) =
      Complex.exp (((t : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) * (L : ℂ))
    (k : Path o x)
    (hk : ∀ t b, b ∈ A → (k t : ℂ).re = b.re → (k t : ℂ).im < b.im)
    (p q : Fin (n + 1) → {z : ℂ // z ∉ A})
    (hp : ∀ i, (p i : ℂ).re = (e i : ℂ).re - ε)
    (hq : ∀ i, (q i : ℂ).re = (e i : ℂ).re + ε)
    (d : (i : Fin (n + 1)) → Path (p i) (q i))
    (α : (i : Fin (n + 1)) → Path o (p i)) (β : (i : Fin (n + 1)) → Path (q i) o)
    (hdg : ∀ i t, |(d i t : ℂ).re| + (d i t : ℂ).im = L)
    (hα : ∀ i t b, b ∈ A → (α i t : ℂ).re = b.re → (α i t : ℂ).im < b.im)
    (hβ : ∀ i t b, b ∈ A → (β i t : ℂ).re = b.re → (β i t : ℂ).im < b.im) :
    FundamentalGroup.fromPath ⟦(k.trans γ.symm).trans k.symm⟧ =
      (List.ofFn (fun i ↦ FundamentalGroup.fromPath
        ⟦((α i).trans (d i)).trans (β i)⟧)).reverse.prod := by
  have hR : 0 ≤ R := (norm_nonneg (e 0 : ℂ)).trans (hbound _ (e 0).property)
  have hL : 0 ≤ L := by linarith
  have hx : (x : ℂ) = (L : ℂ) := by simpa using hγ 0
  obtain ⟨y, a, δ, hy, ha, hδ, hclass⟩ :=
    RiemannRochTop_outer_circle_upper_reference A R L hL hRL hbound γ hγ k hk
  have hleft : (y : ℂ).re < (e 0 : ℂ).re := by
    have hb := (Complex.abs_re_le_norm (e 0 : ℂ)).trans (hbound _ (e 0).property)
    have hn := neg_le_abs (e 0 : ℂ).re
    simp only [hy, Complex.neg_re, Complex.ofReal_re]
    linarith
  have hright : (e (Fin.last n) : ℂ).re < (x : ℂ).re := by
    have hb := (Complex.abs_re_le_norm (e (Fin.last n) : ℂ)).trans
      (hbound _ (e (Fin.last n)).property)
    have hn := le_abs_self (e (Fin.last n) : ℂ).re
    simp only [hx, Complex.ofReal_re]
    linarith
  exact hclass.trans (RiemannRochTop_upper_diamond_full_product A hA R L hRL hbound
    e he ε hε hgap o y x hleft hright (by simp [hy, abs_of_nonneg hL])
    (by simp [hx, abs_of_nonneg hL]) p q hp hq d α β a k.symm hdg hα hβ ha
    (fun t ↦ hk (unitInterval.symm t)) δ hδ)

/-- RiemannRochTop: slit charts, upper strips, and their sides are contractible in the punctured plane. -/
lemma RiemannRochTop_punctured_cut_charts_contractible
    (A : Set ℂ) (hA : A.Finite) (a : ℂ) (ε : ℝ) (hε : 0 < ε)
    (hiso : ∀ b ∈ A, |b.re - a.re| < ε → b = a) :
    ContractibleSpace {z : {z : ℂ // z ∉ A} //
      ∀ b ∈ A, (z : ℂ).re = b.re → (z : ℂ).im < b.im} ∧
    ContractibleSpace {z : {z : ℂ // z ∉ A} //
      |(z : ℂ).re - a.re| < ε ∧ a.im < (z : ℂ).im} ∧
    ContractibleSpace {z : {z : ℂ // z ∉ A} //
      (|(z : ℂ).re - a.re| < ε ∧ a.im < (z : ℂ).im) ∧ (z : ℂ).re < a.re} ∧
    ContractibleSpace {z : {z : ℂ // z ∉ A} //
      (|(z : ℂ).re - a.re| < ε ∧ a.im < (z : ℂ).im) ∧ a.re < (z : ℂ).re} := by
  let S := {z : ℂ | ∀ b ∈ A, z.re = b.re → z.im < b.im}
  let V := {z : ℂ | |z.re - a.re| < ε ∧ a.im < z.im}
  obtain ⟨_, hSA, hS⟩ := RiemannRochTop_finite_slit_domain A hA
  letI : ContractibleSpace S := hS
  have hVA : V ⊆ Aᶜ := by
    intro z hz hza
    exact (ne_of_lt hz.2) (congrArg Complex.im (hiso z hza hz.1)).symm
  have hVnonempty : V.Nonempty := by
    refine ⟨⟨a.re, a.im + 1⟩, ?_, ?_⟩
    · simpa using hε
    · exact lt_add_one _
  letI : ContractibleSpace V :=
    (RiemannRochTop_upper_strip_open_convex a ε).2.contractibleSpace hVnonempty
  obtain ⟨hL, hR, _⟩ := RiemannRochTop_upper_strip_halves a ε hε
  letI : ContractibleSpace ↥(V ∩ {z : ℂ | z.re < a.re}) := hL
  letI : ContractibleSpace ↥(V ∩ {z : ℂ | a.re < z.re}) := hR
  exact ⟨RiemannRochTop_contractible_nested_subset S Aᶜ hSA,
    RiemannRochTop_contractible_nested_subset V Aᶜ hVA,
    RiemannRochTop_contractible_nested_subset (V ∩ {z : ℂ | z.re < a.re}) Aᶜ
      (fun _ hz ↦ hVA hz.1),
    RiemannRochTop_contractible_nested_subset (V ∩ {z : ℂ | a.re < z.re}) Aᶜ
      (fun _ hz ↦ hVA hz.1)⟩

/-- RiemannRochTop: points on the same side of a strip are joined inside its slit overlap. -/
lemma RiemannRochTop_cut_overlap_joined
    (A : Set ℂ) (hA : A.Finite) (a : ℂ) (ha : a ∈ A) (ε : ℝ) (hε : 0 < ε)
    (hiso : ∀ b ∈ A, |b.re - a.re| < ε → b = a)
    (p q : {z : ℂ // z ∉ A})
    (hp : |(p : ℂ).re - a.re| < ε ∧ a.im < (p : ℂ).im)
    (hq : |(q : ℂ).re - a.re| < ε ∧ a.im < (q : ℂ).im)
    (hside : ((p : ℂ).re < a.re ∧ (q : ℂ).re < a.re) ∨
      (a.re < (p : ℂ).re ∧ a.re < (q : ℂ).re)) :
    ∃ L : Path p q, ∀ t,
      (∀ b ∈ A, (L t : ℂ).re = b.re → (L t : ℂ).im < b.im) ∧
      (|(L t : ℂ).re - a.re| < ε ∧ a.im < (L t : ℂ).im) := by
  let B := {z : ℂ // z ∉ A}
  let V := {z : B | |(z : ℂ).re - a.re| < ε ∧ a.im < (z : ℂ).im}
  obtain ⟨_, _, hL, hR⟩ := RiemannRochTop_punctured_cut_charts_contractible A hA a ε hε hiso
  have hover := RiemannRochTop_slit_strip_overlap A a ha ε hiso
  rcases hside with hside | hside
  · let H := V ∩ {z : B | (z : ℂ).re < a.re}
    letI : ContractibleSpace H := hL
    have hconn : IsPathConnected H := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    obtain ⟨L, hL⟩ := hconn.joinedIn p ⟨hp, hside.1⟩ q ⟨hq, hside.2⟩
    refine ⟨L, fun t ↦ ?_⟩
    exact (Set.ext_iff.mp hover (L t : ℂ)).mpr ⟨(hL t).1, ne_of_lt (hL t).2⟩
  · let H := V ∩ {z : B | a.re < (z : ℂ).re}
    letI : ContractibleSpace H := hR
    have hconn : IsPathConnected H := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    obtain ⟨L, hL⟩ := hconn.joinedIn p ⟨hp, hside.1⟩ q ⟨hq, hside.2⟩
    refine ⟨L, fun t ↦ ?_⟩
    exact (Set.ext_iff.mp hover (L t : ℂ)).mpr ⟨(hL t).1, (ne_of_lt (hL t).2).symm⟩

/-- RiemannRochTop: splitting a loop preserves its homotopy class and the two parameter ranges. -/
lemma RiemannRochTop_split_loop {X : Type} [TopologicalSpace X] {x : X}
    (p : Path x x) (u : unitInterval) :
    ∃ d : Path x (p u), ∃ e : Path (p u) x,
      (∀ t, ∃ s : unitInterval, s ≤ u ∧ d t = p s) ∧
      (∀ t, ∃ s : unitInterval, u ≤ s ∧ e t = p s) ∧
      (d.trans e).Homotopic p := by
  let d := (p.subpath 0 u).cast p.source.symm rfl
  let e := (p.subpath u 1).cast rfl p.target.symm
  refine ⟨d, e, ?_, ?_, ?_⟩
  · intro t
    have h : d t ∈ Set.range (p.subpath 0 u) := ⟨t, rfl⟩
    rw [Path.range_subpath_of_le _ _ _ (show (0 : unitInterval) ≤ u from u.property.1)] at h
    obtain ⟨s, hs, heq⟩ := h
    exact ⟨s, hs.2, heq.symm⟩
  · intro t
    have h : e t ∈ Set.range (p.subpath u 1) := ⟨t, rfl⟩
    rw [Path.range_subpath_of_le _ _ _ (unitInterval.le_one u)] at h
    obtain ⟨s, hs, heq⟩ := h
    exact ⟨s, hs.1, heq.symm⟩
  · have h := (Path.Homotopic.subpath_trans_subpath p 0 u 1).pathCast
      p.source.symm p.target.symm
    rw [Path.subpath_zero_one] at h
    exact h

/-- RiemannRochTop: cut-loop homotopy classes depend only on their entry and exit sides. -/
lemma RiemannRochTop_cut_loops_homotopic
    (A : Set ℂ) (hA : A.Finite) (a : ℂ) (ha : a ∈ A) (ε : ℝ) (hε : 0 < ε)
    (hiso : ∀ b ∈ A, |b.re - a.re| < ε → b = a)
    {x p q p' q' : {z : ℂ // z ∉ A}}
    (α : Path x p) (δ : Path p q) (β : Path q x)
    (α' : Path x p') (δ' : Path p' q') (β' : Path q' x)
    (hα : ∀ t, ∀ b ∈ A, (α t : ℂ).re = b.re → (α t : ℂ).im < b.im)
    (hδ : ∀ t, |(δ t : ℂ).re - a.re| < ε ∧ a.im < (δ t : ℂ).im)
    (hβ : ∀ t, ∀ b ∈ A, (β t : ℂ).re = b.re → (β t : ℂ).im < b.im)
    (hα' : ∀ t, ∀ b ∈ A, (α' t : ℂ).re = b.re → (α' t : ℂ).im < b.im)
    (hδ' : ∀ t, |(δ' t : ℂ).re - a.re| < ε ∧ a.im < (δ' t : ℂ).im)
    (hβ' : ∀ t, ∀ b ∈ A, (β' t : ℂ).re = b.re → (β' t : ℂ).im < b.im)
    (hp : ((p : ℂ).re < a.re ∧ (p' : ℂ).re < a.re) ∨
      (a.re < (p : ℂ).re ∧ a.re < (p' : ℂ).re))
    (hq : ((q : ℂ).re < a.re ∧ (q' : ℂ).re < a.re) ∨
      (a.re < (q : ℂ).re ∧ a.re < (q' : ℂ).re)) :
    ((α.trans δ).trans β).Homotopic ((α'.trans δ').trans β') := by
  obtain ⟨L, hL⟩ := RiemannRochTop_cut_overlap_joined A hA a ha ε hε hiso p p'
    (by simpa using hδ 0) (by simpa using hδ' 0) hp
  obtain ⟨R, hR⟩ := RiemannRochTop_cut_overlap_joined A hA a ha ε hε hiso q q'
    (by simpa using hδ 1) (by simpa using hδ' 1) hq
  let S := {z : {z : ℂ // z ∉ A} | ∀ b ∈ A, (z : ℂ).re = b.re → (z : ℂ).im < b.im}
  let V := {z : {z : ℂ // z ∉ A} | |(z : ℂ).re - a.re| < ε ∧ a.im < (z : ℂ).im}
  obtain ⟨hS, hV, _, _⟩ := RiemannRochTop_punctured_cut_charts_contractible A hA a ε hε hiso
  letI : ContractibleSpace S := hS
  letI : ContractibleSpace V := hV
  exact RiemannRochTop_two_chart_loops_homotopic S V α δ β α' δ' β' L R
    hα hδ hβ hα' hδ' hβ' hL hR

/-- RiemannRochTop: left-to-right cut loops represent reversed positive puncture circles. -/
lemma RiemannRochTop_cut_loop_inverse_circle
    (A : Set ℂ) (hA : A.Finite) (a : ℂ) (ha : a ∈ A) (ε : ℝ) (hε : 0 < ε)
    (hiso : ∀ b ∈ A, |b.re - a.re| < ε → b = a)
    {x p q : {z : ℂ // z ∉ A}}
    (α : Path x p) (δ : Path p q) (β : Path q x)
    (hα : ∀ t, ∀ b ∈ A, (α t : ℂ).re = b.re → (α t : ℂ).im < b.im)
    (hδ : ∀ t, |(δ t : ℂ).re - a.re| < ε ∧ a.im < (δ t : ℂ).im)
    (hβ : ∀ t, ∀ b ∈ A, (β t : ℂ).re = b.re → (β t : ℂ).im < b.im)
    (hp : (p : ℂ).re < a.re) (hq : a.re < (q : ℂ).re) :
    ∃ y : {z : ℂ // z ∉ A}, ∃ k : Path x y, ∃ c : Path y y,
      (∀ t, ∀ b ∈ A, (k t : ℂ).re = b.re → (k t : ℂ).im < b.im) ∧
      (∀ t, (c t : ℂ) = a +
        Complex.exp (((Real.pi / 4 + (t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) *
          (ε / 2 : ℝ)) ∧
      ((α.trans δ).trans β).Homotopic ((k.trans c.symm).trans k.symm) := by
  obtain ⟨y, c, hc, hshort, hlong, hy, hleft⟩ :=
    RiemannRochTop_isolating_positive_circle A a ha ε (ε / 2)
      (by linarith) (by linarith) hiso
  let u : unitInterval := ⟨1 / 4, by norm_num⟩
  obtain ⟨d, e, hd, he, hde⟩ := RiemannRochTop_split_loop c u
  let S := {z : {z : ℂ // z ∉ A} | ∀ b ∈ A, (z : ℂ).re = b.re → (z : ℂ).im < b.im}
  have hxS : x ∈ S := by simpa [S] using hα 0
  have hyS : y ∈ S := by simpa [S] using hlong 1 (by norm_num)
  obtain ⟨hS, _, _, _⟩ :=
    RiemannRochTop_punctured_cut_charts_contractible A hA a ε hε hiso
  letI : ContractibleSpace S := hS
  have hconn : IsPathConnected S := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨k, hk⟩ := hconn.joinedIn x hxS y hyS
  have heS : ∀ t, e t ∈ S := by
    intro t
    obtain ⟨s, hs, heq⟩ := he t
    rw [heq]
    exact hlong s hs
  have hdV : ∀ t, |(d t : ℂ).re - a.re| < ε ∧ a.im < (d t : ℂ).im := by
    intro t
    obtain ⟨s, hs, heq⟩ := hd t
    rw [heq]
    exact hshort s hs
  have hke : ∀ t, (k.trans e.symm) t ∈ S := by
    intro t
    have hm := Set.mem_range_self (f := k.trans e.symm) t
    rw [Path.trans_range] at hm
    rcases hm with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]; exact hk s
    · rw [← hs]; exact heS (unitInterval.symm s)
  have hcmp := RiemannRochTop_cut_loops_homotopic A hA a ha ε hε hiso
    α δ β (k.trans e.symm) d.symm k.symm hα hδ hβ hke
    (fun t ↦ hdV (unitInterval.symm t)) (fun t ↦ hk (unitInterval.symm t))
    (Or.inl ⟨hp, hleft⟩) (Or.inr ⟨hq, hy⟩)
  have hrev : (e.symm.trans d.symm).Homotopic c.symm := by
    rw [← Path.trans_symm]
    exact hde.symm₂
  refine ⟨y, k, c, hk, hc, hcmp.trans ?_⟩
  exact ((Path.Homotopic.trans_assoc k e.symm d.symm).hcomp
    (Path.Homotopic.refl k.symm)).trans
      (((Path.Homotopic.refl k).hcomp hrev).hcomp (Path.Homotopic.refl k.symm))

/-- RiemannRochTop: upper diamond cut loops represent the same classes as reference cut loops. -/
lemma RiemannRochTop_upper_diamond_cut_class (A : Set ℂ) (hA : A.Finite)
    (R L ε : ℝ) (hRL : 2 * R < L) (hbound : ∀ z ∈ A, ‖z‖ ≤ R) (hε : 0 < ε)
    (hsep : ∀ a b : A, a ≠ b → 4 * ε ≤ |(a : ℂ).re - (b : ℂ).re|)
    (a : A) (w : ℝ) (hw : ε < w) (hR : |(a : ℂ).re| + ε ≤ R)
    (hiso : ∀ b ∈ A, |b.re - (a : ℂ).re| < w → b = a)
    (o : {z : ℂ // z ∉ A})
    (ho : ∀ b ∈ A, (o : ℂ).re = b.re → (o : ℂ).im < b.im)
    {p₀ q₀ : {z : ℂ // z ∉ A}} (α₀ : Path o p₀) (d₀ : Path p₀ q₀) (β₀ : Path q₀ o)
    (hα₀ : ∀ t b, b ∈ A → (α₀ t : ℂ).re = b.re → (α₀ t : ℂ).im < b.im)
    (hd₀ : ∀ t, |(d₀ t : ℂ).re - (a : ℂ).re| < w ∧ (a : ℂ).im < (d₀ t : ℂ).im)
    (hβ₀ : ∀ t b, b ∈ A → (β₀ t : ℂ).re = b.re → (β₀ t : ℂ).im < b.im)
    (hp₀ : (p₀ : ℂ).re < (a : ℂ).re) (hq₀ : (a : ℂ).re < (q₀ : ℂ).re) :
    ∃ p q : {z : ℂ // z ∉ A}, ∃ α : Path o p, ∃ d : Path p q, ∃ β : Path q o,
      (p : ℂ).re = (a : ℂ).re - ε ∧ (q : ℂ).re = (a : ℂ).re + ε ∧
      (∀ t b, b ∈ A → (α t : ℂ).re = b.re → (α t : ℂ).im < b.im) ∧
      (∀ t, |(d t : ℂ).re - (a : ℂ).re| < w ∧ (a : ℂ).im < (d t : ℂ).im) ∧
      (∀ t b, b ∈ A → (β t : ℂ).re = b.re → (β t : ℂ).im < b.im) ∧
      (∀ t, |(d t : ℂ).re| + (d t : ℂ).im = L) ∧
      FundamentalGroup.fromPath ⟦(α.trans d).trans β⟧ =
        FundamentalGroup.fromPath ⟦(α₀.trans d₀).trans β₀⟧ := by
  obtain ⟨p, q, α, d, β, hp, hq, hα, hd, hβ, hg⟩ :=
    RiemannRochTop_upper_diamond_based_cut A hA R L ε hRL hbound hε hsep a w hw hR o ho
  refine ⟨p, q, α, d, β, hp, hq, hα, hd, hβ, hg, ?_⟩
  apply congrArg FundamentalGroup.fromPath
  apply Quotient.sound
  exact RiemannRochTop_cut_loops_homotopic A hA a a.property w (hε.trans hw) hiso
    α d β α₀ d₀ β₀ hα hd hβ hα₀ hd₀ hβ₀
    (Or.inl ⟨by rw [hp]; linarith, hp₀⟩) (Or.inr ⟨by rw [hq]; linarith, hq₀⟩)

/-- RiemannRochTop: a geometric cut-loop family has ordered representatives on a common upper diamond boundary. -/
lemma RiemannRochTop_upper_diamond_cut_family
    (A : Set ℂ) (hA : A.Finite) (hi : Set.InjOn Complex.re A)
    (w : A → ℝ) (hw : ∀ a, 0 < w a)
    (hiso : ∀ (a : A) (b : ℂ), b ∈ A → |b.re - (a : ℂ).re| < w a → b = a)
    (o : {z : ℂ // z ∉ A})
    (ho : ∀ b ∈ A, (o : ℂ).re = b.re → (o : ℂ).im < b.im)
    (γ : A → FundamentalGroup {z : ℂ // z ∉ A} o)
    (hγ : ∀ a : A, ∃ (p q : {z : ℂ // z ∉ A})
      (α : Path o p) (d : Path p q) (β : Path q o),
      (∀ t b, b ∈ A → (α t : ℂ).re = b.re → (α t : ℂ).im < b.im) ∧
      (∀ t, |(d t : ℂ).re - (a : ℂ).re| < w a ∧ (a : ℂ).im < (d t : ℂ).im) ∧
      (∀ t b, b ∈ A → (β t : ℂ).re = b.re → (β t : ℂ).im < b.im) ∧
      (p : ℂ).re < (a : ℂ).re ∧ (a : ℂ).re < (q : ℂ).re ∧
      FundamentalGroup.fromPath ⟦(α.trans d).trans β⟧ = γ a) :
    ∃ n : ℕ, ∃ e : Fin n ≃ A, ∃ ε R L : ℝ,
      0 < ε ∧ 0 < R ∧ 2 * R < L ∧
      (∀ z ∈ A, ‖z‖ ≤ R) ∧ StrictMono (fun k ↦ (e k : ℂ).re) ∧
      (∀ i j, i < j → (e i : ℂ).re + ε < (e j : ℂ).re - ε) ∧
      (∀ a : A, ∃ (p q : {z : ℂ // z ∉ A})
        (α : Path o p) (d : Path p q) (β : Path q o),
        (p : ℂ).re = (a : ℂ).re - ε ∧ (q : ℂ).re = (a : ℂ).re + ε ∧
        (∀ t b, b ∈ A → (α t : ℂ).re = b.re → (α t : ℂ).im < b.im) ∧
        (∀ t, |(d t : ℂ).re - (a : ℂ).re| < w a ∧ (a : ℂ).im < (d t : ℂ).im) ∧
        (∀ t b, b ∈ A → (β t : ℂ).re = b.re → (β t : ℂ).im < b.im) ∧
        (∀ t, |(d t : ℂ).re| + (d t : ℂ).im = L) ∧
        FundamentalGroup.fromPath ⟦(α.trans d).trans β⟧ = γ a) := by
  obtain ⟨n, e, ε, hε, he, hεw, hgap, hsep⟩ :=
    RiemannRochTop_ordered_cut_intervals A hA hi w hw
  obtain ⟨ρ, hρ, hρA⟩ := hA.isBounded.exists_pos_norm_lt
  let R := ρ + ε
  have hR : 0 < R := by dsimp [R]; linarith
  have hbound : ∀ z ∈ A, ‖z‖ ≤ R := by
    intro z hz
    have := hρA z hz
    dsimp [R]
    linarith
  have hmargin : ∀ a : A, |(a : ℂ).re| + ε ≤ R := by
    intro a
    have := (Complex.abs_re_le_norm (a : ℂ)).trans (le_of_lt (hρA a a.property))
    dsimp [R]
    linarith
  refine ⟨n, e, ε, R, 3 * R, hε, hR, by linarith, hbound, he, hgap, ?_⟩
  intro a
  obtain ⟨p₀, q₀, α₀, d₀, β₀, hα₀, hd₀, hβ₀, hp₀, hq₀, heq₀⟩ := hγ a
  obtain ⟨p, q, α, d, β, hp, hq, hα, hd, hβ, hg, heq⟩ :=
    RiemannRochTop_upper_diamond_cut_class A hA R (3 * R) ε (by linarith)
      hbound hε hsep a (w a) (hεw a) (hmargin a) (hiso a) o ho
      α₀ d₀ β₀ hα₀ hd₀ hβ₀ hp₀ hq₀
  exact ⟨p, q, α, d, β, hp, hq, hα, hd, hβ, hg, heq.trans heq₀⟩

/-- RiemannRochTop: geometric cut families have an ordered outer-circle product relation. -/
lemma RiemannRochTop_cut_family_outer_relation
    (A : Set ℂ) (hA : A.Finite) (hne : A.Nonempty) (hi : Set.InjOn Complex.re A)
    (w : A → ℝ) (hw : ∀ a, 0 < w a)
    (hiso : ∀ (a : A) (b : ℂ), b ∈ A → |b.re - (a : ℂ).re| < w a → b = a)
    (o : {z : ℂ // z ∉ A})
    (ho : ∀ b ∈ A, (o : ℂ).re = b.re → (o : ℂ).im < b.im)
    (γ : A → FundamentalGroup {z : ℂ // z ∉ A} o)
    (hγ : ∀ a : A, ∃ (p q : {z : ℂ // z ∉ A})
      (α : Path o p) (d : Path p q) (β : Path q o),
      (∀ t b, b ∈ A → (α t : ℂ).re = b.re → (α t : ℂ).im < b.im) ∧
      (∀ t, |(d t : ℂ).re - (a : ℂ).re| < w a ∧ (a : ℂ).im < (d t : ℂ).im) ∧
      (∀ t b, b ∈ A → (β t : ℂ).re = b.re → (β t : ℂ).im < b.im) ∧
      (p : ℂ).re < (a : ℂ).re ∧ (a : ℂ).re < (q : ℂ).re ∧
      FundamentalGroup.fromPath ⟦(α.trans d).trans β⟧ = γ a) :
    ∃ n : ℕ, ∃ e : Fin (n + 1) ≃ A, ∃ R L : ℝ,
      0 < R ∧ 2 * R < L ∧ (∀ z ∈ A, ‖z‖ ≤ R) ∧
      StrictMono (fun i ↦ (e i : ℂ).re) ∧
      ∃ x : {z : ℂ // z ∉ A}, ∃ k : Path o x, ∃ c : Path x x,
        (∀ t b, b ∈ A → (k t : ℂ).re = b.re → (k t : ℂ).im < b.im) ∧
        (∀ t, (c t : ℂ) =
          Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * (L : ℂ)) ∧
        FundamentalGroup.fromPath ⟦(k.trans c.symm).trans k.symm⟧ =
          (List.ofFn (fun i ↦ γ (e i))).reverse.prod := by
  obtain ⟨n, e, ε, R, L, hε, hR, hRL, hbound, he, hgap, hfam⟩ :=
    RiemannRochTop_upper_diamond_cut_family A hA hi w hw hiso o ho γ hγ
  cases n with
  | zero =>
    obtain ⟨a, ha⟩ := hne
    exact Fin.elim0 (e.symm ⟨a, ha⟩)
  | succ n =>
    choose p q α d β hp hq hα hd hβ hdg hclass using hfam
    obtain ⟨x, k, c, _, hk, hc⟩ := RiemannRochTop_plane_outer_circle_stem A hA R L
      (by linarith) (by linarith) hbound o ho
    refine ⟨n, e, R, L, hR, hRL, hbound, he, x, k, c, hk, hc, ?_⟩
    have h := RiemannRochTop_outer_circle_cut_product A hA R L hRL hbound e he ε hε
      (fun i ↦ (hgap i.castSucc i.succ Fin.castSucc_lt_succ).le) o x c hc k hk
      (fun i ↦ p (e i)) (fun i ↦ q (e i)) (fun i ↦ hp (e i)) (fun i ↦ hq (e i))
      (fun i ↦ d (e i)) (fun i ↦ α (e i)) (fun i ↦ β (e i))
      (fun i ↦ hdg (e i)) (fun i ↦ hα (e i)) (fun i ↦ hβ (e i))
    simpa only [hclass] using h

/-- RiemannRochTop: a cut loop entering and leaving on the same side is null-homotopic. -/
lemma RiemannRochTop_cut_loop_same_side
    (A : Set ℂ) (hA : A.Finite) (a : ℂ) (ha : a ∈ A) (ε : ℝ) (hε : 0 < ε)
    (hiso : ∀ b ∈ A, |b.re - a.re| < ε → b = a)
    {x p q : {z : ℂ // z ∉ A}} (α : Path x p) (δ : Path p q) (β : Path q x)
    (hα : ∀ t, ∀ b ∈ A, (α t : ℂ).re = b.re → (α t : ℂ).im < b.im)
    (hδ : ∀ t, |(δ t : ℂ).re - a.re| < ε ∧ a.im < (δ t : ℂ).im)
    (hβ : ∀ t, ∀ b ∈ A, (β t : ℂ).re = b.re → (β t : ℂ).im < b.im)
    (hside : ((p : ℂ).re < a.re ∧ (q : ℂ).re < a.re) ∨
      (a.re < (p : ℂ).re ∧ a.re < (q : ℂ).re)) :
    ((α.trans δ).trans β).Homotopic (Path.refl x) := by
  obtain ⟨D, hD⟩ := RiemannRochTop_cut_overlap_joined A hA a ha ε hε hiso p q
    (by simpa using hδ 0) (by simpa using hδ 1) hside
  let S := {z : {z : ℂ // z ∉ A} | ∀ b ∈ A, (z : ℂ).re = b.re → (z : ℂ).im < b.im}
  let V := {z : {z : ℂ // z ∉ A} | |(z : ℂ).re - a.re| < ε ∧ a.im < (z : ℂ).im}
  obtain ⟨hS, hV, _, _⟩ := RiemannRochTop_punctured_cut_charts_contractible A hA a ε hε hiso
  letI : ContractibleSpace S := hS
  letI : ContractibleSpace V := hV
  have hmid := RiemannRochTop_paths_homotopic_in_subset V δ D hδ (fun t ↦ (hD t).2)
  apply (((Path.Homotopic.refl α).hcomp hmid).hcomp (Path.Homotopic.refl β)).trans
  have hloop : Set.range ((α.trans D).trans β) ⊆ S := by
    rw [Path.trans_range, Path.trans_range]
    exact Set.union_subset
      (Set.union_subset (Set.range_subset_iff.mpr hα)
        (Set.range_subset_iff.mpr (fun t ↦ (hD t).1))) (Set.range_subset_iff.mpr hβ)
  apply RiemannRochTop_paths_homotopic_in_subset S _ _ (Set.range_subset_iff.mp hloop)
  intro t
  simpa [S] using hα 0

/-- RiemannRochTop: a strip excursion is trivial or traverses its reference cut loop in either direction. -/
lemma RiemannRochTop_cut_loop_three_cases
    (A : Set ℂ) (hA : A.Finite) (a : ℂ) (ha : a ∈ A) (ε : ℝ) (hε : 0 < ε)
    (hiso : ∀ b ∈ A, |b.re - a.re| < ε → b = a)
    {x p q p₀ q₀ : {z : ℂ // z ∉ A}}
    (α : Path x p) (δ : Path p q) (β : Path q x)
    (α₀ : Path x p₀) (δ₀ : Path p₀ q₀) (β₀ : Path q₀ x)
    (hα : ∀ t, ∀ b ∈ A, (α t : ℂ).re = b.re → (α t : ℂ).im < b.im)
    (hδ : ∀ t, |(δ t : ℂ).re - a.re| < ε ∧ a.im < (δ t : ℂ).im)
    (hβ : ∀ t, ∀ b ∈ A, (β t : ℂ).re = b.re → (β t : ℂ).im < b.im)
    (hα₀ : ∀ t, ∀ b ∈ A, (α₀ t : ℂ).re = b.re → (α₀ t : ℂ).im < b.im)
    (hδ₀ : ∀ t, |(δ₀ t : ℂ).re - a.re| < ε ∧ a.im < (δ₀ t : ℂ).im)
    (hβ₀ : ∀ t, ∀ b ∈ A, (β₀ t : ℂ).re = b.re → (β₀ t : ℂ).im < b.im)
    (hp₀ : (p₀ : ℂ).re < a.re) (hq₀ : a.re < (q₀ : ℂ).re) :
    ((α.trans δ).trans β).Homotopic (Path.refl x) ∨
      ((α.trans δ).trans β).Homotopic ((α₀.trans δ₀).trans β₀) ∨
      ((α.trans δ).trans β).Homotopic (((α₀.trans δ₀).trans β₀).symm) := by
  have hpne : (p : ℂ).re ≠ a.re := by
    intro he
    have hlo : (p : ℂ).im < a.im := by simpa using hα 1 a ha (by simpa using he)
    have hhi : a.im < (p : ℂ).im := by simpa using (hδ 0).2
    exact (not_lt_of_gt hhi) hlo
  have hqne : (q : ℂ).re ≠ a.re := by
    intro he
    have hlo : (q : ℂ).im < a.im := by simpa using hβ 0 a ha (by simpa using he)
    have hhi : a.im < (q : ℂ).im := by simpa using (hδ 1).2
    exact (not_lt_of_gt hhi) hlo
  rcases lt_or_gt_of_ne hpne with hp | hp <;> rcases lt_or_gt_of_ne hqne with hq | hq
  · exact Or.inl (RiemannRochTop_cut_loop_same_side A hA a ha ε hε hiso α δ β
      hα hδ hβ (Or.inl ⟨hp, hq⟩))
  · exact Or.inr (Or.inl (RiemannRochTop_cut_loops_homotopic A hA a ha ε hε hiso
      α δ β α₀ δ₀ β₀ hα hδ hβ hα₀ hδ₀ hβ₀ (Or.inl ⟨hp, hp₀⟩) (Or.inr ⟨hq, hq₀⟩)))
  · right; right
    have h := RiemannRochTop_cut_loops_homotopic A hA a ha ε hε hiso
      α δ β β₀.symm δ₀.symm α₀.symm hα hδ hβ
      (fun t ↦ hβ₀ (unitInterval.symm t)) (fun t ↦ hδ₀ (unitInterval.symm t))
      (fun t ↦ hα₀ (unitInterval.symm t)) (Or.inr ⟨hp, hq₀⟩) (Or.inl ⟨hq, hp₀⟩)
    apply h.trans
    rw [Path.trans_symm, Path.trans_symm]
    exact Path.Homotopic.trans_assoc _ _ _
  · exact Or.inl (RiemannRochTop_cut_loop_same_side A hA a ha ε hε hiso α δ β
      hα hδ hβ (Or.inr ⟨hp, hq⟩))

/-- RiemannRochTop: subgroup membership of based segments propagates to their concatenation. -/
lemma RiemannRochTop_concat_based_loop_mem
    {X : Type} [TopologicalSpace X] (o : X) {n : ℕ}
    (p : Fin (n + 1) → X)
    (d : (k : Fin n) → Path (p k.castSucc) (p k.succ))
    (a : (k : Fin (n + 1)) → Path o (p k)) (H : Subgroup (FundamentalGroup X o))
    (hd : ∀ k, FundamentalGroup.fromPath
      ⟦(a k.castSucc).trans ((d k).trans (a k.succ).symm)⟧ ∈ H) :
    FundamentalGroup.fromPath ⟦(a 0).trans ((Path.concat p d).trans (a (Fin.last n)).symm)⟧ ∈ H := by
  rw [RiemannRochTop_concat_based_loop_class]
  apply H.list_prod_mem
  intro g hg
  simp only [List.mem_reverse, List.mem_ofFn] at hg
  obtain ⟨k, rfl⟩ := hg
  exact hd k

/-- RiemannRochTop: basing the full subpath gives the original loop with its basepoint stem. -/
lemma RiemannRochTop_based_subpath_endpoints
    {X : Type} [TopologicalSpace X] (x : X) (s : (y : X) → Path x y) (c : Path x x) :
    (s (c 0)).trans ((c.subpath 0 1).trans (s (c 1)).symm) =
      (s x).trans (c.trans (s x).symm) := by
  have h0 : (s (c 0) : unitInterval → X) = s x :=
    congrArg (fun y ↦ (s y : unitInterval → X)) c.source
  have h1 : (s (c 1) : unitInterval → X) = s x :=
    congrArg (fun y ↦ (s y : unitInterval → X)) c.target
  ext t
  simp only [Path.trans_apply, Path.symm_apply, Path.subpath_zero_one, Path.cast_coe,
    h0, h1]

/-- RiemannRochTop: based segments in an open cover detect the whole fundamental group. -/
lemma RiemannRochTop_open_cover_subgroup_eq_top
    {ι X : Type} [TopologicalSpace X] (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ y, ∃ i, y ∈ U i) (x : X) (s : (y : X) → Path x y)
    (hs : (s x).Homotopic (Path.refl x)) (H : Subgroup (FundamentalGroup X x))
    (hlocal : ∀ i {y z : X} (d : Path y z), (∀ t, d t ∈ U i) →
      FundamentalGroup.fromPath ⟦(s y).trans (d.trans (s z).symm)⟧ ∈ H) : H = ⊤ := by
  suffices hall : ∀ c : Path x x, FundamentalGroup.fromPath ⟦c⟧ ∈ H by
    apply top_unique
    intro g _
    obtain ⟨c, hc⟩ := Quotient.exists_rep g.asHom
    have heq : FundamentalGroup.fromPath ⟦c⟧ = g := congrArg FundamentalGroup.fromPath hc
    exact heq ▸ hall c
  intro c
  obtain ⟨N, t, ht0, ht1, hsub⟩ := RiemannRochTop_open_cover_subpaths U hU hcover c
  have hchain := RiemannRochTop_concat_based_loop_mem x (c ∘ t)
    (fun k ↦ c.subpath (t k.castSucc) (t k.succ)) (fun k ↦ s (c (t k))) H
    (fun k ↦ by obtain ⟨i, hi⟩ := hsub k; exact hlocal i _ hi)
  let based (u v : unitInterval) : Path x x :=
    (s (c u)).trans ((c.subpath u v).trans (s (c v)).symm)
  have hhom := (Path.Homotopic.refl (s (c (t 0)))).hcomp
    ((Path.Homotopic.concat_subpath c t).hcomp
      (Path.Homotopic.refl ((s (c (t (Fin.last N)))).symm)))
  have heq := congrArg FundamentalGroup.fromPath (Quotient.sound hhom)
  have hmem : FundamentalGroup.fromPath ⟦based (t 0) (t (Fin.last N))⟧ ∈ H := heq ▸ hchain
  have hend := congrArg (fun d : Path x x ↦ FundamentalGroup.fromPath ⟦d⟧)
    (congrArg₂ based ht0 ht1)
  have hfull : FundamentalGroup.fromPath ⟦based 0 1⟧ ∈ H := hend ▸ hmem
  change FundamentalGroup.fromPath
    ⟦(s (c 0)).trans ((c.subpath 0 1).trans (s (c 1)).symm)⟧ ∈ H at hfull
  rw [RiemannRochTop_based_subpath_endpoints] at hfull
  have hsrev : (s x).symm.Homotopic (Path.refl x) := by simpa using hs.symm₂
  have hfinal := (hs.hcomp ((Path.Homotopic.refl c).hcomp hsrev)).trans
    ((Path.Homotopic.refl_trans (c.trans (Path.refl x))).trans
      (Path.Homotopic.trans_refl c))
  exact (congrArg FundamentalGroup.fromPath (Quotient.sound hfinal)) ▸ hfull

/-- RiemannRochTop: a central path-connected chart supplies compatible stems for a star cover. -/
lemma RiemannRochTop_star_cover_stems
    {ι X : Type} [TopologicalSpace X] (S : Set X) (V : ι → Set X)
    (hS : IsPathConnected S) (hV : ∀ i, IsPathConnected (V i))
    (hcover : ∀ y, y ∈ S ∨ ∃ i, y ∈ V i)
    (huniq : ∀ i j y, y ∈ V i → y ∈ V j → y ∉ S → i = j)
    (hanchor : ∀ i, (S ∩ V i).Nonempty) (x : X) (hx : x ∈ S) :
    ∃ s : (y : X) → Path x y,
      (∀ y, y ∈ S → ∀ t, s y t ∈ S) ∧
      ∀ i y, y ∈ V i → y ∉ S →
        ∃ p, p ∈ S ∧ p ∈ V i ∧ ∃ (α : Path x p) (δ : Path p y),
          (∀ t, α t ∈ S) ∧ (∀ t, δ t ∈ V i) ∧ s y = α.trans δ := by
  have hex (y : X) : ∃ s : Path x y,
      (y ∈ S → ∀ t, s t ∈ S) ∧
      ∀ i, y ∈ V i → y ∉ S →
        ∃ p, p ∈ S ∧ p ∈ V i ∧ ∃ (α : Path x p) (δ : Path p y),
          (∀ t, α t ∈ S) ∧ (∀ t, δ t ∈ V i) ∧ s = α.trans δ := by
    by_cases hy : y ∈ S
    · obtain ⟨s, hs⟩ := hS.joinedIn x hx y hy
      exact ⟨s, fun _ ↦ hs, fun _ _ hn ↦ (hn hy).elim⟩
    · obtain ⟨i, hi⟩ := (hcover y).resolve_left hy
      obtain ⟨p, hpS, hpV⟩ := hanchor i
      obtain ⟨α, hα⟩ := hS.joinedIn x hx p hpS
      obtain ⟨δ, hδ⟩ := (hV i).joinedIn p hpV y hi
      refine ⟨α.trans δ, fun hn ↦ (hy hn).elim, ?_⟩
      intro j hj _
      have hij := huniq i j y hi hj hy
      subst j
      exact ⟨p, hpS, hpV, α, δ, hα, hδ, rfl⟩
  choose s hs hrep using hex
  exact ⟨s, hs, fun i y ↦ hrep y i⟩

/-- RiemannRochTop: internal pieces of stems can be moved into a based loop's middle path. -/
lemma RiemannRochTop_rebase_internal_segments
    {X : Type} [TopologicalSpace X] {x p y z q : X}
    (α : Path x p) (P : Path p y) (d : Path y z) (β : Path x q) (Q : Path q z) :
    ((α.trans P).trans (d.trans (β.trans Q).symm)).Homotopic
      ((α.trans ((P.trans d).trans Q.symm)).trans β.symm) := by
  rw [Path.trans_symm]
  apply (Path.Homotopic.trans_assoc α P (d.trans (Q.symm.trans β.symm))).trans
  apply ((Path.Homotopic.refl α).hcomp
    ((Path.Homotopic.trans_assoc P d (Q.symm.trans β.symm)).symm.trans
      (Path.Homotopic.trans_assoc (P.trans d) Q.symm β.symm).symm)).trans
  exact (Path.Homotopic.trans_assoc α ((P.trans d).trans Q.symm) β.symm).symm

/-- RiemannRochTop: excursions from a simply connected central chart generate a star cover. -/
lemma RiemannRochTop_star_cover_subgroup_eq_top
    {ι X : Type} [TopologicalSpace X] (S : Set X) (V : ι → Set X)
    [SimplyConnectedSpace S] (hSopen : IsOpen S) (hVopen : ∀ i, IsOpen (V i))
    (hVconn : ∀ i, IsPathConnected (V i))
    (hcover : ∀ y, y ∈ S ∨ ∃ i, y ∈ V i)
    (huniq : ∀ i j y, y ∈ V i → y ∈ V j → y ∉ S → i = j)
    (hanchor : ∀ i, (S ∩ V i).Nonempty) (x : X) (hx : x ∈ S)
    (H : Subgroup (FundamentalGroup X x))
    (hexc : ∀ i {p q : X} (α : Path x p) (δ : Path p q) (β : Path q x),
      (∀ t, α t ∈ S) → (∀ t, δ t ∈ V i) → (∀ t, β t ∈ S) →
      FundamentalGroup.fromPath ⟦(α.trans δ).trans β⟧ ∈ H) : H = ⊤ := by
  have hSconn : IsPathConnected S := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨s, hs, hrep⟩ := RiemannRochTop_star_cover_stems S V hSconn hVconn
    hcover huniq hanchor x hx
  have rep (i : ι) (y : X) (hy : y ∈ V i) :
      ∃ p, p ∈ S ∧ p ∈ V i ∧ ∃ (α : Path x p) (P : Path p y),
        (∀ t, α t ∈ S) ∧ (∀ t, P t ∈ V i) ∧ (s y).Homotopic (α.trans P) := by
    by_cases hyS : y ∈ S
    · exact ⟨y, hyS, hy, s y, Path.refl y, hs y hyS, fun _ ↦ hy,
        (Path.Homotopic.trans_refl (s y)).symm⟩
    · obtain ⟨p, hpS, hpV, α, P, hα, hP, he⟩ := hrep i y hy hyS
      exact ⟨p, hpS, hpV, α, P, hα, hP, by rw [he]⟩
  let U : Option ι → Set X := fun i ↦ i.elim S V
  have hU : ∀ i, IsOpen (U i) := by
    intro i
    cases i with
    | none => exact hSopen
    | some i => exact hVopen i
  have hcov : ∀ y, ∃ i, y ∈ U i := by
    intro y
    rcases hcover y with hy | ⟨i, hi⟩
    · exact ⟨none, hy⟩
    · exact ⟨some i, hi⟩
  have hsbase := RiemannRochTop_paths_homotopic_in_subset S (s x) (Path.refl x)
    (hs x hx) (fun _ ↦ hx)
  apply RiemannRochTop_open_cover_subgroup_eq_top U hU hcov x s hsbase H
  intro i y z d hd
  cases i with
  | none =>
    change ∀ t, d t ∈ S at hd
    have hy : y ∈ S := by simpa using hd 0
    have hz : z ∈ S := by simpa using hd 1
    have hm : Set.range ((s y).trans (d.trans (s z).symm)) ⊆ S := by
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      exact Set.union_subset (Set.range_subset_iff.mpr (hs y hy))
        (Set.union_subset (Set.range_subset_iff.mpr hd) (Set.range_subset_iff.mpr (hs z hz)))
    have hnull := RiemannRochTop_paths_homotopic_in_subset S _ (Path.refl x)
      (Set.range_subset_iff.mp hm) (fun _ ↦ hx)
    have he : FundamentalGroup.fromPath ⟦(s y).trans (d.trans (s z).symm)⟧ = 1 :=
      congrArg FundamentalGroup.fromPath (Quotient.sound hnull)
    exact he.symm ▸ H.one_mem
  | some i =>
    change ∀ t, d t ∈ V i at hd
    obtain ⟨p, _, _, α, P, hα, hP, hsy⟩ := rep i y (by simpa using hd 0)
    obtain ⟨q, _, _, β, Q, hβ, hQ, hsz⟩ := rep i z (by simpa using hd 1)
    have hmove := (hsy.hcomp ((Path.Homotopic.refl d).hcomp hsz.symm₂)).trans
      (RiemannRochTop_rebase_internal_segments α P d β Q)
    have hmiddle : ∀ t, (P.trans d).trans Q.symm t ∈ V i := by
      apply Set.range_subset_iff.mp
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      exact Set.union_subset
        (Set.union_subset (Set.range_subset_iff.mpr hP) (Set.range_subset_iff.mpr hd))
        (Set.range_subset_iff.mpr hQ)
    have hmem := hexc i α ((P.trans d).trans Q.symm) β.symm hα hmiddle
      (fun t ↦ hβ (unitInterval.symm t))
    exact (congrArg FundamentalGroup.fromPath (Quotient.sound hmove)).symm ▸ hmem

/-- RiemannRochTop: geometric cut loops generate the fundamental group of the punctured plane. -/
lemma RiemannRochTop_cut_loop_family_generates
    (A : Set ℂ) (hA : A.Finite) (ε : A → ℝ) (hε : ∀ a, 0 < ε a)
    (hiso : ∀ (a : A) (b : ℂ), b ∈ A → |b.re - (a : ℂ).re| < ε a → b = a)
    (x : {z : ℂ // z ∉ A})
    (hx : ∀ b ∈ A, (x : ℂ).re = b.re → (x : ℂ).im < b.im)
    (γ : A → FundamentalGroup {z : ℂ // z ∉ A} x)
    (hγ : ∀ a : A, ∃ (p q : {z : ℂ // z ∉ A})
      (α : Path x p) (δ : Path p q) (β : Path q x),
      (∀ t, ∀ b ∈ A, (α t : ℂ).re = b.re → (α t : ℂ).im < b.im) ∧
      (∀ t, |(δ t : ℂ).re - (a : ℂ).re| < ε a ∧ (a : ℂ).im < (δ t : ℂ).im) ∧
      (∀ t, ∀ b ∈ A, (β t : ℂ).re = b.re → (β t : ℂ).im < b.im) ∧
      (p : ℂ).re < (a : ℂ).re ∧ (a : ℂ).re < (q : ℂ).re ∧
      FundamentalGroup.fromPath ⟦(α.trans δ).trans β⟧ = γ a) :
    Subgroup.closure (Set.range γ) = ⊤ := by
  choose p q α δ β hα hδ hβ hp hq heq using hγ
  let B := {z : ℂ // z ∉ A}
  let S₀ := {z : ℂ | ∀ b ∈ A, z.re = b.re → z.im < b.im}
  let S := {z : B | ∀ b ∈ A, (z : ℂ).re = b.re → (z : ℂ).im < b.im}
  let V : A → Set B := fun a ↦
    {z : B | |(z : ℂ).re - (a : ℂ).re| < ε a ∧ (a : ℂ).im < (z : ℂ).im}
  have hSdata := RiemannRochTop_finite_slit_domain A hA
  letI : ContractibleSpace S₀ := hSdata.2.2
  letI : ContractibleSpace S :=
    RiemannRochTop_contractible_nested_subset S₀ Aᶜ hSdata.2.1
  have hSopen : IsOpen S := hSdata.1.preimage continuous_subtype_val
  have hVopen : ∀ a, IsOpen (V a) := fun a ↦
    (RiemannRochTop_upper_strip_open_convex a (ε a)).1.preimage continuous_subtype_val
  have hVconn : ∀ a, IsPathConnected (V a) := by
    intro a
    letI : ContractibleSpace (V a) :=
      (RiemannRochTop_punctured_cut_charts_contractible A hA a (ε a) (hε a) (hiso a)).2.1
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hcover : ∀ y : B, y ∈ S ∨ ∃ a, y ∈ V a := by
    intro y
    have hy : (y : ℂ) ∈ Aᶜ := y.property
    rw [RiemannRochTop_slit_strip_cover_of_widths A ε hε hiso] at hy
    rcases hy with hy | hy
    · exact Or.inl hy
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hy
      exact Or.inr ⟨a, ha⟩
  have huniq : ∀ i j (y : B), y ∈ V i → y ∈ V j → y ∉ S → i = j := by
    intro i j y hi hj hn
    change ¬(∀ b ∈ A, (y : ℂ).re = b.re → (y : ℂ).im < b.im) at hn
    push_neg at hn
    obtain ⟨b, hb, hre, _⟩ := hn
    have hbi := hiso i b hb (by rw [← hre]; exact hi.1)
    have hbj := hiso j b hb (by rw [← hre]; exact hj.1)
    exact Subtype.ext (hbi.symm.trans hbj)
  have hanchor : ∀ a, (S ∩ V a).Nonempty := by
    intro a
    exact ⟨p a, by simpa [S] using hα a 1, by simpa [V] using hδ a 0⟩
  let H := Subgroup.closure (Set.range γ)
  change H = ⊤
  apply RiemannRochTop_star_cover_subgroup_eq_top S V hSopen hVopen hVconn
    hcover huniq hanchor x hx H
  intro a p' q' α' δ' β' hα' hδ' hβ'
  have hgen : γ a ∈ H := Subgroup.subset_closure (Set.mem_range_self a)
  rcases RiemannRochTop_cut_loop_three_cases A hA a a.property (ε a) (hε a) (hiso a)
    α' δ' β' (α a) (δ a) (β a) hα' hδ' hβ' (hα a) (hδ a) (hβ a) (hp a) (hq a)
      with hn | hf | hr
  · have he : FundamentalGroup.fromPath ⟦(α'.trans δ').trans β'⟧ = 1 :=
      congrArg FundamentalGroup.fromPath (Quotient.sound hn)
    exact he.symm ▸ H.one_mem
  · have he := (congrArg FundamentalGroup.fromPath (Quotient.sound hf)).trans (heq a)
    exact he.symm ▸ hgen
  · have href : FundamentalGroup.fromPath ⟦(((α a).trans (δ a)).trans (β a)).symm⟧ =
        (γ a)⁻¹ := by
      change (FundamentalGroup.fromPath ⟦((α a).trans (δ a)).trans (β a)⟧)⁻¹ = (γ a)⁻¹
      exact congrArg (fun g ↦ g⁻¹) (heq a)
    have he := (congrArg FundamentalGroup.fromPath (Quotient.sound hr)).trans href
    exact he.symm ▸ H.inv_mem hgen

/-- RiemannRochTop: geometric cut loops satisfy the free-group universal property. -/
lemma RiemannRochTop_cut_loops_universal_property
    (A : Set ℂ) (hA : A.Finite) (hi : Set.InjOn Complex.re A)
    (x : {z : ℂ // z ∉ A})
    (hx : ∀ b ∈ A, (x : ℂ).re = b.re → (x : ℂ).im < b.im) :
    ∃ ε : A → ℝ, (∀ a, 0 < ε a) ∧
      (∀ (a : A) (b : ℂ), b ∈ A → |b.re - (a : ℂ).re| < ε a → b = a) ∧
      ∃ γ : A → FundamentalGroup {z : ℂ // z ∉ A} x,
        (∀ a : A, ∃ (p q : {z : ℂ // z ∉ A})
          (α : Path x p) (δ : Path p q) (β : Path q x),
          (∀ t, ∀ b ∈ A, (α t : ℂ).re = b.re → (α t : ℂ).im < b.im) ∧
          (∀ t, |(δ t : ℂ).re - (a : ℂ).re| < ε a ∧ (a : ℂ).im < (δ t : ℂ).im) ∧
          (∀ t, ∀ b ∈ A, (β t : ℂ).re = b.re → (β t : ℂ).im < b.im) ∧
          (p : ℂ).re < (a : ℂ).re ∧ (a : ℂ).re < (q : ℂ).re ∧
          FundamentalGroup.fromPath ⟦(α.trans δ).trans β⟧ = γ a) ∧
        Subgroup.closure (Set.range γ) = ⊤ ∧
        ∀ (G : Type) [Group G] (k : A → G),
          ∃! φ : FundamentalGroup {z : ℂ // z ∉ A} x →* G, ∀ a, φ (γ a) = k a := by
  obtain ⟨ε, hε, hiso, γ, hgeom, hex⟩ := RiemannRochTop_cut_loops_prescribed_images A hA hi x hx
  have hgen := RiemannRochTop_cut_loop_family_generates A hA ε hε hiso x hx γ hgeom
  refine ⟨ε, hε, hiso, γ, hgeom, hgen, ?_⟩
  intro G _ k
  obtain ⟨φ, hφ⟩ := hex G k
  refine ⟨φ, hφ, ?_⟩
  intro ψ hψ
  apply MonoidHom.eq_of_eqOn_dense hgen
  rintro _ ⟨a, rfl⟩
  exact (hψ a).trans (hφ a).symm

/-- RiemannRochTop: reversing the middle loop inverts its stem-conjugated class. -/
lemma RiemannRochTop_based_reverse_class {X : Type} [TopologicalSpace X]
    {x y : X} (k : Path x y) (c : Path y y) :
    FundamentalGroup.fromPath ⟦(k.trans c.symm).trans k.symm⟧ =
      (FundamentalGroup.fromPath ⟦(k.trans c).trans k.symm⟧)⁻¹ := by
  change FundamentalGroup.fromPath ⟦(k.trans c.symm).trans k.symm⟧ =
    FundamentalGroup.fromPath ⟦((k.trans c).trans k.symm).symm⟧
  rw [Path.trans_symm, Path.trans_symm, Path.symm_symm]
  exact congrArg FundamentalGroup.fromPath
    (Quotient.sound (Path.Homotopic.trans_assoc k c.symm k.symm))

/-- RiemannRochTop: each inverse cut-loop class has a positive circle representative in an isolated disk. -/
lemma RiemannRochTop_cut_inverse_positive_circle
    (A : Set ℂ) (hA : A.Finite) (a : ℂ) (ha : a ∈ A) (ε : ℝ) (hε : 0 < ε)
    (hiso : ∀ b ∈ A, |b.re - a.re| < ε → b = a)
    {o p q : {z : ℂ // z ∉ A}} (α : Path o p) (δ : Path p q) (β : Path q o)
    (hα : ∀ t b, b ∈ A → (α t : ℂ).re = b.re → (α t : ℂ).im < b.im)
    (hδ : ∀ t, |(δ t : ℂ).re - a.re| < ε ∧ a.im < (δ t : ℂ).im)
    (hβ : ∀ t b, b ∈ A → (β t : ℂ).re = b.re → (β t : ℂ).im < b.im)
    (hp : (p : ℂ).re < a.re) (hq : a.re < (q : ℂ).re) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < ε ∧
      (∀ z : ℂ, ‖z‖ < ε → z ≠ 0 → a + z ∉ A) ∧
      ∃ (y : {z : ℂ // z ∉ A}) (k : Path o y) (c : Path y y),
        (∀ t b, b ∈ A → (k t : ℂ).re = b.re → (k t : ℂ).im < b.im) ∧
        (∀ t, (c t : ℂ) = a +
          Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w) ∧
        FundamentalGroup.fromPath ⟦(k.trans c).trans k.symm⟧ =
          (FundamentalGroup.fromPath ⟦(α.trans δ).trans β⟧)⁻¹ := by
  obtain ⟨y, k, c, hk, hc, hloop⟩ :=
    RiemannRochTop_cut_loop_inverse_circle A hA a ha ε hε hiso α δ β hα hδ hβ hp hq
  let w : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * (ε / 2 : ℝ)
  have hw : w ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith)))
  have hnorm : ‖w‖ < ε := by
    simp only [w, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (show 0 < ε / 2 by linarith)]
    linarith
  have hdisk : ∀ z : ℂ, ‖z‖ < ε → z ≠ 0 → a + z ∉ A := by
    intro z hz hz0 hmem
    have heq := hiso (a + z) hmem (by
      simpa only [Complex.add_re, add_sub_cancel_left] using
        (Complex.abs_re_le_norm z).trans_lt hz)
    exact hz0 (add_left_cancel (heq.trans (add_zero a).symm))
  refine ⟨w, hw, hnorm, hdisk, y, k, c, hk, ?_, ?_⟩
  · intro t
    rw [hc t]
    congr 1
    dsimp only [w]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  · have heq : FundamentalGroup.fromPath ⟦(α.trans δ).trans β⟧ =
        (FundamentalGroup.fromPath ⟦(k.trans c).trans k.symm⟧)⁻¹ :=
      (congrArg FundamentalGroup.fromPath (Quotient.sound hloop)).trans
        (RiemannRochTop_based_reverse_class k c)
    rw [heq, inv_inv]

end HodgeLean.Foundations.Program
