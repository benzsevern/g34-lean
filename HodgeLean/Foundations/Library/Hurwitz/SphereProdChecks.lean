module

public import HodgeLean.Foundations.Library.Hurwitz.SphereProd
public import HodgeLean.Foundations.Library.Hurwitz.SphereProdProofs
public import Mathlib.Tactic.NormNum

/-! Contract checks, a concrete evaluation and falsifiers for unit C3 (`SphereProd.lean`). -/

public section

noncomputable section

open Filter Topology
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Program.BranchedFamilyCharts

namespace HodgeLean.Foundations.Library.Hurwitz.SphereProdChecks

/-- Contract: `p` is proper and has finite, hence compact, fibres. -/
theorem chainc_c3_proper_finite_contract {B G : Type} [TopologicalSpace B] [Group G] [Finite G]
    {r : ℕ} {cover : B → GaloisCurveCover G r} (T : TopologicalCoverFamily cover)
    (q : B × OnePoint ℂ) :
    IsProperMap T.sphereProd ∧ (T.sphereProd ⁻¹' {q}).Finite ∧
      IsCompact (T.sphereProd ⁻¹' {q}) :=
  ⟨T.sphereProd_isProperMap, T.sphereProd_finite_fibres q,
    (T.sphereProd_finite_fibres q).isCompact⟩

/-- Contract and non-vacuity of the punctured part: for a moving power chart on the total space,
the neighbourhood is open, contains the branch point, its punctured part is nonempty, and the
branch point itself is not in the punctured part. -/
theorem chainc_c3_punctured_contract {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {cover : B → GaloisCurveCover G r} (T : TopologicalCoverFamily cover) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {β : B → E} {a : E → ℂ} {n : ℕ} (hn : 0 < n)
    {φ : OpenPartialHomeomorph T.Total (E × ℂ)}
    (hφ : IsMovingPowerChart β T.projection T.sphere a n φ) {y : T.Total} (hy : y ∈ φ.source)
    (hya : T.sphere y = ((a (β (T.projection y)) : ℂ) : OnePoint ℂ)) :
    ∃ W : Set T.Total, IsOpen W ∧ y ∈ W ∧
      (W ∩ T.sphereProd ⁻¹' {q | q.2 ≠ ((a (β q.1) : ℂ) : OnePoint ℂ)}).Nonempty ∧
      ¬ (T.sphereProd y).2 ≠ ((a (β (T.sphereProd y).1) : ℂ) : OnePoint ℂ) := by
  obtain ⟨W, -, hWo, hyW, hWc⟩ :=
    T.sphereProd_punctured_nhds_connected (ι := id) Topology.IsOpenEmbedding.id hn hφ hy hya
      Filter.univ_mem
  exact ⟨W, hWo, hyW, hWc.nonempty, fun h ↦ h hya⟩

/-- Concrete evaluation of the local model `z ↦ z²`: its fibre over
`1` is `{1, -1}`, a finite set. -/
theorem chainc_c3_square_fibre_one : {z : ℂ | z ^ 2 = 1} = {1, -1} := by
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, sq, mul_self_eq_one_iff]

/-- Falsifier: the local model `z ↦ z²` is not injective, so `p` is finite but not a
homeomorphism onto its image near a branch point (the wrong value "one point per fibre" fails). -/
theorem chainc_c3_square_fibre_not_subsingleton : ¬ ({z : ℂ | z ^ 2 = 1}).Subsingleton := by
  intro h
  have h1 : (1 : ℂ) = -1 :=
    h (show (1 : ℂ) ^ 2 = 1 by norm_num) (show (-1 : ℂ) ^ 2 = 1 by norm_num)
  norm_num at h1

/-- Falsifier for the puncture: a punctured disc does not contain its centre, so the connected
set of the third statement is never the whole neighbourhood. -/
theorem chainc_c3_centre_not_punctured : (0 : ℂ) ∉ Metric.ball (0 : ℂ) 1 \ {0} :=
  fun h ↦ h.2 rfl

/-- The punctured unit disc is connected (the model of the third statement). -/
theorem chainc_c3_punctured_unit_disc_connected : IsConnected (Metric.ball (0 : ℂ) 1 \ {0}) :=
  SphereProdProofs.isConnected_ball_diff_zero one_pos

/-- Stub with the binder type of C4's `hloc` (the basis predicate
`W ∈ 𝓝 x ∧ IsConnected (W ∩ p ⁻¹' V)`), reading off one basis element inside a given
neighbourhood. -/
theorem chainc_c3_c4_stub {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p : X → Y)
    (V : TopologicalSpace.Opens Y)
    (hloc : ∀ x, (𝓝 x).HasBasis (fun W ↦ W ∈ 𝓝 x ∧ IsConnected (W ∩ p ⁻¹' V)) id) (x : X)
    {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ N ∧ IsConnected (W ∩ p ⁻¹' V) := by
  obtain ⟨W, ⟨hW, hWc⟩, hWN⟩ := (hloc x).mem_iff.mp hN
  exact ⟨W, hW, hWN, hWc⟩

/-- The complement of all branch values is open in `B × ℙ¹`, so it is an `Opens` as C4 asks. -/
theorem chainc_c3_branchFree_isOpen {B E : Type} [TopologicalSpace B] {β : B → E} {m : ℕ}
    {p : E → Fin m → ℂ} (hp : Continuous fun b ↦ p (β b)) :
    IsOpen {q : B × OnePoint ℂ | ∀ j, q.2 ≠ ((p (β q.1) j : ℂ) : OnePoint ℂ)} := by
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_ne_fun continuous_snd
    (OnePoint.continuous_coe.comp ((continuous_apply j).comp (hp.comp continuous_fst)))

/-- Contract: `sphereProd_hloc` feeds C4's `hloc` binder, with `V` the complement of all branch
values as an `Opens`. -/
theorem chainc_c3_hloc_feeds_c4 {B G : Type} [TopologicalSpace B] [LocallyConnectedSpace B]
    [Group G] {r : ℕ} {cover : B → GaloisCurveCover G r} (T : TopologicalCoverFamily cover)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {β : B → E} {m : ℕ}
    {p : E → Fin m → ℂ} (hp : Continuous fun b ↦ p (β b))
    (hinj : ∀ b, Function.Injective (p (β b)))
    (hchart : ∀ (x : T.Total) (j : Fin m),
      T.sphere x = ((p (β (T.projection x)) j : ℂ) : OnePoint ℂ) →
      ∃ (X : Type) (_ : TopologicalSpace X) (ι : X → T.Total) (n : ℕ)
        (φ : OpenPartialHomeomorph X (E × ℂ)) (y : X), Topology.IsOpenEmbedding ι ∧ 0 < n ∧
        IsMovingPowerChart β (T.projection ∘ ι) (T.sphere ∘ ι) (fun t ↦ p t j) n φ ∧
        y ∈ φ.source ∧ ι y = x)
    (x : T.Total) {N : Set T.Total} (hN : N ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ N ∧
      IsConnected (W ∩ T.sphereProd ⁻¹' {q | ∀ j, q.2 ≠ ((p (β q.1) j : ℂ) : OnePoint ℂ)}) :=
  chainc_c3_c4_stub T.sphereProd
    ⟨{q | ∀ j, q.2 ≠ ((p (β q.1) j : ℂ) : OnePoint ℂ)}, chainc_c3_branchFree_isOpen hp⟩
    (T.sphereProd_hloc hp hinj hchart) x hN

/-- Falsifier for dropping the puncture: a point over a branch value is never in
`W ∩ p⁻¹ V`, so the connected sets of `sphereProd_hloc` are not neighbourhoods of such a point
(the wrong value "`W ∩ p⁻¹ V = W`" fails there). -/
theorem chainc_c3_branch_point_not_in_V {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {cover : B → GaloisCurveCover G r} (T : TopologicalCoverFamily cover) {E : Type}
    {β : B → E} {m : ℕ} {p : E → Fin m → ℂ} {x : T.Total} {j : Fin m}
    (hx : T.sphere x = ((p (β (T.projection x)) j : ℂ) : OnePoint ℂ)) (W : Set T.Total) :
    x ∉ W ∩ T.sphereProd ⁻¹' {q | ∀ j, q.2 ≠ ((p (β q.1) j : ℂ) : OnePoint ℂ)} :=
  fun h ↦ h.2 j hx

-- The first component of `sphereProd` is the projection.
example {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ} {cover : B → GaloisCurveCover G r}
    (T : TopologicalCoverFamily cover) (x : T.Total) :
    (TopologicalCoverFamily.sphereProd T x).1 = T.projection x ∧
      (TopologicalCoverFamily.sphereProd T x).2 = T.sphere x :=
  ⟨rfl, rfl⟩

#print axioms HodgeLean.Foundations.Library.Hurwitz.TopologicalCoverFamily.sphereProd_isProperMap
#print axioms HodgeLean.Foundations.Library.Hurwitz.TopologicalCoverFamily.sphereProd_finite_fibres
#print axioms HodgeLean.Foundations.Library.Hurwitz.TopologicalCoverFamily.sphereProd_punctured_nhds_connected
#print axioms HodgeLean.Foundations.Library.Hurwitz.TopologicalCoverFamily.locallyConnectedSpace_total
#print axioms HodgeLean.Foundations.Library.Hurwitz.TopologicalCoverFamily.sphereProd_hloc
#print axioms chainc_c3_hloc_feeds_c4

end HodgeLean.Foundations.Library.Hurwitz.SphereProdChecks
