module

public import HodgeLean.Foundations.Program.PathCoverFamilyProofs
public import HodgeLean.Papers.PrymDiscDefsInterfaces
public import HodgeLean.Papers.PrymFamilyCharacters
public import HodgeLean.Papers.PrymFamilyInterfaces
public import HodgeLean.Papers.PrymSupplyDefsInterfaces
public import HodgeLean.Papers.SkeletonPrymDefsInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.Papers.WeilModuliInterfaces

@[expose] public section

/-! # B6-5: the retained cover family along the G32 Schlesinger path

Implication from a supplied retained family and a compatible rational marking to the local
period function, holomorphic with values in `𝓗₃` and with fibre isogenies; implication to the
Prym family of the retained fibres; and Theorem A along the G32 path on the three existing
routes, as lower-level implications that keep the marking and the polarization as binders,
with the local family in place of `mr_base`. Family existence, certified identification,
marking and polarization suppliers are set aside.

Not claimed: Proposition 4.6, the certified jet, the codifferential comparison or any route input
(all binders); the premise-removing route wrappers; the analytic continuation of the `mr_base`
family to the G32 centre; any statement about `θ ≠ 0` beyond the curve fields of the 5c record.
-/


noncomputable section
open Set Manifold Filter Topology HodgeLean.Papers
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint HodgeLean.RealDefs
open HodgeLean.Foundations HodgeLean.Foundations.Symplectic HodgeLean.Adapters TopologicalSpace
open scoped ContDiff TensorProduct
namespace HodgeLean.Foundations.Program
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
attribute [local instance] b65z_SharedFamily.topC b65z_SharedFamily.chartC
  b65z_SharedFamily.manC b65z_SharedFamily.t2C b65z_SharedFamily.compactC
  b65z_SharedFamily.connectedC b65z_SharedFamily.actionC b65z_SharedFamily.totalChart
  b65z_SharedFamily.totalMan b65z_SharedFamily.fibreChart b65z_SharedFamily.fibreMan
  b65z_SharedFamily.fibreT2 b65z_SharedFamily.fibreCompact b65z_SharedFamily.fibreConnected
  b65z_SharedFamily.fibreFaithful

/-- **The local period function.** For a retained family about any centre `c` with a tuple in
the G32 Nielsen class and a rational marking of the reference lattice compatible with `1 + 2ω` and
the polarization, the period coordinate function is holomorphic on the polydisc, takes values in
`g32m_Domain` and represents the transported filtration there, and every retained fibre is
`K`-isogenous to the universal fibre at its period. This generalizes `b64i_analytic`,
`b64i_chart` and `b64e_kIsog` from `mr_base` to `c`.
Source: Griffiths, *Periods of integrals on algebraic manifolds I*, §1 and §2; G32 v0.16, §2.2
(lem:isogeny), §3.3 and Lemma 3.6; `b64i_analytic`, `b64i_chart`, `b64e_kIsog`,
`b60c_uniformization`. -/
theorem b65z_local_period (c : Fin 10 → ℂ) (g : Fin 13 → b4b_Group)
    (hg : g32h_Nielsen (fun i ↦ b4b_toMatrix (g i))) (D : b65z_SharedFamily c g)
    (m : (ℚ ⊗[ℤ] b63l_parameterLattice c D.C D.hC (b6t_polydisc c) (Subset.refl _) (b65z_s₀ c)) ≃ₗ[ℚ] (ℚ ⊗[ℤ] b60_Lattice))
    (hJ : ∀ y, m ((D.A (b65z_s₀ c)).baseChange ℚ y) = b60_omega.baseChange ℚ (m y))
    (hpair : ∀ y z, b60_E.baseChange ℚ (m y) (m z) =
      (b63e_singularQ c D.C D.hC (b6t_polydisc c) (Subset.refl _) (b65z_s₀ c)
        (D.P (b65z_s₀ c)) (D.Q (b65z_s₀ c))).baseChange ℚ y z) :
    AnalyticOnNhd ℂ (b65z_period D (b65z_s₀ c) m) (b6t_polydisc c) ∧
    (∀ t ∈ b6t_polydisc c, b65z_period D (b65z_s₀ c) m t ∈ g32m_Domain ∧
      b60_F (b65z_period D (b65z_s₀ c) m t) =
        b64c_markedF _ m (b65z_transportedFamily D (b65z_s₀ c)) t) ∧
    ∀ (B : Module.Basis (Fin 12) ℤ (b63l_parameterLattice c D.C D.hC (b6t_polydisc c) (Subset.refl _) (b65z_s₀ c))) (t : b6t_polydisc c)
      (hm : b65z_period D (b65z_s₀ c) m t.val ∈ g32m_Domain),
      g32t_KIsog (b65z_fiber D B t) (b60b_univ ⟨b65z_period D (b65z_s₀ c) m t.val, hm⟩) :=
  b65z_local_period_aux c g hg D m hJ hpair

example := @b65z_local_period

/-- **The Prym family of the retained fibres about `c`.** For a retained family about any centre
with a tuple in the G32 Nielsen class, the reference lattice has a basis of rank twelve, and for
every such basis the retained fibres `b65z_fiber D B` are the fibres of an element of
`g32h_PrymFamily` indexed by the polydisc, with the tuple matrices of `g`.
Source: G32 v0.16, Lemma 3.6 (lem:sixfold), Proposition 3.1 (Chevalley–Weil) and Lemma 3.3;
`b63gR_family` and `b63d_lattice_rank` at `mr_base`. -/
theorem b65z_prym_family (c : Fin 10 → ℂ) (g : Fin 13 → b4b_Group)
    (hg : g32h_Nielsen (fun i ↦ b4b_toMatrix (g i))) (D : b65z_SharedFamily c g) :
    Nonempty (Module.Basis (Fin 12) ℤ (b63l_parameterLattice c D.C D.hC (b6t_polydisc c) (Subset.refl _) (b65z_s₀ c))) ∧
    ∀ B : Module.Basis (Fin 12) ℤ (b63l_parameterLattice c D.C D.hC (b6t_polydisc c) (Subset.refl _) (b65z_s₀ c)), ∃ P : g32h_PrymFamily, b65z_IsLocalPrym D B P :=
  b65z_prym_family_aux c g hg D

example := @b65z_prym_family

/-- **Consistency of the routes.** A Prym family indexed by the retained fibres forces the tuple
of the family into the G32 Nielsen class, so the routes need no separate tuple hypothesis. -/
example {c : Fin 10 → ℂ} {g : Fin 13 → b4b_Group} (D : b65z_SharedFamily c g)
    (B : Module.Basis (Fin 12) ℤ
      (b63l_parameterLattice c D.C D.hC (b6t_polydisc c) (Subset.refl _) (b65z_s₀ c)))
    (P : g32h_PrymFamily) (hP : b65z_IsLocalPrym D B P) :
    g32h_Nielsen (fun i ↦ b4b_toMatrix (g i)) := by
  obtain ⟨j, hj⟩ := hP
  rw [← (hj (b65z_s₀ c)).1]
  exact P.tuple_nielsen _

/-- **Non-degeneracy.** Every fibre of a Prym family indexed by the retained fibres has dimension
six and Hodge numbers three and three, so the lattice is not of rank zero, and the index type is
the nonempty polydisc. -/
example {c : Fin 10 → ℂ} {g : Fin 13 → b4b_Group} (D : b65z_SharedFamily c g)
    (B : Module.Basis (Fin 12) ℤ
      (b63l_parameterLattice c D.C D.hC (b6t_polydisc c) (Subset.refl _) (b65z_s₀ c)))
    (P : g32h_PrymFamily) (hP : b65z_IsLocalPrym D B P) :
    Nonempty P.S ∧ ∀ s, (dim (P.fiber s).X.left : ℤ) = 6 ∧
      ((g32h_h10 (P.fiber s) : ℝ) = 3 ∧ (g32h_h01 (P.fiber s) : ℝ) = 3 ∨
        (g32h_h01 (P.fiber s) : ℝ) = 3 ∧ (g32h_h10 (P.fiber s) : ℝ) = 3) := by
  obtain ⟨j, -⟩ := hP
  refine ⟨⟨j (b65z_s₀ c)⟩, fun s ↦ ⟨?_, ?_⟩⟩
  · rw [P.dim_eq s, g32h_multCW_of_nielsen _ (P.tuple_nielsen s)]
  · have h := P.hodge s
    rw [g32h_multCW_of_nielsen _ (P.tuple_nielsen s),
      g32h_holoCW_of_nielsen _ (P.tuple_nielsen s)] at h
    norm_num at h
    exact h

end HodgeLean.Foundations.Program
