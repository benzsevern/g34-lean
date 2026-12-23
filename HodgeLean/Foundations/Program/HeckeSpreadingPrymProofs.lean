module

public import HodgeLean.Foundations.Program.HeckeSpreadingPrymDefs
public import HodgeLean.Papers.QuasiInverse
public import HodgeLean.Papers.PrymAssemblyInterfaces
public import HodgeLean.Papers.PrymDiscDefsInterfaces
public import HodgeLean.Papers.PrymFamilyCharacters
public import HodgeLean.Papers.PrymFamilyInterfaces
public import HodgeLean.Papers.PrymSupplyDefsInterfaces
public import HodgeLean.Papers.PrymSupplyInterfaces
public import HodgeLean.Papers.PrymTransportInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.Papers.WeilModuliInterfaces

@[expose] public section

/-! # Proofs for the Hecke spreading specification S7

Each `_aux` theorem is restated in `HeckeSpreadingPrym.lean`. The arguments follow the stages below.

* S7a: S6 (`hk_weilAlg_of_open`) on the open set of dominance, with the forward binder at each
  dominance pair and `g32s_fiber_alg`.
* S7b: `g32r_dominant`, S7a and `C = {univ}`.
* S7c: `g32tr_weilAlg_pullback` along the reverse isogeny, with `b60b_member` and
  `g32h_fiber_polarized`.
* S7d: `qinv_KIsog_reverse_of_witness` on the dominance isogeny.
* S7e: the reverse field on two members; the Prym fibre is a member by `g32h_fiber_polarized`
  and `g32a_fiber_disc`.
* S7f, S7g: S7b with S7c and S7d, respectively S7c and S7e.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj
open HodgeLean.Adapters HodgeLean.Papers
namespace HodgeLean.Foundations.Program

theorem hk7_forward_of_reverse_aux (P : g32h_PrymFamily)
    (hrev : ∀ p ∈ hk7_pairs P, g32t_KIsog (b60b_univ p.1) (P.fiber p.2)) :
    ∀ p ∈ hk7_pairs P, g32t_WeilAlg (P.fiber p.2) → g32t_WeilAlg (b60b_univ p.1) := by
  intro p hp hAlg
  exact g32tr_weilAlg_pullback _ _
    ((g32t_isMember_iff _).1 (b60b_member p.1)).1
    (g32h_fiber_polarized P p.2) (hrev p hp) hAlg

set_option maxRecDepth 2000 in
theorem hk7_reverse_of_witness_aux (P : g32h_PrymFamily)
    (hw : ∀ (m : g32m_Domain) (s : P.S) (f : (P.fiber s).X ⟶ (b60b_univ m).X),
      IsMonHom f → ccm2_IsogenyOnPoints f →
        Nonempty (qinv_Witness (P.fiber s) (b60b_univ m) f)) :
    ∀ p ∈ hk7_pairs P, g32t_KIsog (b60b_univ p.1) (P.fiber p.2) := by
  intro p hp
  obtain ⟨f, hf, hi, hK, c, hc, hpol⟩ := hp
  obtain ⟨w⟩ := hw p.1 p.2 f hf hi
  exact qinv_KIsog_reverse_of_witness (P.fiber p.2) (b60b_univ p.1)
    f hf hi hK c hc hpol w

theorem hk7_reverse_of_members_aux (P : g32h_PrymFamily)
    (hpol : ∀ s, g32d_ParabolicPolarization (g32h_fiber_polarized P s))
    (hrev : ∀ A B, g32t_IsMember A → g32t_IsMember B → g32t_KIsog A B → g32t_KIsog B A) :
    ∀ p ∈ hk7_pairs P, g32t_KIsog (b60b_univ p.1) (P.fiber p.2) := by
  intro p hp
  exact hrev _ _
    ((g32t_isMember_iff _).2
      ⟨g32h_fiber_polarized P p.2, g32a_fiber_disc P hpol p.2 _⟩)
    (b60b_member p.1) hp

end HodgeLean.Foundations.Program
