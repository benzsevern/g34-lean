module

public import HodgeLean.Foundations.Program.HeckeSpreadingPrymProofs
public import HodgeLean.Papers.PrymDiscDefsInterfaces
public import HodgeLean.Papers.PrymFamilyCharacters
public import HodgeLean.Papers.PrymFamilyInterfaces
public import HodgeLean.Papers.PrymModuliInterfaces
public import HodgeLean.Papers.PrymSupplyDefsInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.Papers.WeilModuliInterfaces

@[expose] public section

/-! # Hecke spreading S7 on the Prym fibres

Each theorem restates the matching `_aux` theorem in `HeckeSpreadingPrymProofs.lean`.

The dominance isogenies of `g32r_dominant` run from a Prym fibre to a universal fibre, while
`g32tr_weilAlg_pullback` moves Weil algebraicity from target to source only. S7 bridges the two
with one explicit binder, the **restricted forward-transport binder**
`hfwd : ∀ p ∈ hk7_pairs P, g32t_WeilAlg (P.fiber p.2) → g32t_WeilAlg (b60b_univ p.1)`:
Lemma 2.2 of G32 in the direction from source to target, only at dominance pairs. It is a
geometric input about isogenies; it says nothing about a fibre that is not the target of a
Prym fibre, and it does not assume algebraicity of any universal fibre.

What is claimed:
* S7a, S7b: the implication from `hfwd` (with stage 3 and stage 4) to algebraicity at every
  point of `𝓗₃`, and to the exact shape of the field `spread` of `g32a_premises` for
  `F.univ = b60b_univ`, with `C = {univ}`;
* S7c: reverse isogenies at the dominance pairs give `hfwd`, through `g32tr_weilAlg_pullback`;
* S7d: morphism-level quasi-inverse witnesses (Mumford §4) for the morphisms from Prym fibres
  to universal fibres give those reverse isogenies, with no discriminant input;
* S7e: the field `reverse` of `g32n_premises` gives them only together with the stage-5 input
  `hpol`, which makes the Prym fibres members (H7);
* S7f, S7g: the field `spread` from the witness route and from the `g32n_premises` route.

What is not claimed: the existence of quasi-inverse witnesses, of reverse isogenies, or of a
period map; forward transport itself; anything about a universal family other than one with
`F.univ = b60b_univ`. No statement uses the field `spread` of any bundle.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open scoped CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters HodgeLean.Papers
namespace HodgeLean.Foundations.Program

/-- Both ends of a dominance pair are sixfolds, not rank-zero objects. -/
example (P : g32h_PrymFamily) (p : g32m_Domain × P.S) :
    dim (P.fiber p.2).X.left = 6 ∧ dim (b60b_univ p.1).X.left = 6 :=
  ⟨(g32h_fiber_polarized P p.2).dim_eq, (b60b_member p.1).dim_eq⟩

/-! ## S7c, S7d, S7e: sources of the forward binder -/

/-- **S7c.** Reverse isogenies at the dominance pairs give the forward binder: algebraicity of
the Prym fibre pulls back along `b60b_univ m → P.fiber s`.
Source: G32 v0.16, Lemma 2.2 (pullback direction), through `g32tr_weilAlg_pullback`, with
`b60b_member` and `g32h_fiber_polarized` (G32 Lemma 3.6) for its two Weil-type hypotheses. -/
theorem hk7_forward_of_reverse (P : g32h_PrymFamily)
    (hrev : ∀ p ∈ hk7_pairs P, g32t_KIsog (b60b_univ p.1) (P.fiber p.2)) :
    ∀ p ∈ hk7_pairs P, g32t_WeilAlg (P.fiber p.2) → g32t_WeilAlg (b60b_univ p.1) :=
  hk7_forward_of_reverse_aux P hrev

/-- **S7d.** Morphism-level quasi-inverse witnesses for the morphisms from Prym fibres to
universal fibres give reverse `K`-linear polarized isogenies at every dominance pair. No
discriminant of the Prym fibre is used.
Source: Mumford, *Abelian Varieties*, §4 (quasi-inverse of an isogeny), through
`qinv_KIsog_reverse_of_witness`. -/
theorem hk7_reverse_of_witness (P : g32h_PrymFamily)
    (hw : ∀ (m : g32m_Domain) (s : P.S) (f : (P.fiber s).X ⟶ (b60b_univ m).X),
      IsMonHom f → ccm2_IsogenyOnPoints f →
        Nonempty (qinv_Witness (P.fiber s) (b60b_univ m) f)) :
    ∀ p ∈ hk7_pairs P, g32t_KIsog (b60b_univ p.1) (P.fiber p.2) :=
  hk7_reverse_of_witness_aux P hw

/-- The witness binder is the classical premise `qinv_premise` restricted to morphisms from
Prym fibres to universal fibres. -/
example (h : qinv_premise) (P : g32h_PrymFamily) :
    ∀ p ∈ hk7_pairs P, g32t_KIsog (b60b_univ p.1) (P.fiber p.2) :=
  hk7_reverse_of_witness P fun _ _ f hf hi => h _ _ f hf hi

/-- **S7e.** The field `reverse` of `g32n_premises` gives reverse isogenies at the dominance
pairs once the Prym fibres are members, which the stage-5 input `hpol` supplies (discriminant
`[-2]`, H7). `hpol` alone gives no reverse isogeny; `hrev` alone does not apply to a Prym fibre.
Source: G32 v0.16, Proposition 6.3 (`g32a_fiber_disc`) and Lemma 3.6 (`g32h_fiber_polarized`);
`g32t_isMember_iff`; `b60b_member`. -/
theorem hk7_reverse_of_members (P : g32h_PrymFamily)
    (hpol : ∀ s, g32d_ParabolicPolarization (g32h_fiber_polarized P s))
    (hrev : ∀ A B, g32t_IsMember A → g32t_IsMember B → g32t_KIsog A B → g32t_KIsog B A) :
    ∀ p ∈ hk7_pairs P, g32t_KIsog (b60b_univ p.1) (P.fiber p.2) :=
  hk7_reverse_of_members_aux P hpol hrev

end HodgeLean.Foundations.Program
