module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Topology.DiscCoverExtensionProofs

/-! Implications from based loop-subgroup equality to a filled power model, and
from a parametrized boundary identification to a radial identification of the
filled discs. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc
open Set
open HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs
open scoped unitInterval

namespace HodgeLean.Foundations.Library.Topology.DiscCoverExtension

/-- Fill the conjugacy of based punctured covers across singleton central fibres.
Source: Hatcher, Algebraic Topology, §1.3, Propositions 1.33–1.34 and Theorem 1.38
(checked against source) for the punctured comparison. The local family context is
weil-qsqrt3 v1.5, §6, TeX line 369 (checked against source). -/
theorem punctured_disc_cover_extension
    {P F : Type*} [TopologicalSpace P] [TopologicalSpace F] [T2Space F]
    {k : ℕ} (hk : 0 < k) (Q : C(F, P × Disc)) (hQ : IsProperMap Q)
    (hzero : ∀ t : P, ∃! x : F, Q x = (t, ⟨0, by norm_num⟩))
    [PathConnectedSpace (NonzeroPreimage Q)] [LocallyPathConnectedSpace (NonzeroPreimage Q)]
    [PathConnectedSpace (P × Punctured)] [LocallyPathConnectedSpace (P × Punctured)]
    (hq : IsCoveringMap (restrictProjection Q))
    (a : P × Punctured) (b : NonzeroPreimage Q)
    (hbase : restrictProjection Q b = puncturedProjection P hk a)
    (hloops : (FundamentalGroup.mapOfEq (restrictProjection Q) hbase).range =
      (FundamentalGroup.map (puncturedProjection P hk) a).range) :
    ∃ e : (P × Disc) ≃ₜ F, e (includePunctured P a) = b.val ∧
      ∀ z, Q (e z) = filledProjection P hk z :=
  DiscCoverExtensionProofs.punctured_disc_cover_extension_aux hk Q hQ hzero hq a b hbase hloops

example
    {P F : Type*} [TopologicalSpace P] [TopologicalSpace F] [T2Space F]
    {k : ℕ} (hk : 0 < k) (Q : C(F, P × Disc)) (hQ : IsProperMap Q)
    (hzero : ∀ t : P, ∃! x : F, Q x = (t, ⟨0, by norm_num⟩))
    [PathConnectedSpace (NonzeroPreimage Q)] [LocallyPathConnectedSpace (NonzeroPreimage Q)]
    [PathConnectedSpace (P × Punctured)] [LocallyPathConnectedSpace (P × Punctured)]
    (hq : IsCoveringMap (restrictProjection Q))
    (a : P × Punctured) (b : NonzeroPreimage Q)
    (hbase : restrictProjection Q b = puncturedProjection P hk a)
    (hloops : (FundamentalGroup.mapOfEq (restrictProjection Q) hbase).range =
      (FundamentalGroup.map (puncturedProjection P hk) a).range) :
    ∃ e : (P × Disc) ≃ₜ F, e (includePunctured P a) = b.val ∧
      ∀ z, Q (e z) = filledProjection P hk z :=
  punctured_disc_cover_extension hk Q hQ hzero hq a b hbase hloops

/-- Extend a continuously varying boundary identification by keeping the
radial scalar on every ray in root coordinates.
Source: the ray interpolation in `radial_base_cone_homeomorph`, applied to
the positive intersection with the circle `‖δ p + z ^ k‖ = R`. -/
theorem parametrized_radial_disc_extension
    {P : Type*} [TopologicalSpace P] {k : ℕ} (hk : 0 < k)
    {R : ℝ} (hR : 0 < R) (δ : C(P, ℂ)) (hδ : ∀ p, ‖δ p‖ < R)
    (b : {q : P × ℂ // ‖q.2 ^ k‖ = R} ≃ₜ {q : P × ℂ // ‖δ q.1 + q.2 ^ k‖ = R})
    (hb : ∀ q, (b q).val.1 = q.val.1) :
    ∃ e : {q : P × ℂ // ‖q.2 ^ k‖ ≤ R} ≃ₜ {q : P × ℂ // ‖δ q.1 + q.2 ^ k‖ ≤ R},
      (∀ q, (e q).val.1 = q.val.1) ∧
      ∀ (q : {q : P × ℂ // ‖q.2 ^ k‖ = R}) (s : unitInterval)
        (hs : ‖((s : ℝ) • q.val.2) ^ k‖ ≤ R),
        (e ⟨(q.val.1, (s : ℝ) • q.val.2), hs⟩).val.2 = (s : ℝ) • (b q).val.2 :=
  DiscCoverExtensionProofs.parametrized_radial_disc_extension_aux hk hR δ hδ b hb

example
    {P : Type*} [TopologicalSpace P] {k : ℕ} (hk : 0 < k)
    {R : ℝ} (hR : 0 < R) (δ : C(P, ℂ)) (hδ : ∀ p, ‖δ p‖ < R)
    (b : {q : P × ℂ // ‖q.2 ^ k‖ = R} ≃ₜ {q : P × ℂ // ‖δ q.1 + q.2 ^ k‖ = R})
    (hb : ∀ q, (b q).val.1 = q.val.1) :
    ∃ e : {q : P × ℂ // ‖q.2 ^ k‖ ≤ R} ≃ₜ {q : P × ℂ // ‖δ q.1 + q.2 ^ k‖ ≤ R},
      (∀ q, (e q).val.1 = q.val.1) ∧
      ∀ (q : {q : P × ℂ // ‖q.2 ^ k‖ = R}) (s : unitInterval)
        (hs : ‖((s : ℝ) • q.val.2) ^ k‖ ≤ R),
        (e ⟨(q.val.1, (s : ℝ) • q.val.2), hs⟩).val.2 = (s : ℝ) • (b q).val.2 :=
  parametrized_radial_disc_extension hk hR δ hδ b hb

#print axioms punctured_disc_cover_extension
#print axioms parametrized_radial_disc_extension

end HodgeLean.Foundations.Library.Topology.DiscCoverExtension
