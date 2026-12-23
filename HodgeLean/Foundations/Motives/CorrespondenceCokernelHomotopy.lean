module

public import HodgeLean.Foundations.Motives.CorrespondenceCokernelHomotopyComponent

@[expose] public section

/-! # Original chain homotopies descended through their actual cokernel
-/
noncomputable section
open CategoryTheory Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An original homotopy preserving a subcomplex gives a homotopy of the
original quotient chain maps, with the original terminal differential retained.
Source: Weibel, An Introduction to Homological Algebra, §1.4. -/
def chainCokernelHomotopy {A B : ChainComplex (ModuleCat ℚ) ℕ} (f : A ⟶ B)
    {F G : B ⟶ B} (H : Homotopy F G)
    (hz : ∀ i j, f.f i ≫ H.hom i j ≫ (cokernel.π f).f j = 0)
    (F' G' : cokernel f ⟶ cokernel f)
    (hF : cokernel.π f ≫ F' = F ≫ cokernel.π f)
    (hG : cokernel.π f ≫ G' = G ≫ cokernel.π f) : Homotopy F' G' where
  hom i j := chainCokernelDegreeDesc f i j (H.hom i j) (hz i j)
  zero i j hij := by
    apply (cancel_epi ((cokernel.π f).f i)).mp
    rw [chainCokernelDegreeDesc_quotient, H.zero i j hij, zero_comp, comp_zero]
  comm i := by
    apply (cancel_epi ((cokernel.π f).f i)).mp
    have hFi := congrArg (fun k => k.f i) hF
    have hGi := congrArg (fun k => k.f i) hG
    simp only [HomologicalComplex.comp_f] at hFi hGi
    rw [hFi]
    cases i with
    | zero =>
      rw [dNext_eq_zero _ 0 (by simp), prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by simp)]
      have h := H.comm 0
      rw [dNext_eq_zero _ 0 (by simp), prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by simp)] at h
      rw [h]
      simp only [Preadditive.add_comp, Preadditive.comp_add, zero_comp, comp_zero, zero_add]
      rw [← Category.assoc, chainCokernelDegreeDesc_quotient, Category.assoc,
        ← (cokernel.π f).comm 1 0, ← Category.assoc, hGi]
    | succ n =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n by simp),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) by simp)]
      have h := H.comm (n + 1)
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n by simp),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) by simp)] at h
      rw [h]
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
      apply congrArg₂ (fun a b => a + b)
      · apply congrArg₂ (fun a b => a + b)
        · have hp := congrArg (fun u => B.d (n + 1) n ≫ u)
            (chainCokernelDegreeDesc_quotient f n (n + 1) (H.hom n (n + 1)) (hz n (n + 1)))
          rw [← Category.assoc, ← (cokernel.π f).comm (n + 1) n] at hp
          simpa only [Category.assoc] using hp.symm
        · have hn := congrArg (fun u => u ≫ (cokernel f).d (n + 2) (n + 1))
            (chainCokernelDegreeDesc_quotient f (n + 1) (n + 2)
              (H.hom (n + 1) (n + 2)) (hz (n + 1) (n + 2)))
          simp only [Category.assoc] at hn
          rw [(cokernel.π f).comm (n + 2) (n + 1)] at hn
          exact hn.symm
      · exact hGi.symm

end HodgeLean.Foundations.Motives
