import Mu2Rank11.Puncture
noncomputable section
open Module LinearMap Finset
open scoped BigOperators Classical
set_option linter.unusedSectionVars false
namespace Mu2Rank11
set_option maxHeartbeats 1500000
variable {V I : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype I]


variable {J : Type} [Fintype J]
lemma pairenergy (a : V →ₗ[F] I → F) (K : Submodule F V) (y : J → V)
    [Fintype K] :
    (Fintype.card I : ℤ) * ((Fintype.card J : ℤ)^2 * Fintype.card K) ≤
    ∑ i, ∑ j, ∑ k : K, W a (y i + y j + k.val)^2 := by
  let t (p q : I) (x : V) := sg (a x q)*sg (a x p)
  have h (p q : I) : 0 ≤ ∑ i, ∑ j, ∑ k : K, t p q (y i + y j + k.val) := by
    have e (i j : J) (k : K) :
        t p q (y i + y j + k.val) = t p q (y i) * (t p q (y j) * t p q k.val) := by
      simp only [t,map_add,Pi.add_apply,sa]
      ring
    simp_rw [e,← mul_sum,← sum_mul]
    rw [← mul_assoc, ← sq]
    apply mul_nonneg (sq_nonneg _)
    unfold t
    simp_rw [← sa]
    let c := a.comp K.subtype
    change 0 ≤ ∑ x, sg ((((proj q).comp c + (proj p).comp c) : K →ₗ[F] F) x)
    rw [ortho]; split <;> simp
  have ex : ∑ i, ∑ j, ∑ k : K, W a (y i + y j + k.val)^2 =
      ∑ p, ∑ q, ∑ i, ∑ j, ∑ k : K, t p q (y i + y j + k.val) := by
    simp only [W,sq,sum_mul,mul_sum,t]
    conv_lhs =>
      enter [2,i,2,j]
      rw [sum_comm]
    conv_lhs =>
      enter [2,i]
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    conv_lhs =>
      enter [2,i,2,j]
      rw [sum_comm]
    conv_lhs =>
      enter [2,i]
      rw [sum_comm]
    rw [sum_comm]
  rw [ex,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun p _ => ?_
  refine le_trans ?_ (single_le_sum (fun q _ => h p q) (mem_univ p))
  simp only [t,ss,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact le_of_eq (by ring)

lemma diagenergy (b : V →ₗ[F] I → F) (r : V) (hr : r ≠ 0)
    (one : ∀ i, b r i = 1) (bal : ∀ t, t ≠ 0 → t ≠ r → W b t = 0) :
    ∑ t, W b t ^ 2 = 2 * (Fintype.card I:ℤ)^2 := by
  rw [← sum_erase_add _ _ (mem_univ (0:V)),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨hr,mem_univ r⟩)]
  rw [sum_eq_zero fun t ht => by
    rw [bal t (mem_erase.mp (mem_erase.mp ht).2).1 (mem_erase.mp ht).1]; simp]
  simp [W,one,sg0,sg1]
  ring

end Mu2Rank11
