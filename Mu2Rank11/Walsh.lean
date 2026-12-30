import Mu2Rank11.DualFrame
noncomputable section
open Module LinearMap Finset
open scoped BigOperators Classical
set_option linter.unusedSectionVars false
namespace Mu2Rank11
set_option maxHeartbeats 1500000
variable {V I : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype I]

def sg (x : F) : ℤ := 1 - 2 * (x.val : ℤ)
lemma sg0 : sg 0 = 1 := by decide
lemma sg1 : sg 1 = -1 := by decide
lemma ss (x : F) : sg x * sg x = 1 := by revert x; decide
lemma sa (x y : F) : sg (x+y) = sg x * sg y := by revert x y; decide
lemma zz (x : V) : x+x=0 := by
  rw [← two_smul F x, show (2:F)=0 by decide, zero_smul]

def W (a : V →ₗ[F] I → F) (x : V) : ℤ := ∑ i, sg (a x i)
def w (u : I → F) : ℕ := ∑ i, (u i).val
lemma Ww (a : V →ₗ[F] I → F) (x : V) :
    W a x = Fintype.card I - 2 * (w (a x) : ℤ) := by
  simp [W, w, sg, sum_sub_distrib, ← mul_sum]

lemma sz (V : Type) [AddCommGroup V] [Module F V] [Fintype V] :
    Fintype.card V = 2 ^ finrank F V := by
  rw [Module.card_eq_pow_finrank (K:=F), show Fintype.card F = 2 from ZMod.card 2]

lemma ortho (f : V →ₗ[F] F) :
    (∑ x, sg (f x)) = if f = 0 then (Fintype.card V : ℤ) else 0 := by
  classical
  split
  · subst f; simp [sg0]
  · rename_i ne
    obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by
      by_contra! e; exact ne (LinearMap.ext e)
    have oy : f y = 1 := (by decide : ∀ z : F, z ≠ 0 → z = 1) _ hy
    have e := Equiv.sum_comp (Equiv.addRight y) (fun x => sg (f x))
    simp only [Equiv.coe_addRight,map_add,sa,oy,sg1,mul_neg_one,sum_neg_distrib] at e
    omega

lemma first (a : V →ₗ[F] I → F) : 0 ≤ ∑ x, W a x := by
  unfold W
  rw [sum_comm]
  refine sum_nonneg fun i _ => ?_
  change 0 ≤ ∑ x, sg (((proj i).comp a) x)
  rw [ortho]
  split <;> simp

lemma second (a : V →ₗ[F] I → F) :
    (Fintype.card I : ℤ) * Fintype.card V ≤ ∑ x, W a x ^ 2 := by
  classical
  simp only [W, sq, sum_mul, mul_sum]
  rw [sum_comm]
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  have p (j : I) : 0 ≤ ∑ x, sg (a x j)*sg (a x i) := by
    simp_rw [← sa]
    change 0 ≤ ∑ x, sg ((((proj j).comp a + (proj i).comp a) : V →ₗ[F] F) x)
    rw [ortho]
    split <;> simp
  apply le_trans _ (single_le_sum (fun j _ => p j) (mem_univ i))
  simp [ss]

lemma evenCube (a : V →ₗ[F] I → F) :
    (2 * Fintype.card V : ℤ) ∣ ∑ x, (W a x ^ 3 - 64 * W a x)
      ↔ (2 * Fintype.card V : ℤ) ∣ ∑ x, W a x ^ 3 := by
  classical
  rw [sum_sub_distrib, ← mul_sum]
  have d : (Fintype.card V : ℤ) ∣ ∑ x, W a x := by
    unfold W
    rw [sum_comm]
    refine dvd_sum fun i _ => ?_
    change _ ∣ ∑ x, sg (((proj i).comp a) x)
    rw [ortho]; split <;> simp
  obtain ⟨b,hb⟩ := d
  rw [hb]
  exact dvd_sub_left (by use 32*b; ring)

lemma cubed (a : V →ₗ[F] I → F) (h : Fintype.card I = 32) :
    (2 * Fintype.card V : ℤ) ∣ ∑ x, (W a x ^ 3 - 64 * W a x) := by
  rw [evenCube]
  have part (S : Finset I) (f : V →ₗ[F] F) :
      (2 * Fintype.card V : ℤ) ∣ ∑ x,
        sg (f x) * ((∑ i ∈ S, sg (a x i)) ^ 2 - S.card) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have eq (x : V) : sg (f x) * ((∑ j ∈ insert i S, sg (a x j)) ^ 2 - (insert i S).card) =
          sg (f x) * ((∑ j ∈ S, sg (a x j)) ^ 2 - S.card) +
            ∑ j ∈ S, 2 * sg (f x + a x i + a x j) := by
        rw [sum_insert hi, card_insert_of_notMem hi]
        simp only [sa, Nat.cast_add, Nat.cast_one, ← mul_sum]
        have hh := ss (a x i)
        linear_combination sg (f x) * hh
      simp_rw [eq]
      rw [sum_add_distrib]
      apply dvd_add ih
      rw [sum_comm]
      refine dvd_sum fun j _ => ?_
      rw [← mul_sum]
      apply mul_dvd_mul_left
      change _ ∣ ∑ x, sg ((f + (proj i).comp a + (proj j).comp a) x)
      rw [ortho]; split <;> simp
  have divi (i : I) : (2 * Fintype.card V : ℤ) ∣ ∑ x, sg (a x i) * W a x ^ 2 := by
    let f : V →ₗ[F] F := (proj i).comp a
    have hh := part univ f
    rw [card_univ,h] at hh
    change _ ∣ ∑ x, sg (f x) * (W a x ^ 2 - ↑(32:ℕ)) at hh
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul] at hh
    change _ ∣ ∑ x, sg (f x) * W a x ^ 2
    apply (dvd_sub_left ?_).mp hh
    rw [ortho]
    split
    · use 16; ring
    · simp
  simp_rw [show ∀ x, W a x ^ 3 = ∑ i, sg (a x i) * W a x ^ 2 from
    fun x => by rw [← sum_mul]; change W a x ^ 3 = W a x * W a x ^ 2; ring]
  rw [sum_comm]
  exact dvd_sum fun i _ => divi i

lemma balanced (a : V →ₗ[F] I → F) (r : V) (hr : r ≠ 0)
    (one : ∀ i, a r i = 1) (bal : ∀ t, t ≠ 0 → t ≠ r → W a t = 0) (i : I) :
    (Fintype.card V : ℤ) ∣ 2 * Fintype.card I := by
  have e : ∑ t, W a t * sg (a t i) = (2 * Fintype.card I : ℤ) := by
    rw [← sum_erase_add _ _ (mem_univ (0:V)),
      ← sum_erase_add _ _ (mem_erase.mpr ⟨hr,mem_univ r⟩)]
    rw [sum_eq_zero fun t ht => by
      rw [bal t (mem_erase.mp (mem_erase.mp ht).2).1 (mem_erase.mp ht).1,zero_mul]]
    simp [W,one,sg0,sg1]; ring
  rw [← e]
  simp only [W, sum_mul]
  rw [sum_comm]
  refine dvd_sum fun j _ => ?_
  simp_rw [← sa]
  change _ ∣ ∑ t, sg ((((proj j).comp a + (proj i).comp a) : V →ₗ[F] F) t)
  rw [ortho]; split <;> simp

end Mu2Rank11
