import Mu2Rank11.Weights
import Mu2Rank11.High
noncomputable section
open Module LinearMap Finset
open scoped BigOperators Classical
set_option linter.unusedSectionVars false
namespace Mu2Rank11
set_option maxHeartbeats 1500000
variable {V I : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype I]


lemma bad28 {J : Type} [Fintype J] (a : V →ₗ[F] I → F) (b : V →ₗ[F] J → F)
    (ni : Fintype.card I = 28) (nj : Fintype.card J = 4)
    (dim : finrank F V = 11) (r : V) (_hr : r ≠ 0)
    (oa : ∀ i, a r i = 1) (ob : b r = 0)
    (dist : ∀ y, y ≠ 0 → 12 ≤ w (a y) + w (b y))
    (ev : ∀ y, w (b y) % 2 = 0) : False := by
  obtain ⟨sub,hk⟩ := evenRank b (by omega) ev
  have lb := Submodule.finrank_mono sub
  have rb := b.finrank_range_add_finrank_ker
  let K := ker b
  let c := a.comp K.subtype
  let u : K := ⟨r,ob⟩
  have big : 256 ≤ Fintype.card K := by rw [sz]; exact ge_card 8 _ (by unfold K; omega)
  have ub (x : K) : W c x ^ 2 ≤ (16:ℤ) + (if x = 0 then 768 else 0) +
      (if x = u then 768 else 0) := by
    rw [Ww,ni]
    by_cases e : x = 0 ∨ x = u
    · have z := maxw (c x)
      rw [ni] at z
      have l : ((28:ℤ)-2*w (c x)) ^ 2 ≤ 784 := by
        nlinarith [Nat.cast_nonneg (α:=ℤ) (w (c x))]
      push_cast
      rcases e with h|h <;> simp only [h,ite_true] at l ⊢ <;> split_ifs <;> omega
    push Not at e
    have q := dist x.val (fun z => e.1 (Subtype.ext z))
    have t := dist (r+x.val) (fun z => e.2 (Subtype.ext (add_left_cancel (z.trans (zz r).symm))))
    rw [show b x.val = 0 from x.property,wz] at q
    rw [map_add b,ob,zero_add,show b x.val = 0 from x.property,wz] at t
    have co : w (a x.val) + w (a (r+x.val)) = 28 := by
      unfold w
      rw [← sum_add_distrib]
      simp only [map_add,Pi.add_apply,oa,show ∀ b : F, b.val + (1+b).val = 1 by decide,
        sum_const,card_univ,nsmul_eq_mul,mul_one,ni]
      rfl
    rw [ite_eq_right e.1,ite_eq_right e.2]
    change ((↑(28:ℕ):ℤ)-2*w (a x.val)) ^ 2 ≤ _
    norm_num
    have : 12 ≤ w (a x.val) := by omega
    have : w (a x.val) ≤ 16 := by omega
    interval_cases w (a x.val) <;> norm_num
  have t := sum_le_sum (s:=univ) fun x _ => ub x
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true] at t
  have z := second c
  rw [ni] at z
  omega

theorem allOne (a : V →ₗ[F] I → F) (n : Fintype.card I = 32)
    (dim : finrank F V = 11) (dist : ∀ y, y ≠ 0 → 12 ≤ w (a y))
    (ev : ∀ y, w (a y) % 2 = 0) : ∃ x, a x = 1 := by
  have d := fourDiv a n dim dist ev
  by_contra! ne
  have small (x : V) (nx : x ≠ 0) : w (a x) ≤ 20 := by
    let s := S (a x)
    have ls : Fintype.card ↥s = w (a x) := by rw [Fintype.card_coe,sizeS]
    have lc : Fintype.card ↥(sᶜ) = 32 - w (a x) := by rw [Fintype.card_coe,card_compl,n,sizeS]
    have e (y : V) : w (cut a sᶜ y) % 2 = 0 := by
      have q := res a x y
      have := d x
      have := d y
      have := d (x+y)
      unfold s; omega
    have f (y : V) (ny : y ≠ 0) : 12 ≤ w (cut a s y) + w (cut a sᶜ y) := by
      rw [wc]; exact dist y ny
    have t (y : V) : (w (cut a s y) + w (cut a sᶜ y)) % 4 = 0 := by rw [wc]; exact d y
    have no24 : w (a x) ≠ 24 := fun h => bad24 (cut a s) (cut a sᶜ) (by omega)
      (by omega) dim x nx (ones a x) (zeros a x) f t e
    have no28 : w (a x) ≠ 28 := fun h => bad28 (cut a s) (cut a sᶜ) (by omega)
      (by omega) dim x nx (ones a x) (zeros a x) f e
    have no32 : w (a x) ≠ 32 := by
      intro h
      have eq : S (a x) = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,n,sizeS,h])
      exact ne x (funext fun i => ones a x ⟨i,by rw [eq]; simp⟩)
    have := maxw (a x)
    have := d x
    omega
  have div := cubed a n
  rw [sz,dim,← sum_erase_add _ _ (mem_univ (0:V))] at div
  have e : ∑ x ∈ univ.erase (0:V), (W a x ^ 3 - 64 * W a x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have := dist x (mem_erase.mp hx).1
    have := small x (mem_erase.mp hx).1
    have := d x
    rw [Ww,n]
    have h : w (a x) = 12 ∨ w (a x) = 16 ∨ w (a x) = 20 := by omega
    rcases h with h|h|h <;> rw [h] <;> norm_num
  rw [e,Ww,n,map_zero,wz] at div
  norm_num at div

theorem codeDirect (dim : finrank F V = 11) : codeInput V := by
  intro a d
  have n : Fintype.card (Option (Fin 31)) = 32 := by simp
  have e (x : V) : w (plus a x) % 2 = 0 := by rw [plusW]; omega
  have f (x : V) (nx : x ≠ 0) : 12 ≤ w (plus a x) := by
    rw [plusW]; have q : 11 ≤ w (a x) := d x nx
    omega
  obtain ⟨x,hx⟩ := allOne (plus a) n dim f e
  refine ⟨⟨x,funext fun i => congrFun hx (some i)⟩,fun y => ?_⟩
  have t := fourDiv (plus a) n dim f e y
  rw [plusW] at t
  change w (a y) % 4 = 0 ∨ w (a y) % 4 = 3
  omega

/-- Unconditional bilinear complexity lower bound `μ₂(11) ≥ 32` for
    multiplication in `𝔽_{2^11}` over `𝔽₂`. -/
theorem mu2_11_ge32 {E : Type} [Field E] [Algebra F E] [Finite E] [FiniteDimensional F E]
    {r : ℕ} (dim : finrank F E = 11) (a b : E →ₗ[F] Word r) (u : Fin r → E)
    (mul : ∀ x y, ∑ i, (a x i * b y i) • u i = x*y) : 32 ≤ r := by
  let _ := Fintype.ofFinite E
  exact mu2_11_ge32_of_codeInput dim (codeDirect dim) a b u mul


end Mu2Rank11
