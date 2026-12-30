import Mu2Rank11.Walsh
noncomputable section
open Module LinearMap Finset
open scoped BigOperators Classical
set_option linter.unusedSectionVars false
namespace Mu2Rank11
set_option maxHeartbeats 1500000
variable {V I : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype I]


def cut (a : V →ₗ[F] I → F) (s : Finset I) : V →ₗ[F] (↥s → F) :=
  LinearMap.pi fun i => (proj i.val).comp a
@[simp] lemma cv (a : V →ₗ[F] I → F) (s : Finset I) (x : V) (i : ↥s) :
    cut a s x i = a x i.val := rfl

lemma wc (a : V →ₗ[F] I → F) (s : Finset I) (x : V) :
    w (cut a s x) + w (cut a sᶜ x) = w (a x) := by
  simpa only [w,cv,sum_attach,Finset.univ_eq_attach] using
    (show (∑ i : ↥s, (a x i.val).val) + (∑ i : ↥(sᶜ), (a x i.val).val) =
        ∑ i, (a x i).val by
      rw [Finset.sum_coe_sort s (fun i => (a x i).val),
          Finset.sum_coe_sort sᶜ (fun i => (a x i).val),sum_add_sum_compl])

def S (u : I → F) := univ.filter fun i => u i ≠ 0
@[simp] lemma memS (u : I → F) (i : I) : i ∈ S u ↔ u i ≠ 0 := by simp [S]
lemma sizeS (u : I → F) : (S u).card = w u := by
  unfold S w
  rw [← Nat.cast_id (#_), ← sum_boole]
  exact sum_congr rfl fun i _ => (by decide : ∀ x : F, (if x ≠ 0 then 1 else 0 : ℕ) = x.val) _
lemma zeros (a : V →ₗ[F] I → F) (x : V) :
    cut a (S (a x))ᶜ x = 0 := by
  ext i
  simpa using (show i.val ∉ S (a x) from mem_compl.mp i.property)
lemma ones (a : V →ₗ[F] I → F) (x : V) (i : ↥(S (a x))) :
    cut a (S (a x)) x i = 1 :=
  (by decide : ∀ u : F, u ≠ 0 → u = 1) _ ((memS (a x) i.val).mp i.property)
lemma res (a : V →ₗ[F] I → F) (x y : V) :
    w (a y) + w (a (x+y)) = w (a x) + 2 * w (cut a (S (a x))ᶜ y) := by
  let s := S (a x)
  have h : w (cut a s y) + w (cut a s (x+y)) = w (a x) := by
    rw [← sizeS (a x), ← Fintype.card_coe]
    unfold w
    rw [← sum_add_distrib]
    simp only [map_add,Pi.add_apply,show ∀ i, cut a s x i = 1 from ones a x]
    simp only [show ∀ b : F, b.val + (1+b).val = 1 by decide, sum_const,card_univ, smul_eq_mul,mul_one]
    rfl
  have g := wc a s (x+y)
  rw [show cut a sᶜ (x+y) = cut a sᶜ y from by rw [map_add,zeros,zero_add]] at g
  have f := wc a s y
  change _ = _ + 2 * w (cut a sᶜ y)
  omega

lemma wz : w (0 : I → F) = 0 := by simp [w]
lemma maxw (u : I → F) : w u ≤ Fintype.card I := by
  rw [← sizeS]; exact card_le_univ _
lemma kerlb (a : V →ₗ[F] I → F) :
    finrank F V ≤ Fintype.card I + finrank F (ker a) := by
  have h := a.finrank_range_add_finrank_ker
  have t := (range a).finrank_le
  simp only [finrank_pi] at t
  omega

lemma smallker (a : V →ₗ[F] I → F) (x : V) {d : ℕ}
    (dist : ∀ y, y ≠ 0 → d ≤ w (a y)) (hx : w (a x) < 2*d) :
    finrank F (ker (cut a (S (a x))ᶜ)) ≤ 1 := by
  let K := ker (cut a (S (a x))ᶜ)
  have sub : K ≤ range (LinearMap.toSpanSingleton F V x) := by
    intro y hy
    by_cases y0 : y = 0
    · exact y0 ▸ Submodule.zero_mem _
    by_cases yx : y = x
    · exact ⟨1,by simp [yx]⟩
    have n : x+y ≠ 0 := by
      intro e
      exact yx (add_left_cancel (e.trans (zz x).symm))
    have h := res a x y
    rw [show cut a (S (a x))ᶜ y = 0 from hy, wz] at h
    have := dist y y0
    have := dist (x+y) n
    omega
  exact (Submodule.finrank_mono sub).trans ((LinearMap.finrank_range_le _).trans
    (by simp))
lemma ge_card (k : ℕ) (t : ℕ) (h : k ≤ t) : 2^k ≤ (2:ℕ)^t :=
  Nat.pow_le_pow_right (by decide) h

lemma no13 (a : V →ₗ[F] I → F) (n : Fintype.card I = 13)
    (dim : 5 ≤ finrank F V) (dist : ∀ y, y ≠ 0 → 6 ≤ w (a y))
    (ev : ∀ y, w (a y) % 2 = 0) : False := by
  have win (x : V) (nx : x ≠ 0) : W a x = 1 ∨ W a x = -3 := by
    have := ev x
    have := maxw (a x)
    have := dist x nx
    rw [Ww]
    have h : Fintype.card ↥(S (a x))ᶜ = 13 - w (a x) := by
      rw [Fintype.card_coe,card_compl,sizeS,n]
    have t := kerlb (cut a (S (a x))ᶜ)
    by_cases hh : w (a x) < 12
    · have := smallker a x dist hh
      omega
    have e : w (a x) = 12 := by omega
    let K := ker (cut a (S (a x))ᶜ)
    let r : K := ⟨x,zeros a x⟩
    let b := (cut a (S (a x))).comp K.subtype
    have nk : 4 ≤ finrank F K := by change 4 ≤ finrank F (ker _); omega
    have hn : Fintype.card ↥(S (a x)) = 12 := by rw [Fintype.card_coe,sizeS,e]
    have br (y : K) (ny : y ≠ 0) (nr : y ≠ r) : W b y = 0 := by
      have y0 : y.val ≠ 0 := fun h0 => ny (Subtype.ext h0)
      have yx : x+y.val ≠ 0 := fun eq => nr (Subtype.ext (add_left_cancel (eq.trans (zz x).symm)))
      have p := res a x y.val
      have q := wc a (S (a x)) y.val
      rw [show cut a (S (a x))ᶜ y.val = 0 from y.property,wz] at p q
      have := dist _ y0
      have := dist _ yx
      rw [Ww,hn]
      change _ - 2 * (w (cut a (S (a x)) y.val) : ℤ) = 0
      omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ↥(S (a x)) by omega)
    have dv := balanced b r (fun v => nx (congrArg Subtype.val v)) (ones a x) br i
    rw [hn,sz] at dv
    have dv' : (16:ℤ) ∣ (2:ℤ) * (↑(12:ℕ)) := by
      refine dvd_trans ?_ dv
      push_cast
      exact pow_dvd_pow (2:ℤ) nk
    omega
  have big : 32 ≤ Fintype.card V := by rw [sz]; exact ge_card _ _ dim
  have u := first a
  have v := second a
  have eq : ∑ x, (W a x ^ 2 + 2 * W a x) = (Fintype.card V : ℤ) * 3 + 192 := by
    calc
      _ = ∑ x : V, ((3:ℤ) + if x = 0 then 192 else 0) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases e : x = 0
        · simp [e,W,sg0,n]
        · rcases win x e with q|q <;> simp [q,e]
      _ = _ := by simp [sum_add_distrib]
  rw [sum_add_distrib, ← mul_sum] at eq
  rw [n] at v
  omega



end Mu2Rank11
