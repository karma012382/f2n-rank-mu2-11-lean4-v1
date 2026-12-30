import Mu2Rank11.Energy
import Mu2Rank11.Parity
noncomputable section
open Module LinearMap Finset
open scoped BigOperators Classical
set_option linter.unusedSectionVars false
namespace Mu2Rank11
set_option maxHeartbeats 1500000
variable {V I : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype I]


variable {J : Type} [Fintype J]
lemma evenRank (b : V →ₗ[F] J → F) (nj : 0 < Fintype.card J)
    (ev : ∀ y, w (b y) % 2 = 0) :
    range b ≤ ker (parity (LinearMap.id : (J → F) →ₗ[F] J → F)) ∧
    finrank F (ker (parity (LinearMap.id : (J → F) →ₗ[F] J → F))) + 1 =
      Fintype.card J := by
  let p := parity (LinearMap.id : (J → F) →ₗ[F] J → F)
  constructor
  · rintro _ ⟨x,rfl⟩
    rw [mem_ker,par,id_apply,ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero (ev x)
  · obtain ⟨j⟩ := Fintype.card_pos_iff.mp nj
    have sur : Function.Surjective p := fun z => ⟨Pi.single j z,by simp [p,par,wparity,Pi.single_apply]⟩
    have h := p.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr sur,finrank_top,finrank_self,finrank_pi,add_comm] at h
    exact h

lemma bad24 (a : V →ₗ[F] I → F) (b : V →ₗ[F] J → F)
    (ni : Fintype.card I = 24) (nj : Fintype.card J = 8)
    (dim : finrank F V = 11) (r : V) (hr : r ≠ 0)
    (oa : ∀ i, a r i = 1) (ob : b r = 0)
    (dist : ∀ y, y ≠ 0 → 12 ≤ w (a y) + w (b y))
    (dv : ∀ y, (w (a y) + w (b y)) % 4 = 0)
    (ev : ∀ y, w (b y) % 2 = 0) : False := by
  have co (x : V) : w (a x) + w (a (r+x)) = 24 := by
    unfold w
    rw [← sum_add_distrib]
    simp only [map_add,Pi.add_apply,oa,show ∀ b : F, b.val + (1+b).val = 1 by decide,
      sum_const,card_univ,nsmul_eq_mul,mul_one,ni]
    rfl
  let K := ker b
  let c := a.comp K.subtype
  let u : K := ⟨r,ob⟩
  have un : u ≠ 0 := fun h => hr (congrArg Subtype.val h)
  have bal (x : K) (nx : x ≠ 0) (nr : x ≠ u) : W c x = 0 := by
    have q := dist x.val (fun e => nx (Subtype.ext e))
    have t := dist (r+x.val) (fun e => nr (Subtype.ext (add_left_cancel (e.trans (zz r).symm))))
    have z := co x.val
    rw [show b x.val = 0 from x.property,wz] at q
    rw [map_add b,ob,zero_add,show b x.val = 0 from x.property,wz] at t
    rw [Ww,ni]
    change _ - 2 * (w (a x.val) : ℤ) = 0
    omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have dk := balanced c u un oa bal i
  rw [ni,sz] at dk
  obtain ⟨sub,hk⟩ := evenRank b (by omega) ev
  have lb := Submodule.finrank_mono sub
  have rb := b.finrank_range_add_finrank_ker
  have fk : finrank F K = 4 := by
    by_cases le : 5 ≤ finrank F K
    · have v : (32:ℤ) ∣ 2 * (↑(24:ℕ):ℤ) := by
        refine dvd_trans ?_ dk
        push_cast
        exact pow_dvd_pow (2:ℤ) le
      omega
    unfold K at *; omega
  have ck : Fintype.card K = 16 := by rw [sz,fk]; decide
  have top := Submodule.eq_of_le_of_finrank_le sub (by unfold K at fk; omega)
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  have lift (j : J) : ∃ y, b y = Pi.single j 1 + Pi.single j₀ 1 := by
    change _ ∈ range b
    rw [top,mem_ker,par,id_apply,wparity]
    simp [Pi.single_apply,sum_add_distrib,twice]
  choose y hy using lift
  have off (i j : J) (ne : i ≠ j) (k : K) : W a (y i + y j + k.val)^2 = 16 := by
    let t := y i + y j + k.val
    have bt : b t = Pi.single i 1 + Pi.single j 1 := by
      unfold t
      rw [map_add,map_add,hy,hy,show b k.val = 0 from k.property,add_zero,
        add_add_add_comm,zz,add_zero]
    have wt : w (b t) = 2 := by
      rw [← sizeS,bt,show S (Pi.single i 1 + Pi.single j 1) = {i,j} by
        ext l
        by_cases h : l = i
        · simp [h,ne]
        · simp [Pi.single_apply,h]]
      simp [ne]
    have q := dist t (fun h => by rw [h,map_zero,wz] at wt; omega)
    have z : w (b (r+t)) = 2 := by rw [map_add,ob,zero_add,wt]
    have p := dist (r+t) (fun h => by rw [h,map_zero,wz] at z; omega)
    have f := co t
    have m := dv t
    have l : w (a t) = 10 ∨ w (a t) = 14 := by omega
    change W a t ^ 2 = _
    rw [Ww,ni]
    rcases l with h|h <;> rw [h] <;> norm_num
  have row (i : J) :
      ∑ j, ∑ k : K, W a (y i + y j + k.val)^2 = 2944 := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    have q : ∑ j ∈ univ.erase i, ∑ k : K, W a (y i + y j + k.val)^2 =
        ∑ _j ∈ univ.erase i, (256:ℤ) := by
      refine sum_congr rfl fun j hj => ?_
      simp only [off i j (Ne.symm (mem_erase.mp hj).1),sum_const,card_univ,ck]
      norm_num
    rw [q,zz]
    simp only [zero_add]
    have g := diagenergy c u un oa bal
    rw [ni] at g
    change _ + ∑ k, W c k ^ 2 = _
    rw [g,sum_const,card_erase_of_mem (mem_univ i),card_univ,nj]
    norm_num
  have e := pairenergy a K y
  simp only [ni,nj,ck,row,sum_const,card_univ] at e
  norm_num at e

end Mu2Rank11
