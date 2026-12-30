import Mu2Rank11.Puncture
noncomputable section
open Module LinearMap Finset
open scoped BigOperators Classical
set_option linter.unusedSectionVars false
namespace Mu2Rank11
set_option maxHeartbeats 1500000
variable {V I : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype I]


lemma f4 (a : V →ₗ[F] I → F) (n : Fintype.card I = 19) :
    1045 * (Fintype.card V : ℤ) ≤ ∑ x, W a x ^ 4 := by
  let T (i j k l : I) := ∑ x, sg (a x i) * sg (a x j) * sg (a x k) * sg (a x l)
  let D (i j : I) : ℤ := if i = j then 1 else 0
  let m := (Fintype.card V : ℤ)
  have nt (i j k l : I) : 0 ≤ T i j k l := by
    unfold T
    simp_rw [← sa]
    change 0 ≤ ∑ x, sg ((((proj i).comp a + (proj j).comp a + (proj k).comp a +
      (proj l).comp a) : V →ₗ[F] F) x)
    rw [ortho]; split <;> simp
  have pp (i j k l : I) :
      (D i j * D k l + (1-D i j) * (D i k * D j l + D i l * D j k))*m ≤ T i j k l := by
    by_cases ij : i = j
    · subst j
      by_cases kl : k = l
      · subst l; simp [D,T,ss,m]
      · simpa [D,kl] using nt i i k l
    by_cases e : i = k ∧ j = l
    · obtain ⟨rfl,rfl⟩ := e
      have z (x : V) : sg (a x i)*sg (a x j)*sg (a x i)*sg (a x j) = 1 := by
        rw [mul_right_comm _ _ (sg (a x i)),ss,one_mul,ss]
      simp [D,ij,T,z,m]
    by_cases g : i = l ∧ j = k
    · obtain ⟨rfl,rfl⟩ := g
      have z (x : V) : sg (a x i)*sg (a x j)*sg (a x j)*sg (a x i) = 1 := by
        rw [mul_assoc (sg (a x i)) (sg (a x j)) (sg (a x j)),ss,mul_one,ss]
      simp [D,ij,T,z,m]
    have o : D i k * D j l = 0 := by
      unfold D; split <;> split <;> simp_all only [not_true_eq_false,not_false_eq_true,
        false_and,and_true,and_false,mul_zero,zero_mul]
    have p : D i l * D j k = 0 := by
      unfold D; split <;> split <;> simp_all only [not_true_eq_false,not_false_eq_true,
        false_and,and_true,and_false,mul_zero,zero_mul]
    rw [o,p,show D i j = 0 by simp [D,ij]]
    simpa using nt i j k l
  have d (i : I) : ∑ j, D i j = 1 := by simp [D]
  have v (i j : I) : (D i j * 19 + (1-D i j) * (1 + 1)) *m ≤ ∑ k, ∑ l, T i j k l := by
    have q := sum_le_sum (s:=univ) fun k _ => sum_le_sum (s:=univ) fun l _ => pp i j k l
    simp only [← sum_mul, sum_add_distrib, ← mul_sum,d,sum_const,card_univ,n,nsmul_eq_mul] at q
    norm_num at q
    convert q using 1; ring
  have g := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => v i j
  simp only [← sum_mul,sum_add_distrib,sum_sub_distrib,d,sum_const,card_univ,n,nsmul_eq_mul] at g
  norm_num at g
  have eq : ∑ x, W a x ^ 4 = ∑ i, ∑ j, ∑ k, ∑ l, T i j k l := by
    simp only [W,show ∀ a : ℤ, a ^ 4 = a*a*a*a by intro b; ring, sum_mul,mul_sum,T]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
    ring
  rw [eq]
  convert g using 1

lemma wparity (u : I → F) : (w u : F) = ∑ i, u i := by simp [w,F]
lemma shorten13 (a : V →ₗ[F] I → F) {s : Finset I}
    (hlen : Fintype.card ↥(sᶜ) = 13) (hk : 5 ≤ finrank F (ker (cut a s)))
    (dist : ∀ y, y ≠ 0 → 6 ≤ w (a y)) (ev : ∀ y, w (a y) % 2 = 0) : False := by
  let K := ker (cut a s)
  let b := (cut a sᶜ).comp K.subtype
  have hw (z : K) : w (b z) = w (a z.val) := by
    have t := wc a s z.val
    rw [show cut a s z.val = 0 from z.property, wz,zero_add] at t
    exact t
  apply no13 b hlen hk
  · intro y ny
    rw [hw]
    exact dist _ (fun h => ny (Subtype.ext h))
  · intro y; rw [hw]; exact ev _

lemma dualSmall (a : V →ₗ[F] I → F) (n : Fintype.card I = 19)
    (dim : 10 ≤ finrank F V) (dist : ∀ y, y ≠ 0 → 6 ≤ w (a y))
    (ev : ∀ y, w (a y) % 2 = 0)
    (u : I → F) (orth : ∀ y, a y ⬝ᵥ u = 0) (nu : u ≠ 0) : 7 ≤ w u := by
  by_contra! lt
  obtain ⟨s,hs,_,sn⟩ := exists_subsuperset_card_eq (subset_univ (S u))
    (show (S u).card ≤ 6 by rw [sizeS]; omega) (show 6 ≤ (#(univ : Finset I)) by rw [card_univ,n]; decide)
  have nn : range (cut a s) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro top
    have sur := LinearMap.range_eq_top.mp top
    obtain ⟨i,ni⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact nu (funext h)
    let j : ↥s := ⟨i,hs ((memS _ _).mpr ni)⟩
    obtain ⟨y,hy⟩ := sur (Pi.single j 1)
    have e := orth y
    unfold dotProduct at e
    rw [← sum_subset (subset_univ s) (fun k _ h => by
      have z : u k = 0 := by by_contra ne; exact h (hs ((memS _ _).mpr ne))
      simp [z])] at e
    rw [← sum_coe_sort s] at e
    change ∑ k : ↥s, cut a s y k * u k.val = 0 at e
    rw [hy] at e
    simp [Pi.single_apply,j] at e
    exact ni e
  have e := Submodule.finrank_lt_finrank_of_lt nn
  rw [finrank_top,finrank_pi,Fintype.card_coe,sn] at e
  have h := (cut a s).finrank_range_add_finrank_ker
  exact shorten13 a (s:=s) (by rw [Fintype.card_coe,card_compl,sn,n])
    (by omega) dist ev

lemma wsum' (u v : I → F) : w u + w v = w (u+v) + 2 * w (u*v) := by
  unfold w
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ =>
    (by decide : ∀ x y : F, x.val+y.val=(x+y).val+2*(x*y).val) (u i) (v i)

lemma no19 (a : V →ₗ[F] I → F) (n : Fintype.card I = 19)
    (dim : finrank F V = 10) (dist : ∀ y, y ≠ 0 → 6 ≤ w (a y))
    (ev : ∀ y, w (a y) % 2 = 0) : False := by
  let B : LinearMap.BilinForm F (I → F) := dotProductBilin F F
  have nd : B.Nondegenerate := by
    constructor
    · exact fun x e => dotProduct_eq_zero x e
    · exact fun x e => dotProduct_eq_zero x fun y => by rw [dotProduct_comm]; exact e y
  have reflB : B.IsRefl := fun x y e => (dotProduct_comm y x).trans e
  let D := B.orthogonal (range a)
  have dr : finrank F (range a) = 10 := by
    have inj : Function.Injective a := by
      apply (injective_iff_map_eq_zero a).mpr
      intro y hy
      by_contra ne
      have p := dist y ne
      rw [hy,wz] at p
      omega
    rw [LinearMap.finrank_range_of_inj inj,dim]
  have dc : Fintype.card D = 512 := by
    rw [sz,show finrank F D = 9 from by
      unfold D; rw [LinearMap.BilinForm.finrank_orthogonal nd,finrank_pi,n,dr]]
    decide
  have pair (i j : I) (ne : i ≠ j) :
      ((proj i).comp D.subtype + (proj j).comp D.subtype : D →ₗ[F] F) ≠ 0 := by
    intro bad
    let t : I → F := Pi.single i 1 + Pi.single j 1
    have tr : t ∈ range a := by
      rw [← LinearMap.BilinForm.orthogonal_orthogonal nd reflB (range a)]
      intro u hu
      change u ⬝ᵥ (Pi.single i (1:F) + Pi.single j 1) = 0
      rw [dotProduct_add,dotProduct_single,dotProduct_single,mul_one,mul_one]
      exact DFunLike.congr_fun bad (⟨u,hu⟩ : D)
    obtain ⟨y,hy⟩ := tr
    have ny : y ≠ 0 := by
      intro ez; subst y
      have eq := congrFun hy i
      simp [t,ne] at eq
    have sw (k : I) : w (Pi.single k (1:F)) = 1 := by
      simp [w,Pi.single_apply,apply_ite ZMod.val]; decide
    have p := wsum' (Pi.single i 1) (Pi.single j 1)
    have h := dist y ny
    rw [hy] at h
    unfold t at h
    rw [sw,sw] at p
    omega
  have ex : ∑ x, W D.subtype x ^ 2 = (19:ℤ)*512 := by
    simp only [W,sq,sum_mul,mul_sum]
    rw [sum_comm]
    have k (i : I) : (∑ x : D, ∑ j, sg (x.val j) * sg (x.val i)) = 512 := by
      rw [sum_comm, sum_eq_single i]
      · simp [ss,dc]
      · intro j _ h
        simp_rw [← sa]
        change ∑ x, sg ((((proj j).comp D.subtype + (proj i).comp D.subtype) : D →ₗ[F] F) x) = 0
        rw [ortho,ite_eq_right (pair j i h)]
      · simp
    simp only [Submodule.subtype_apply,k,sum_const,card_univ,n]
    norm_num
  have four := f4 D.subtype n
  rw [dc] at four
  have ub (u : D) : W D.subtype u ^ 4 ≤ 25 * W D.subtype u ^ 2 +
      (if u.val = 0 then 121296 else 0) + (if u.val = 1 then 121296 else 0) := by
    rw [Ww,n,Submodule.subtype_apply]
    by_cases h : u.val = 0
    · rw [h,wz]; simp only [ite_true]; split <;> norm_num
    by_cases g : u.val = 1
    · rw [ite_eq_right h,g,show w (1:I → F) = 19 from by simp [w,n]; decide]; norm_num
    have o : ∀ y, a y ⬝ᵥ u.val = 0 := fun y => u.property _ ⟨y,rfl⟩
    have o' : ∀ y, a y ⬝ᵥ (u.val+1) = 0 := by
      intro y; rw [dotProduct_add,o,zero_add]
      simp only [dotProduct,Pi.one_apply,mul_one,← wparity,ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero (ev y)
    have lo := dualSmall a n dim.ge dist ev _ o h
    have hi := dualSmall a n dim.ge dist ev _ o' (fun z => g (add_right_cancel (z.trans (zz _).symm)))
    have id := wsum' u.val 1
    rw [mul_one,show w (1:I → F) = 19 from by simp [w,n]; decide] at id
    have lim : w u.val ≤ 12 := by omega
    rw [ite_eq_right h,ite_eq_right g]
    interval_cases w u.val <;> norm_num
  have tot := sum_le_sum (s:=univ) fun u _ => ub u
  have sm (v : I → F) : (∑ u : D, if u.val = v then (121296:ℤ) else 0) ≤ 121296 := by
    by_cases hv : v ∈ D
    · let y : D := ⟨v,hv⟩
      simp_rw [show ∀ u : D, u.val = v ↔ u = y from fun u => ⟨fun t => Subtype.ext t,fun t => congrArg Subtype.val t⟩]
      simp
    · rw [sum_eq_zero (fun u _ => ite_eq_right (fun e : u.val = v => hv (e ▸ u.property)))]
      norm_num
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,ex] at tot
  have := sm 0
  have := sm 1
  omega

end Mu2Rank11
