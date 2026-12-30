import Mu2Rank11.Parity
noncomputable section
open Module LinearMap Finset
open scoped BigOperators Classical
set_option linter.unusedSectionVars false
namespace Mu2Rank11
set_option maxHeartbeats 320000
variable {V I : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype I]


def plus (a : V →ₗ[F] I → F) : V →ₗ[F] Option I → F :=
  LinearMap.pi fun i => i.elim (parity a) fun j => (proj j).comp a
lemma plusW (a : V →ₗ[F] I → F) (x : V) :
    w (plus a x) = w (a x) % 2 + w (a x) := by
  unfold w
  rw [Fintype.sum_option]
  change (parity a x).val + w (a x) = w (a x) % 2 + w (a x)
  rw [par, ZMod.val_natCast]

lemma low (a : V →ₗ[F] I → F) (n : Fintype.card I = 32)
    (dim : finrank F V = 11) (dist : ∀ y, y ≠ 0 → 12 ≤ w (a y))
    (_ev : ∀ y, w (a y) % 2 = 0) (x : V) : w (a x) ≠ 14 := by
  intro hx
  let b := cut a (S (a x))ᶜ
  have bn : Fintype.card ↥(S (a x))ᶜ = 18 := by rw [Fintype.card_coe,card_compl,sizeS,n,hx]
  have nx : x ≠ 0 := by intro h; subst x; rw [map_zero,wz] at hx; omega
  have nk : finrank F (ker b) = 1 := by
    have h : 0 < finrank F (ker b) := by
      have nn : (⟨x,zeros a x⟩ : ker b) ≠ 0 := fun t => nx (congrArg Subtype.val t)
      let _ : Nontrivial (ker b) := ⟨_,_,nn⟩
      exact Module.finrank_pos
    have e : finrank F (ker b) ≤ 1 := smallker a x dist (by omega)
    omega
  have rd := b.finrank_range_add_finrank_ker
  let c := (range b).subtype
  apply no19 (plus c) (by rw [Fintype.card_option,bn]) (by omega)
  · intro t nt
    obtain ⟨y,hy⟩ := t.property
    have yn : y ≠ 0 := by intro e; subst y; exact nt (Subtype.ext (by rw [← hy,map_zero]; rfl))
    have yn' : x+y ≠ 0 := by
      intro e
      have eq : y = x := add_left_cancel (e.trans (zz x).symm)
      exact nt (Subtype.ext (by rw [← hy,eq]; exact zeros a x))
    have q := res a x y
    change _ = w (a x) + 2*w (b y) at q
    rw [hy] at q
    have := dist _ yn
    have := dist _ yn'
    rw [plusW]
    change w t.val % 2 + w t.val ≥ 6
    omega
  · intro y; rw [plusW]; omega

lemma no14 (a : V →ₗ[F] I → F) (n : Fintype.card I = 14) (h : 9 ≤ finrank F V)
    (ds : ∀ y, y ≠ 0 → 6 ≤ w (a y)) (even : ∀ y, w (a y) % 2 = 0) : False := by
  obtain ⟨s,_,_,sn⟩ := exists_subsuperset_card_eq (n:=1) (empty_subset (univ : Finset I))
    (by simp) (by rw [card_univ,n]; decide)
  have f := kerlb (cut a s)
  rw [Fintype.card_coe,sn] at f
  exact shorten13 a (s:=s) (by rw [Fintype.card_coe,card_compl,sn,n]) (by omega) ds even

lemma mid18 (b : V →ₗ[F] I → F) (bn : Fintype.card I = 14)
    (rd : 10 ≤ finrank F V)
    (bounds : ∀ t : V, t ≠ 0 → 24 ≤ 18 + 2*w (b t) ∧ 18 + 2*w (b t) ≠ 26) : False := by
  let K := ker (parity b)
  let c := b.comp K.subtype
  have big : 9 ≤ finrank F K := by
    have f := (parity b).finrank_range_add_finrank_ker
    have g := (range (parity b)).finrank_le
    rw [finrank_self] at g
    unfold K; omega
  apply no14 (V:=K) c bn big
  · intro y ny
    have q := bounds y.val (fun z => ny (Subtype.ext z))
    have e : parity b y.val = 0 := y.property
    rw [par,ZMod.natCast_eq_zero_iff] at e
    change 6 ≤ w (b y.val)
    omega
  · intro y
    have e : parity b y.val = 0 := y.property
    rw [par,ZMod.natCast_eq_zero_iff] at e
    exact Nat.mod_eq_zero_of_dvd e

lemma midStep (b : V →ₗ[F] I → F) (m : ℕ) (hx : m = 18 ∨ m = 22)
    (bn : Fintype.card I = 32 - m) (rd : 10 ≤ finrank F (range b))
    (bounds : ∀ t : range b, t ≠ 0 → 24 ≤ m + 2*w t.val ∧ m + 2*w t.val ≠ 26) : False := by
  rcases hx with h|h
  · subst m
    exact mid18 (range b).subtype (by omega) rd bounds
  · have top : range b = ⊤ := by
      by_contra ne
      have e := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ne)
      rw [finrank_top,finrank_pi,bn] at e
      omega
    obtain ⟨s,_,_,sn⟩ := exists_subsuperset_card_eq (n:=2) (empty_subset (univ : Finset I)) (by simp)
      (by rw [card_univ,bn]; omega)
    let u : I → F := fun i => if i ∈ s then 1 else 0
    have wt : w u = 2 := by
      rw [← sizeS,show S u = s by ext i; simp [u],sn]
    have nu : u ≠ 0 := by intro z; rw [z,wz] at wt; omega
    have q := bounds ⟨u,by rw [top]; trivial⟩ (fun z => nu (congrArg Subtype.val z))
    change 24 ≤ m + 2*w u ∧ m + 2*w u ≠ 26 at q
    omega


lemma mid (a : V →ₗ[F] I → F) (n : Fintype.card I = 32)
    (dim : finrank F V = 11) (dist : ∀ y, y ≠ 0 → 12 ≤ w (a y))
    (ev : ∀ y, w (a y) % 2 = 0) (x : V) (hx : w (a x) = 18 ∨ w (a x) = 22) : False := by
  let J := ↥(S (a x))ᶜ
  let b := cut a (S (a x))ᶜ
  have bn : Fintype.card J = 32 - w (a x) := by
    unfold J; rw [Fintype.card_coe,card_compl,sizeS,n]
  have nk : finrank F (ker b) ≤ 1 := smallker a x dist (by omega)
  have rd := b.finrank_range_add_finrank_ker
  have bounds (t : range b) (nt : t ≠ 0) : 24 ≤ w (a x) + 2*w t.val ∧ w (a x) + 2*w t.val ≠ 26 := by
    obtain ⟨y,hy⟩ := t.property
    have yn : y ≠ 0 := by intro e; subst y; exact nt (Subtype.ext (by rw [← hy,map_zero]; rfl))
    have yn' : x+y ≠ 0 := by
      intro e
      have eq : y = x := add_left_cancel (e.trans (zz x).symm)
      exact nt (Subtype.ext (by rw [← hy,eq]; exact zeros a x))
    have q := res a x y
    change _ = w (a x) + 2*w (b y) at q
    rw [hy] at q
    have := dist _ yn
    have := dist _ yn'
    have := ev y
    have := ev (x+y)
    have := low a n dim dist ev y
    have := low a n dim dist ev (x+y)
    omega
  exact midStep b _ hx bn (by omega) bounds

lemma inside (a : V →ₗ[F] I → F) (n : Fintype.card I = 32)
    (dim : finrank F V = 11) (x : V) (hx : 26 ≤ w (a x)) :
    ∃ y, y ≠ 0 ∧ x+y ≠ 0 ∧ w (a y) + w (a (x+y)) = w (a x) := by
  let K := ker (cut a (S (a x))ᶜ)
  have h := kerlb (cut a (S (a x))ᶜ)
  rw [Fintype.card_coe,card_compl,sizeS,n] at h
  have big : 4 ≤ Fintype.card K := by rw [sz]; exact ge_card 2 _ (by unfold K; omega)
  let r : K := ⟨x,zeros a x⟩
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
    (show #({0,r}:Finset K) < #(univ : Finset K) by
      have t := card_insert_le (0:K) {r}
      rw [card_singleton] at t
      rw [card_univ]; omega)
  simp only [mem_insert, mem_singleton,not_or] at hy
  refine ⟨y.val,fun z => hy.1 (Subtype.ext z),fun z =>
    hy.2 (Subtype.ext (add_left_cancel (z.trans (zz x).symm))),?_⟩
  have p := res a x y.val
  rw [show cut a (S (a x))ᶜ y.val = 0 from y.property,wz] at p
  omega

lemma fourDiv (a : V →ₗ[F] I → F) (n : Fintype.card I = 32)
    (dim : finrank F V = 11) (dist : ∀ y, y ≠ 0 → 12 ≤ w (a y))
    (ev : ∀ y, w (a y) % 2 = 0) (x : V) : w (a x) % 4 = 0 := by
  have short (z : V) (nz : z ≠ 0) (h : w (a z) < 26) : w (a z) % 4 = 0 := by
    have := dist z nz
    have := ev z
    have := low a n dim dist ev z
    have t : w (a z) ≠ 18 := fun h => mid a n dim dist ev z (Or.inl h)
    have u : w (a z) ≠ 22 := fun h => mid a n dim dist ev z (Or.inr h)
    omega
  by_cases z : x = 0
  · rw [z,map_zero,wz]
  by_cases lt : w (a x) < 26
  · exact short x z lt
  obtain ⟨y,ny,ny',e⟩ := inside a n dim x (by omega)
  have := maxw (a x)
  have := dist y ny
  have := dist (x+y) ny'
  have := short y ny (by omega)
  have := short (x+y) ny' (by omega)
  omega

end Mu2Rank11
