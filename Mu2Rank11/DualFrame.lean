import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! Three-axis bilinear multiplication over finite fields: slice injectivity,
    reciprocal trace identities, relation-space bounds, and prime-power orbit obstructions. -/
noncomputable section
namespace Mu2Rank11

open Module LinearMap
abbrev F := ZMod 2
abbrev Word (r : ℕ) := Fin r → F
variable {E : Type} [Field E] [Algebra F E] {r : ℕ}

def p (l : E) : E →ₗ[F] F := (Algebra.trace F E).comp (LinearMap.mul F E l)
def tri (a b c : Word r) := (a * b) ⬝ᵥ c

lemma twice (a : F) : a + a = 0 := by revert a; decide
lemma sqb (a : F) : a * a = a := by revert a; decide

lemma tri_rot (a b c : Word r) : tri a b c = tri b c a := by
  unfold tri dotProduct
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply]
  ring

lemma tri_swap (a b c : Word r) : tri a b c = tri b a c := by rw [tri, mul_comm, ← tri]
lemma tri_rep (a b : Word r) : tri a a b = a ⬝ᵥ b := by
  have h : a * a = a := funext fun i => sqb (a i)
  rw [tri,h]

/-- The polar identity on even words of weight divisible by four. -/
structure Frame (l : E) (A B C : E →ₗ[F] Word r) : Prop where
  unit : p l 1 = 1
  a1 : A 1 = 1
  b1 : B 1 = 1
  c1 : C 1 = 1
  eqn : ∀ x y z, tri (A x) (B y) (C z) = p l (x*y*z)
  aa : ∀ x y, A x ⬝ᵥ A y = p l x * p l y
  bb : ∀ x y, B x ⬝ᵥ B y = p l x * p l y
  cc : ∀ x y, C x ⬝ᵥ C y = p l x * p l y
  polar : ∀ x, p l x = 0 → A x + B x = C x → A x ⬝ᵥ B x = 0

variable {l : E} {A B C : E →ₗ[F] Word r}
def rel (A B C : E →ₗ[F] Word r) := ker (A+B+C)

namespace Frame
variable (h : Frame l A B C)
include h

lemma ab (x y : E) : A x ⬝ᵥ B y = p l (x*y) := by
  simpa [tri, h.c1, dotProduct] using h.eqn x y 1
lemma ac (x y : E) : A x ⬝ᵥ C y = p l (x*y) := by
  simpa [tri, h.b1] using h.eqn x 1 y
lemma bc (x y : E) : B x ⬝ᵥ C y = p l (x*y) := by
  simpa [tri, h.a1] using h.eqn 1 x y

lemma sep {x y : E} (e : ∀ z, p l (z*x) = p l (z*y)) : x = y := by
  by_contra ne
  have h0 := sub_ne_zero.mpr ne
  have t : p l ((x-y)⁻¹ * (x-y)) = 0 := by rw [mul_sub, map_sub, e, sub_self]
  rw [inv_mul_cancel₀ h0, h.unit] at t
  exact one_ne_zero t

lemma same {x y z : E} (e : A x + B y + C z = 0) (px : p l x = 0)
    (py : p l y = 0) : y = x ∧ z = x := by
  have exz : z = x := by
    apply h.sep
    intro t
    have u := congrArg (fun v => B t ⬝ᵥ v) e

    rw [dotProduct_add, dotProduct_add, dotProduct_comm (B t) (A x), h.ab, h.bb,
      h.bc, py, mul_zero, add_zero, dotProduct_zero, mul_comm x] at u
    exact (eq_neg_of_add_eq_zero_right u).trans (neg_eq_of_add_eq_zero_left (twice _))
  refine ⟨h.sep fun t => ?_,exz⟩
  have u := congrArg (fun v => A t ⬝ᵥ v) e

  rw [dotProduct_add, dotProduct_add, h.ab, h.aa, h.ac, px, mul_zero,
    zero_add, dotProduct_zero, exz] at u
  exact (eq_neg_of_add_eq_zero_left u).trans (neg_eq_of_add_eq_zero_left (twice _))

lemma even {x : E} (hx : x ∈ rel A B C) : p l x = 0 := by
  change A x + B x + C x = 0 at hx
  have u := congrArg (fun v => A 1 ⬝ᵥ v) hx

  rw [dotProduct_add, dotProduct_add, h.ab, h.aa, h.ac, h.unit, one_mul, one_mul,
    twice, zero_add, dotProduct_zero] at u
  exact u

omit h in
lemma join {x : E} (hx : x ∈ rel A B C) : A x + B x = C x := by
  change A x + B x + C x = 0 at hx
  have tc : C x + C x = 0 := funext fun i => twice (C x i)
  exact add_right_cancel (hx.trans tc.symm)

lemma square {x : E} (hx : x ∈ rel A B C) : p l (x^2) = 0 := by
  rw [sq, ← h.ab]
  exact h.polar x (h.even hx) (join hx)

/-- The mixed triple product is tested on all three axes. -/
lemma pair {x y : E} (hx : x ∈ rel A B C) (hy : y ∈ rel A B C) :
    p l (x^2*y) = 0 := by
  have e1 : tri (A x) (B x) (A y) + p l (x*y) = p l (x^2*y) := by
    have u := h.eqn y x x
    rw [tri_rot, ← join hx, tri, mul_add, add_dotProduct,
        ← tri, ← tri, tri_rep, dotProduct_comm (B x) (A y), h.ab, mul_comm y x,
        tri_swap] at u
    rw [← show y*x*x = x^2*y by ring, mul_comm y x]
    exact u
  have e2 : p l (x*y) + tri (A x) (B x) (B y) = p l (x^2*y) := by
    have u := h.eqn x y x
    rw [tri_rot, tri_rot, tri_swap, ← join hx, tri, mul_add, add_dotProduct,
        ← tri, ← tri, tri_rep, h.ab] at u
    rw [← show x*y*x = x^2*y by ring]
    exact u
  rw [add_comm] at e2
  have sameval := add_right_cancel (e1.trans e2.symm)
  have u := h.eqn x x y
  rw [← join hy, tri, dotProduct_add, ← tri, ← tri, sameval, twice, ← sq] at u
  exact u.symm


end Frame


variable [FiniteDimensional F E]
namespace Frame
variable (h : Frame l A B C)
include h

lemma count :
    4 * finrank F E ≤ r + 2 * finrank F (rel A B C) + 3 := by
  let S := (A.coprod B).coprod C
  let X := (LinearMap.fst F E E).comp (LinearMap.fst F (E × E) E)
  let Y := (LinearMap.snd F E E).comp (LinearMap.fst F (E × E) E)
  let G := S.rangeRestrict.prod (((p l).comp X).prod ((p l).comp Y))
  let K := rel A B C
  let d := K.subtype
  let diag := (d.prod d).prod d
  have k1 : ker G ≤ range diag := by
    rintro ⟨⟨x,y⟩,z⟩ hv
    change ((S.rangeRestrict ((x,y),z)),p l x,p l y) = (0,0,0) at hv
    obtain ⟨v,a,b⟩ := Prod.mk.inj hv |>.imp_right Prod.mk.inj
    have e : A x + B y + C z = 0 := congrArg Subtype.val v
    obtain ⟨rfl,rfl⟩ := h.same e a b
    exact ⟨⟨_,e⟩,rfl⟩
  have b1 := (Submodule.finrank_mono k1).trans diag.finrank_range_le
  have b2 := G.finrank_range_add_finrank_ker
  have b3 := (range G).finrank_le
  simp only [finrank_prod, finrank_self] at b2 b3
  let D := A+B+C
  let Q := D + (p l).smulRight (1 : Word r)
  let U : LinearMap.BilinForm F (Word r) := dotProductBilin F F
  have nd : U.Nondegenerate := by
    constructor
    · exact fun x e => dotProduct_eq_zero x e
    · exact fun x e => dotProduct_eq_zero x fun y => by rw [dotProduct_comm]; exact e y
  have ort : ∀ x, Q x ∈ U.orthogonal (range S) := by
    intro x
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨⟨⟨a,b⟩,c⟩,rfl⟩
    change (A a + B b + C c) ⬝ᵥ (A x + B x + C x + p l x • (1 : Word r)) = 0
    have a0 : A a ⬝ᵥ (1 : Word r) = p l a := by simpa [h.b1] using h.ab a 1
    have b0 : B b ⬝ᵥ (1 : Word r) = p l b := by simpa [h.c1] using h.bc b 1
    have c0 : C c ⬝ᵥ (1 : Word r) = p l c := by
      rw [dotProduct_comm]; simpa [h.a1] using h.ac 1 c
    simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul, a0,b0,c0,
      dotProduct_comm (B b) (A x), dotProduct_comm (C c) (A x), dotProduct_comm (C c) (B x),
      h.aa, h.bb, h.cc, h.ab,h.ac,h.bc, mul_comm x b, mul_comm (p l x)]
    linear_combination (twice (p l a * p l x)) + (twice (p l b * p l x)) +
      (twice (p l c * p l x)) + (twice (p l (a*x))) + (twice (p l (b*x))) + (twice (p l (x*c)))
  let J := (Q.codRestrict (U.orthogonal (range S)) ort).prod (p l)
  have k2 : ker J ≤ K := by
    intro x hx
    have jx := (mem_ker.mp hx)
    have px : p l x = 0 := congrArg Prod.snd jx
    have u : D x + p l x • (1 : Word r) = 0 := congrArg (fun t => t.1.val) jx
    rwa [px,zero_smul,add_zero] at u
  have b4 := Submodule.finrank_mono k2
  have b5 := J.finrank_range_add_finrank_ker
  have b6 := (range J).finrank_le
  have b7 := (range S).finrank_le
  have wr : finrank F (Word r) = r := by simp [Word]
  rw [finrank_prod,finrank_self,LinearMap.BilinForm.finrank_orthogonal nd,wr] at b6
  rw [wr] at b7
  change 4 * finrank F E ≤ r + 2 * finrank F K + 3
  omega

end Frame


namespace Frame
variable [Finite E] (h : Frame l A B C)
include h

/-- The inverse trace pairing forces a complementary dimension and, at
    equality, a twisted fourth-power orbit on the relation space. -/
theorem threshold :
    3 * finrank F E ≤ r + 2 ∧
    (r + 2 = 3 * finrank F E →
      2 * finrank F (rel A B C) + 1 = finrank F E ∧
      ∀ x ∈ rel A B C, l*x^4 ∈ rel A B C) := by
  let K := rel A B C
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  have fs (x : E) : f x = x^2 := by
    change x ^ Fintype.card F = x ^ 2
    rw [show Fintype.card F = 2 from ZMod.card 2]
  have ts (x : E) : Algebra.trace F E (x^2) = Algebra.trace F E x := by
    rw [← fs]; exact Algebra.trace_eq_of_algEquiv f x
  have hl : l ≠ 0 := by
    intro e
    have u := h.unit
    simp [p,e] at u
  let Z := ((LinearMap.mul F E l).comp f.toLinearMap).comp K.subtype
  have inj : Function.Injective Z := fun a b e => Subtype.ext (f.injective (mul_left_cancel₀ hl e))
  have rz : finrank F (range Z) = finrank F K := by
    have t := Z.finrank_range_add_finrank_ker
    rw [ker_eq_bot.mpr inj, finrank_bot, add_zero] at t
    exact t
  let V := (Algebra.traceForm F E).orthogonal (range Z)
  let U := V ⊓ ker (p l)
  have rv : finrank F V = finrank F E - finrank F K := by
    rw [show V = _ from rfl, LinearMap.BilinForm.finrank_orthogonal
      (traceForm_nondegenerate F E),rz]
  have test (y : E) : y ∈ V ↔ ∀ x ∈ K, p l (x^2*y) = 0 := by
    change (∀ z ∈ range Z, Algebra.trace F E (z*y) = 0) ↔ _
    constructor
    · intro e x hx
      have u := e _ (LinearMap.mem_range_self Z ⟨x,hx⟩)
      change Algebra.trace F E (l * f x * y) = 0 at u
      rw [fs,mul_assoc] at u
      exact u
    · rintro e _ ⟨x,rfl⟩
      change Algebra.trace F E (l * f x.val * y) = 0
      rw [fs,mul_assoc]
      exact e x.val x.property
  have u1 : (1:E) ∈ V := (test 1).mpr fun x hx => by simpa using h.square hx
  have uv : U < V := lt_of_le_not_ge inf_le_left fun e => by
    have a : p l 1 = 0 := (e u1).2
    exact one_ne_zero (h.unit.symm.trans a)
  have ku : K ≤ U := fun y hy => ⟨(test y).mpr fun _ hx => h.pair hx hy,h.even hy⟩
  have c := h.count
  change 4 * finrank F E ≤ r + 2 * finrank F K + 3 at c
  have d := Submodule.finrank_mono ku
  have t := Submodule.finrank_lt_finrank_of_lt uv
  refine ⟨by omega, fun e => ⟨?_,?_⟩⟩
  · change 2 * finrank F K + 1 = _
    omega
  intro x hx
  have eq : K = U := Submodule.eq_of_le_of_finrank_le ku (by omega)
  change l*x^4 ∈ K
  rw [eq]
  constructor
  · apply (test _).mpr
    intro y hy
    change Algebra.trace F E (l * (y^2 * (l*x^4))) = 0
    rw [show l * (y^2 * (l*x^4)) = (l*(x^2*y))^2 by ring,ts]
    exact h.pair hx hy
  · change Algebra.trace F E (l * (l*x^4)) = 0
    rw [show l * (l*x^4) = (l*x^2)^2 by ring,ts]
    exact h.square hx

end Frame


namespace Frame
variable [Finite E] (h : Frame l A B C)
include h

/-- A prime-power degree gives a necessary congruence at equality.
    The two numerical hypotheses on the degree hold for odd n. -/
theorem orbit {p₀ a : ℕ} [Fact p₀.Prime]
    (deg : finrank F E = p₀ ^ a)
    (hc : 3 ∣ 2 ^ finrank F E + 1) (ht : (finrank F E : F) = 1)
    (len : r + 2 = 3 * finrank F E) :
    2 ^ finrank F (rel A B C) ≡ 1 [MOD p₀] := by
  classical
  let := Fintype.ofFinite E
  let K := rel A B C
  have stab := (h.threshold.2 len).2
  let t : K → K := fun x => ⟨l * x.val^4, stab _ x.property⟩
  have hl : l ≠ 0 := by
    intro e
    have u := h.unit
    simp [p,e] at u
  have pc (x : E) : x ^ (2 ^ finrank F E) = x := by
    have c := Module.card_eq_pow_finrank (K:=F) (V:=E)
    rw [show Fintype.card F = 2 from ZMod.card 2] at c
    rw [← c]; exact FiniteField.pow_card x
  have cube : Function.Injective (fun x : E => l * x^3) := by
    intro x y e
    have m : x^3 = y^3 := mul_left_cancel₀ hl e
    obtain ⟨b,hb⟩ := hc
    have s := congrArg (fun u : E => u^b) m
    change (x^3)^b = (y^3)^b at s
    rw [← pow_mul, ← pow_mul, ← hb, pow_succ, pow_succ, pc, pc] at s
    apply (FiniteField.frobeniusAlgEquivOfAlgebraic F E).injective
    change x ^ Fintype.card F = y ^ Fintype.card F
    rw [show Fintype.card F = 2 from ZMod.card 2,sq,sq,s]
  have iter (x : K) (j : ℕ) :
      l * (t^[j] x).val ^ 3 = (l * x.val^3) ^ (4 ^ j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',pow_succ 4 j, pow_mul, ← ih]
      change l * (l * (t^[j] x).val ^ 4)^3 = _
      ring
  have per : t^[p₀ ^ a] = _root_.id := by
    funext x
    apply Subtype.ext
    apply cube
    change l * (t^[p₀ ^ a] x).val ^ 3 = l * x.val ^ 3
    rw [iter, ← deg, show 4 = 2 * 2 from rfl, mul_pow (2:ℕ) 2, pow_mul, pc, pc]
  have fx (x : K) (e : t x = x) : x = 0 := by
    by_contra ne
    have xn : x.val ≠ 0 := fun z => ne (Subtype.ext z)
    have m : l*x.val^4 = x.val := congrArg Subtype.val e
    have u : l * (x.val^2*x.val) = 1 := by
      apply mul_right_cancel₀ xn
      rw [one_mul]
      exact (show l*(x.val^2*x.val)*x.val = l*x.val^4 by ring).trans m
    have w := h.pair x.property x.property
    change Algebra.trace F E (l * (x.val^2*x.val)) = 0 at w
    rw [u, ← map_one (algebraMap F E), Algebra.trace_algebraMap, nsmul_eq_mul, ht,
      one_mul] at w
    exact one_ne_zero w
  let : Unique (Function.fixedPoints t) :=
    { default := ⟨0, by apply Subtype.ext; change l * (0:E)^4 = 0; simp⟩
      uniq := fun x => Subtype.ext (fx x.val x.property) }
  have m := Equiv.Perm.card_fixedPoints_modEq per
  rw [show Fintype.card (Function.fixedPoints t) = 1 from Fintype.card_unique, Module.card_eq_pow_finrank (K:=F),
      show Fintype.card F = 2 from ZMod.card 2] at m
  exact m

theorem degree_eleven (deg : finrank F E = 11) : 32 ≤ r := by
  have a := h.threshold
  by_contra! bad
  have len : r + 2 = 3 * finrank F E := by omega
  have k := (a.2 len).1
  have rank : finrank F (rel A B C) = 5 := by omega
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have e := h.orbit (p₀ := 11) (a := 1) (by simpa using deg)
    (by rw [deg]; decide) (by rw [deg]; decide) len
  rw [rank] at e
  exact (by decide : ¬ 2^5 ≡ 1 [MOD 11]) e

end Frame


def wt (a : Word r) : ℕ := ∑ i, (a i).val

lemma wsum (u v : Word r) : wt u + wt v = wt (u+v) + 2 * wt (u*v) := by
  unfold wt
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (by decide : ∀ x y : F, x.val+y.val=(x+y).val+2*(x*y).val) (u i) (v i)

lemma wdot (u v : Word r) : (wt (u*v) : F) = u ⬝ᵥ v := by
  simp [wt, dotProduct, F]

lemma wpar (u : Word r) : (wt u : F) = u ⬝ᵥ 1 := by simpa using wdot u 1

lemma residue (u v : Word r) (u0 : wt u % 4 = 0) (v0 : wt v % 4 = 0)
    (w0 : wt (u+v) % 4 = 0) : u ⬝ᵥ v = 0 := by
  have e := wsum u v
  rw [← wdot, ZMod.natCast_eq_zero_iff]
  omega

def good (a : Word r) := wt a % 4 = 0 ∨ wt a % 4 = 3

lemma inner (u v : Word r) (a : good u) (b : good v) (c : good (u+v)) :
    u ⬝ᵥ v = (wt u : F) * (wt v : F) := by
  have e := wsum u v
  rw [← wdot, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  unfold good at *
  change wt (u*v) % 2 = wt u * wt v % 2
  rw [Nat.mul_mod]
  have hu : wt u % 2 = 0 ∨ wt u % 2 = 1 := by omega
  have hv : wt v % 2 = 0 ∨ wt v % 2 = 1 := by omega
  rcases hu with h|h <;> rcases hv with g|g <;> rw [h,g] <;> omega

def tightCode {V : Type} [AddCommGroup V] [Module F V] (a : V →ₗ[F] Word r) : Prop :=
  (∃ x, a x = 1) ∧ ∀ y, good (a y)

def mult (a b c : E →ₗ[F] Word r) : Prop :=
  ∀ x y z, tri (a x) (b y) (c z) = Algebra.trace F E (x*y*z)

omit [FiniteDimensional F E] in
lemma normalize (a b c : E →ₗ[F] Word r) (hr : r % 4 = 3)
    (eq : mult a b c) (ha : tightCode a) (hb : tightCode b) (hc : tightCode c) :
    ∃ l : E, ∃ A B C : E →ₗ[F] Word r, Frame l A B C := by
  obtain ⟨⟨u,hu⟩,ga⟩ := ha
  obtain ⟨⟨v,hv⟩,gb⟩ := hb
  obtain ⟨⟨w,hw⟩,gc⟩ := hc
  let l := u*v*w
  let X := a.comp (LinearMap.mul F E u)
  let Y := b.comp (LinearMap.mul F E v)
  let Z := c.comp (LinearMap.mul F E w)
  have x1 : X 1 = 1 := by simpa [X] using hu
  have y1 : Y 1 = 1 := by simpa [Y] using hv
  have z1 : Z 1 = 1 := by simpa [Z] using hw
  have e (x y z : E) : tri (X x) (Y y) (Z z) = p l (x*y*z) := by
    change tri (a (u*x)) (b (v*y)) (c (w*z)) = Algebra.trace F E (u*v*w*(x*y*z))
    rw [eq]; congr 1; ring
  have px (x : E) : (wt (X x) : F) = p l x := by
    rw [wpar]; simpa [tri,y1,z1] using e x 1 1
  have py (x : E) : (wt (Y x) : F) = p l x := by
    rw [wpar]; simpa [tri,x1,z1] using e 1 x 1
  have pz (x : E) : (wt (Z x) : F) = p l x := by
    rw [wpar, dotProduct_comm]; simpa [tri,x1,y1] using e 1 1 x
  have self (M : E →ₗ[F] Word r) (gm : ∀ x, good (M x)) (pm : ∀ x, (wt (M x):F) = p l x)
      (x y : E) : M x ⬝ᵥ M y = p l x * p l y := by
    rw [← pm, ← pm]
    exact inner _ _ (gm x) (gm y) (by rw [← map_add]; exact gm _)
  refine ⟨l,X,Y,Z,?_,x1,y1,z1,e,self X (fun x => ga (u*x)) px,
    self Y (fun x => gb (v*x)) py,self Z (fun x => gc (w*x)) pz,?_⟩
  · rw [← px,x1, show wt (1:Word r) = r by simp [wt,show (1 : F).val = 1 by decide]]
    apply (ZMod.natCast_eq_natCast_iff r 1 2).mpr (by show r % 2 = 1 % 2; omega) |>.trans
    simp
  · intro x hx he
    have zero (t : Word r) (g : good t) (z : (wt t : F) = p l x) : wt t % 4 = 0 := by
      rw [hx,ZMod.natCast_eq_zero_iff] at z
      unfold good at g
      omega
    apply residue _ _ (zero _ (ga (u*x)) (px x)) (zero _ (gb (v*x)) (py x))
    change wt (X x + Y x) % 4 = 0
    rw [he]
    exact zero _ (gc (w*x)) (pz x)


section AnyField
variable {k L : Type} [Field k] [Field L] [Algebra k L] [Finite L]
    [FiniteDimensional k L] {s : ℕ}

def slice (a b c : L →ₗ[k] (Fin s → k)) : Prop :=
  ∀ x y z, (a x * b y) ⬝ᵥ c z = Algebra.trace k L (x*y*z)

def supp (u : Fin s → k) [DecidableEq k] := Finset.univ.filter fun i => u i ≠ 0

variable [DecidableEq k] {a b c : L →ₗ[k] (Fin s → k)}

def readAt (b : L →ₗ[k] (Fin s → k)) (u : Fin s → k) : L →ₗ[k] (supp u → k) where
  toFun y i := b y i
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma project (h : slice a b c) {x : L} (nx : x ≠ 0) :
    Function.Injective (readAt b (a x)) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun y hy => ?_
  have e : a x * b y = 0 := by
    ext i
    by_cases e : a x i = 0
    · simp [e]
    · have z : b y i = 0 := congrFun hy ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
      simp [z]
  have m : x*y = 0 := by
    apply (traceForm_nondegenerate k L).1
    intro z
    change Algebra.trace k L (x*y*z) = 0
    rw [← h, e, zero_dotProduct]
  exact (mul_eq_zero.mp m).resolve_left nx

theorem distance (h : slice a b c) {x : L} (nx : x ≠ 0) :
    finrank k L ≤ (supp (a x)).card := by
  simpa using LinearMap.finrank_le_finrank_of_injective (project h nx)

theorem basis_slice (h : slice a b c) {x : L} (nx : x ≠ 0)
    (tight : (supp (a x)).card = finrank k L) :
    Function.Bijective (readAt b (a x)) := by
  have eq : finrank k L = finrank k (supp (a x) → k) := by simp [tight]
  exact ⟨project h nx,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp
    (project h nx)⟩


/-- For all tight first-factor slices and every pair of active indices.
    No permutation, symmetry or choice of a preferred tight slice is needed. -/
theorem reciprocal (h : slice a b c) (w : Fin s → L)
    (rep : ∀ z i, c z i = Algebra.trace k L (w i * z))
    {x : L} (nx : x ≠ 0) (tight : (supp (a x)).card = finrank k L)
    (i j : supp (a x)) :
    b (x⁻¹ * (a x i.val • w i.val)) j.val = if j = i then 1 else 0 := by
  classical
  obtain ⟨y,hy⟩ := (basis_slice h nx tight).2 (fun d => if d = i then 1 else 0)
  have single (d : Fin s) : a x d * b y d = if d = i.val then a x d else 0 := by
    by_cases hd : d ∈ supp (a x)
    · have p₁ : b y d = if (⟨d,hd⟩ : supp (a x)) = i then 1 else 0 := congrFun hy ⟨d,hd⟩
      rw [p₁]
      by_cases he : d = i.val <;> simp [Subtype.ext_iff,he]
    · have noti : d ≠ i.val := by intro z; exact hd (z.symm ▸ i.property)
      simp only [supp,Finset.mem_filter, Finset.mem_univ,true_and,not_not] at hd
      simp [hd,noti]
  have e : x*y = a x i.val • w i.val := by
    apply sub_eq_zero.mp
    apply (traceForm_nondegenerate k L).1
    intro z
    change Algebra.trace k L ((x*y - a x i.val • w i.val)*z) = 0
    rw [sub_mul,map_sub,← h,smul_mul_assoc,map_smul,sub_eq_zero]
    simp [dotProduct, single, rep]
  rw [← e, inv_mul_cancel_left₀ nx]
  exact congrFun hy j

end AnyField

variable [Finite E]
lemma weight_lb {a b c : E →ₗ[F] Word r} (h : mult a b c) {x : E} (nx : x ≠ 0) :
    finrank F E ≤ wt (a x) := by
  have w : wt (a x) = (supp (a x)).card := by
    unfold wt supp
    rw [← Nat.cast_id ({i | a x i ≠ 0} : Finset (Fin r)).card, ← Finset.sum_boole]
    exact Finset.sum_congr rfl fun i _ => (by decide : ∀ v : F,
      v.val = if v ≠ 0 then 1 else 0) (a x i)
  rw [w]
  exact distance (a:=a) (b:=b) (c:=c) h nx

/-- Target property of length-31 binary linear codes of dimension 11 and
    minimum distance at least 11, discharged unconditionally in `Mu2Rank11.Direct11`. -/
def codeInput (V : Type) [AddCommGroup V] [Module F V] : Prop :=
  ∀ a : V →ₗ[F] Word 31, (∀ x, x ≠ 0 → 11 ≤ wt (a x)) → tightCode a

theorem no31 (deg : finrank F E = 11) (hc : codeInput E)
    (a b c : E →ₗ[F] Word 31) (h : mult a b c) : False := by
  have h' : mult b c a := fun x y z => by
    rw [← tri_rot,h]; congr 1; ring
  have h'' : mult c a b := fun x y z => by
    rw [← tri_rot,h']; congr 1; ring
  obtain ⟨_,_,_,_,fr⟩ := normalize a b c (by decide) h
    (hc a fun _ nx => deg ▸ weight_lb h nx)
    (hc b fun _ nx => deg ▸ weight_lb h' nx)
    (hc c fun _ nx => deg ▸ weight_lb h'' nx)
  exact (by decide : ¬ 32 ≤ 31) (fr.degree_eleven deg)


def more (a : E →ₗ[F] Word r) : E →ₗ[F] Word (r+1) where
  toFun x := Fin.cons 0 (a x)
  map_add' x y := by ext i; cases i using Fin.cases <;> simp
  map_smul' t x := by ext i; cases i using Fin.cases <;> simp

omit [FiniteDimensional F E] [Finite E] in
lemma extend {a b c : E →ₗ[F] Word r} (h : mult a b c) : mult (more a) (more b) (more c) := by
  intro x y z
  rw [← h,tri,dotProduct,Fin.sum_univ_succ]
  simp [more,tri,dotProduct]

omit [FiniteDimensional F E] [Finite E] in
lemma pad {a b c : E →ₗ[F] Word r} (h : mult a b c) {s : ℕ} (e : r ≤ s) :
    ∃ A B C : E →ₗ[F] Word s, mult A B C := by
  induction e with
  | refl => exact ⟨a,b,c,h⟩
  | step _ ih =>
    obtain ⟨A,B,C,t⟩ := ih
    exact ⟨_,_,_,extend t⟩

/-- The general, possibly asymmetric, multiplication formula. -/
theorem mu2_11_ge32_of_codeInput (deg : finrank F E = 11) (hc : codeInput E)
    (a b : E →ₗ[F] Word r) (w : Fin r → E)
    (formula : ∀ x y, ∑ i, (a x i * b y i) • w i = x*y) :
    32 ≤ r := by
  let c := LinearMap.pi (fun i => p (w i))
  have h : mult a b c := by
    intro x y z
    rw [← formula x y,Finset.sum_mul,map_sum]
    unfold tri dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_mul_assoc,map_smul]
    rfl
  by_contra! bad
  obtain ⟨X,Y,Z,hZ⟩ := pad h (show r ≤ 31 by omega)
  exact no31 deg hc X Y Z hZ


end Mu2Rank11
