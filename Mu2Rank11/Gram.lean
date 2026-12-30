import Mu2Rank11.Walsh
noncomputable section
open Module LinearMap Finset
open scoped BigOperators Classical
set_option linter.unusedSectionVars false
namespace Mu2Rank11
set_option maxHeartbeats 500000

variable {E : Type} [Field E] [Algebra F E] {r : ℕ}
variable {A B C : E →ₗ[F] Word r} {l : E}
def selfMap (M : E →ₗ[F] Word r) : E →ₗ[F] Dual F E :=
  (dotProductBilin F F).compl₁₂ M M
def defect (M : E →ₗ[F] Word r) := finrank F (range (selfMap M))

structure Units (l : E) (A B C : E →ₗ[F] Word r) : Prop where
  nz : l ≠ 0
  a1 : A 1 = 1
  b1 : B 1 = 1
  c1 : C 1 = 1
  eqn : ∀ x y z, tri (A x) (B y) (C z) = p l (x*y*z)
namespace Units
variable (h : Units l A B C)
include h
lemma ab (x y : E) : A x ⬝ᵥ B y = p l (x*y) := by
  simpa [tri, h.c1, dotProduct] using h.eqn x y 1
lemma ac (x y : E) : A x ⬝ᵥ C y = p l (x*y) := by
  simpa [tri, h.b1] using h.eqn x 1 y
lemma bc (x y : E) : B x ⬝ᵥ C y = p l (x*y) := by
  simpa [tri, h.a1] using h.eqn 1 x y


lemma sep [Finite E] [FiniteDimensional F E] {x y : E}
    (e : ∀ z, p l (z*x) = p l (z*y)) : x = y := by
  apply mul_left_cancel₀ h.nz
  apply sub_eq_zero.mp
  apply (traceForm_nondegenerate F E).1
  intro z
  change Algebra.trace F E ((l*x-l*y)*z) = 0
  rw [show (l*x-l*y)*z = l*(z*x) - l*(z*y) by ring,map_sub]
  exact sub_eq_zero.mpr (e z)

lemma diagzero {x : E} (hx : x ∈ rel A B C) : p l x = 0 := by
  have q := congrArg (fun v : Word r => v ⬝ᵥ (1 : Word r)) (show A x+B x+C x=0 from hx)
  have a0 : A x ⬝ᵥ (1 : Word r) = p l x := by simpa [h.b1] using h.ab x 1
  have b0 : B x ⬝ᵥ (1 : Word r) = p l x := by simpa [h.c1] using h.bc x 1
  have c0 : C x ⬝ᵥ (1 : Word r) = p l x := by
    rw [dotProduct_comm]; simpa [h.a1] using h.ac 1 x
  simpa only [add_dotProduct,a0,b0,c0,twice,zero_add,zero_dotProduct] using q
lemma pair {x y : E} (hx : x ∈ rel A B C) (hy : y ∈ rel A B C) :
    p l (x^2*y) = 0 := by
  have e1 : tri (A x) (B x) (A y) + p l (x*y) = p l (x^2*y) := by
    have u := h.eqn y x x
    rw [tri_rot, ← Frame.join hx, tri, mul_add, add_dotProduct,
        ← tri, ← tri, tri_rep, dotProduct_comm (B x) (A y), h.ab, mul_comm y x,
        tri_swap] at u
    rw [← show y*x*x = x^2*y by ring, mul_comm y x]
    exact u
  have e2 : p l (x*y) + tri (A x) (B x) (B y) = p l (x^2*y) := by
    have u := h.eqn x y x
    rw [tri_rot, tri_rot, tri_swap, ← Frame.join hx, tri, mul_add, add_dotProduct,
        ← tri, ← tri, tri_rep, h.ab] at u
    rw [← show x*y*x = x^2*y by ring]
    exact u
  rw [add_comm] at e2
  have sameval := add_right_cancel (e1.trans e2.symm)
  have u := h.eqn x x y
  rw [← Frame.join hy, tri, dotProduct_add, ← tri, ← tri, sameval, twice, ← sq] at u
  exact u.symm

variable [Finite E] [FiniteDimensional F E]

lemma half :
    2 * finrank F (rel A B C) + 1 ≤ finrank F E := by
  let K := rel A B C
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  have fs (x : E) : f x = x^2 := by
    change x ^ Fintype.card F = x ^ 2
    rw [show Fintype.card F = 2 from ZMod.card 2]
  let Z := ((LinearMap.mul F E l).comp f.toLinearMap).comp K.subtype
  have inj : Function.Injective Z := fun a b e => Subtype.ext (f.injective (mul_left_cancel₀ h.nz e))
  let U := (Algebra.traceForm F E).orthogonal K
  have ru : finrank F U = finrank F E - finrank F K :=
    LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate F E) K
  have lU : l ∈ U := by
    intro y hy
    change Algebra.trace F E (y*l) = 0
    rw [mul_comm]
    exact h.diagzero hy
  have notl : l ∉ range Z := by
    rintro ⟨x,hx⟩
    change l*f x.val = l at hx
    have q := f.injective (show f x.val = f 1 by
      rw [map_one]; exact mul_left_cancel₀ h.nz (hx.trans (mul_one l).symm))
    have e : A x.val+B x.val+C x.val=0 := x.property
    rw [q,h.a1,h.b1,h.c1,zz,zero_add] at e
    have j : A 1 = 0 := h.a1.trans e
    have t : ∀ z, p l (z*1) = p l (z*0) := by
      intro z
      rw [mul_comm z 1, ← h.ab,j,zero_dotProduct,mul_zero,map_zero]
    exact one_ne_zero (h.sep t)
  have lt : range Z < U := by
    constructor
    · rintro _ ⟨x,rfl⟩ y hy
      change Algebra.trace F E (y * (l * f x.val)) = 0
      rw [fs,show y*(l*x.val^2)=l*(x.val^2*y) by ring]
      exact h.pair x.property hy
    · exact fun u => notl (u lU)
  have t := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_range_of_inj inj,ru] at t
  change 2 * finrank F K + 1 ≤ finrank F E
  omega

lemma add3 (x y z t : E) :
    (A x+B y+C z) ⬝ᵥ (A t+B t+C t) =
      selfMap A x t + selfMap B y t + selfMap C z t := by
  change _ = A x ⬝ᵥ A t + B y ⬝ᵥ B t + C z ⬝ᵥ C t
  simp only [add_dotProduct,dotProduct_add,dotProduct_comm (B y) (A t),
    dotProduct_comm (C z) (A t),dotProduct_comm (C z) (B t),h.ab,h.ac,h.bc,mul_comm t y]
  linear_combination (twice (p l (x*t))) + (twice (p l (y*t))) + (twice (p l (t*z)))

lemma same2 {x y z : E} (e : A x+B y+C z=0)
    (ax : selfMap A x = 0) (byy : selfMap B y = 0) : x = z ∧ y = z := by
  constructor
  · apply h.sep
    intro t
    have v := congrArg (fun u : Word r => u ⬝ᵥ B t) e
    have w : B y ⬝ᵥ B t = 0 := DFunLike.congr_fun byy t
    simp only [add_dotProduct,w,zero_dotProduct,add_zero,h.ab,
      dotProduct_comm (C z) (B t),h.bc,mul_comm x t] at v
    exact add_right_cancel (v.trans (twice (p l (t*z))).symm)
  · apply h.sep
    intro t
    have v := congrArg (fun u : Word r => u ⬝ᵥ A t) e
    have w : A x ⬝ᵥ A t = 0 := DFunLike.congr_fun ax t
    simp only [add_dotProduct,w,zero_dotProduct,zero_add,
      dotProduct_comm (C z) (A t),dotProduct_comm (B y) (A t),h.ab,h.ac] at v
    exact add_right_cancel (v.trans (twice (p l (t*z))).symm)

omit h in
lemma relationSize {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (T : U →ₗ[F] Dual F E) (S : ((E × E) × E) →ₗ[F] Word r)
    (H : ((E × E) × E) →ₗ[F] U) (K : Submodule F E)
    (sub : ∀ v : ker S, H v.val ∈ ker T)
    (dd : ∀ x y z, S ((x,y),z) = 0 → H ((x,y),z) = 0 → x = z ∧ y = z ∧ z ∈ K) :
    3 * finrank F E ≤ finrank F (range S) + finrank F (ker T) + finrank F K := by
  let J : ker S →ₗ[F] ker T := (H.comp (ker S).subtype).codRestrict (ker T) sub
  let d := K.subtype
  let diag := (d.prod d).prod d
  have small : range ((ker S).subtype.comp (ker J).subtype) ≤ range diag := by
    rintro _ ⟨⟨⟨⟨⟨x,y⟩,z⟩,hv⟩,hp⟩,rfl⟩
    have h0 : H ((x,y),z) = 0 := congrArg Subtype.val (mem_ker.mp hp)
    obtain ⟨rfl,rfl,e⟩ := dd x y z hv h0
    exact ⟨⟨_,e⟩,rfl⟩
  have u := (Submodule.finrank_mono small).trans diag.finrank_range_le
  have injS : Function.Injective ((ker S).subtype.comp (ker J).subtype) :=
    fun _ _ eq => Subtype.ext (Subtype.ext eq)
  rw [finrank_range_of_inj injS] at u
  have j := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=ker S) (V₂:=ker T) J
  have jr : finrank F (range J) ≤ finrank F (ker T) := Submodule.finrank_le _
  have sr := S.finrank_range_add_finrank_ker
  simp only [finrank_prod] at sr
  omega

omit h in
lemma diagSize {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (T : U →ₗ[F] Dual F E) (S : ((E × E) × E) →ₗ[F] Word r)
    (H : ((E × E) × E) →ₗ[F] U) (D : E →ₗ[F] Word r)
    (pairing : ∀ x t, S x ⬝ᵥ D t = T (H x) t) :
    finrank F E + finrank F (range S) + finrank F (ker T) ≤
      r + finrank F U + finrank F (ker D) := by
  let K := ker D
  let L := T.dualMap.comp (Dual.eval F E)
  let B0 : LinearMap.BilinForm F (Word r) := dotProductBilin F F
  have nd : B0.Nondegenerate := by
    constructor
    · exact fun x e => dotProduct_eq_zero x e
    · exact fun x e => dotProduct_eq_zero x fun y => by rw [dotProduct_comm]; exact e y
  have low : range (D.comp (ker L).subtype) ≤ B0.orthogonal (range S) := by
    rintro _ ⟨t,rfl⟩ _ ⟨⟨⟨x,y⟩,z⟩,rfl⟩
    change S ((x,y),z) ⬝ᵥ D t.val = 0
    rw [pairing]
    exact DFunLike.congr_fun (mem_ker.mp t.property) (H ((x,y),z))
  let f := D.comp (ker L).subtype
  have ss : range ((ker L).subtype.comp (ker f).subtype) ≤ K := by
    rintro _ ⟨v,rfl⟩; exact v.property
  have sv := Submodule.finrank_mono ss
  have injL : Function.Injective ((ker L).subtype.comp (ker f).subtype) :=
    fun _ _ eq => Subtype.ext (Subtype.ext eq)
  rw [finrank_range_of_inj injL] at sv
  have wr : finrank F (Word r) = r := by simp [Word]
  have ld := Submodule.finrank_mono low
  rw [LinearMap.BilinForm.finrank_orthogonal nd,wr] at ld
  have sf := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=ker L) (V₂:=Word r) f
  have sr' := (range S).finrank_le
  rw [wr] at sr'
  have lt := L.finrank_range_add_finrank_ker
  have t1 : finrank F (range L) ≤ finrank F (range T) := by
    have tt : range L ≤ range T.dualMap := fun _ ⟨x,hx⟩ => ⟨Dual.eval F E x,hx⟩
    exact (Submodule.finrank_mono tt).trans_eq
      (LinearMap.finrank_range_dualMap_eq_finrank_range (K:=F) (V₁:=U) (V₂:=Dual F E) T)
  have t2 := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=U) (V₂:=Dual F E) T
  change finrank F (range f) ≤ _ at ld
  unfold K at sv
  omega

omit h in
lemma tripleDim (X Y Z : Type) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module F X] [Module F Y] [Module F Z] [FiniteDimensional F X] [FiniteDimensional F Y]
    [FiniteDimensional F Z] :
    finrank F ((X × Y) × Z) = finrank F X + finrank F Y + finrank F Z := by
  rw [finrank_prod,finrank_prod]

set_option synthInstance.maxSize 512 in
theorem gram :
    4 * finrank F E ≤ r + defect A + defect B + defect C + 2 * finrank F (rel A B C) := by
  let K := rel A B C
  let S := (A.coprod B).coprod C
  let D := A+B+C
  let U := (range (selfMap A) × range (selfMap B)) × range (selfMap C)
  let T : U →ₗ[F] Dual F E :=
    ((range (selfMap A)).subtype.coprod (range (selfMap B)).subtype).coprod
       (range (selfMap C)).subtype
  let H := ((selfMap A).rangeRestrict.prodMap (selfMap B).rangeRestrict).prodMap
    (selfMap C).rangeRestrict
  have sub : ∀ v : ker S, H v.val ∈ ker T := by
    rintro ⟨⟨⟨x,y⟩,z⟩,hv⟩
    apply mem_ker.mpr
    apply LinearMap.ext
    intro t
    change selfMap A x t + selfMap B y t + selfMap C z t = 0
    rw [← h.add3,show A x+B y+C z=0 from hv,zero_dotProduct]
  have dd : ∀ x y z, S ((x,y),z) = 0 → H ((x,y),z) = 0 → x=z ∧ y=z ∧ z ∈ K := by
    intro x y z hv hp
    have a0 : selfMap A x = 0 := congrArg (fun v : U => v.1.1.val) hp
    have b0 : selfMap B y = 0 := congrArg (fun v : U => v.1.2.val) hp
    have e : A x+B y+C z=0 := hv
    obtain ⟨rfl,rfl⟩ := h.same2 e a0 b0
    exact ⟨rfl,rfl,e⟩
  have rb := relationSize (U:=U) (E:=E) (r:=r) T S H K sub dd
  have eq : ∀ x t, S x ⬝ᵥ D t = T (H x) t := by
    rintro ⟨⟨x,y⟩,z⟩ t
    exact h.add3 x y z t
  have bound := diagSize (U:=U) (E:=E) (r:=r) T S H D eq
  have fU : finrank F U = defect A + defect B + defect C := by
    exact tripleDim (range (selfMap A)) (range (selfMap B)) (range (selfMap C))
  rw [fU,show ker D = K from rfl] at bound
  change 4 * finrank F E ≤ _ + 2 * finrank F K
  omega

theorem defect_bound :
    3 * finrank F E + 1 ≤ r + defect A + defect B + defect C ∧
    (Even (finrank F E) → 3 * finrank F E + 2 ≤ r + defect A + defect B + defect C) := by
  have := h.half
  have := h.gram
  refine ⟨by omega,?_⟩
  rintro ⟨k,hk⟩
  omega
end Units

end Mu2Rank11
