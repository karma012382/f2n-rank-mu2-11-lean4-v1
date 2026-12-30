import Std
namespace Mu2Rank11.TowerCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def a9 : List Nat := [1,2,4,3,5,6,73,146,292,219,365,438,161,426,340,267,501,254,233,314,116,467,157,334,401,242,492,355,125,286]
def c9 : List Nat := [235,398,471,357,89,178,476,371,126,175,269,209,396,467,358,95,181,313,460,339,102,159,309,249,368,120,168,264,208,416]
def a12 : List Nat := [1,2,4,3,5,6,585,1170,2340,1755,2925,3510,2721,4010,3412,1291,2037,766,1257,3386,2676,2515,3741,1870,1937,2290,1004,3939,1149,2846,3545,1634,3788,3003,789,2222,3889,858,1724,3179,2445,1510]
def c12 : List Nat := [2930,636,1195,2318,1751,3493,2698,788,1251,2462,2039,3453,2207,1845,3321,4010,3020,851,2348,1739,3478,4071,2909,625,699,1326,2255,1941,3553,3930,609,1178,2356,1787,3502,4047,150,295,221,433,506,364]

-- Powers 1,u,...,u^4 in F₂[u]/(u³+u+1) on the polynomial basis.
def uPow (i : Nat) : Nat := [1,2,4,3,6,7][i]!

-- Product of two binary basis vectors in F₈[T]/(T^d+T+c)
-- with c=u for d=3 and c=1 for d=4.
def basis (d i j : Nat) : Nat :=
  let e := i/3 + j/3
  let k := i%3 + j%3
  if e < d then uPow k <<< (3*e)
  else (uPow (if d = 3 then k+1 else k) + 8*uPow k) <<< (3*(e-d))

def evalMasks (i j : Nat) (pairs : List (Nat × Nat)) : Nat :=
  pairs.foldl (fun acc t => if t.1.testBit i && t.1.testBit j then acc ^^^ t.2 else acc) 0

def tensor (d : Nat) (a c : List Nat) : Bool :=
  a.length == 6*(2*d-1) && c.length == a.length &&
  a.eraseDups.length == a.length && c.eraseDups.length == c.length &&
  (List.range (3*d)).all (fun i => (List.range (3*d)).all
    (fun j => evalMasks i j (a.zip c) == basis d i j))

theorem nine : tensor 3 a9 c9 = true := by decide +kernel
theorem twelve : tensor 4 a12 c12 = true := by decide +kernel
end Mu2Rank11.TowerCheck
