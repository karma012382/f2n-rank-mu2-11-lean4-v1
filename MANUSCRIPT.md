# A Classification-Free Lower Bound $\mu_2(11) \ge 32$ and General Three-Axis Bounds for Finite-Field Multiplication

**Kangsu Kim**  
KΛRMA Research · ORCID: [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · [KARMA082@proton.me](mailto:KARMA082@proton.me)  
30 December 2026 · Version 1.0.0 · DOI: [10.5281/zenodo.25778300](https://doi.org/10.5281/zenodo.25778300)

## Abstract

Let $\mu_q(n)$ denote the general (possibly asymmetric) bilinear complexity of multiplication in $\mathbb{F}_{q^n}$ over $\mathbb{F}_q$. We prove that $\mu_2(11) \ge 32$. To our knowledge, $\mu_2(11) \ge 32$ improves on the published lower bound $31$. Single-axis coding bounds stop at the minimum length $N_2(11, 11) = 31$ of a binary $[r, 11, \ge 11]_2$ linear code, which is attained by the primitive narrow-sense BCH $[31, 11, 11]_2$ code. To surpass this barrier without invoking any external code classification, we first prove directly via Walsh–Hadamard second, third, and fourth moment inequalities that every even binary $[32, 11, \ge 12]_2$ linear code is doubly-even and contains the all-ones word. Applying this structural theorem to all three axes of a length-$31$ trilinear trace decomposition forces a $5$-dimensional relation subspace invariant under a twisted fourth-power map of order dividing $11$ with no nonzero fixed point, contradicting $2^5 - 1 \equiv 9 \pmod{11}$.

Beyond degree $11$, we prove a binary three-axis rank inequality $r + d_A + d_B + d_C \ge 3n + 1 + [2 \mid n]$ for decompositions whose three axes contain the all-ones word, without weight-divisibility hypotheses, where $d_A, d_B, d_C$ are the $\mathbb{F}_2$-ranks of the three self-inner-product Gram maps; we sharpen the general $q$-ary common-coordinate slice bound by counting linearly independent frames inside defect kernels; and we exhibit explicit flip-free tower decompositions of ranks $30$ and $42$ for $\mathbb{F}_{2^9}$ and $\mathbb{F}_{2^{12}}$, accompanied by exact integer interpolation cost bounds for genus-$0$ and genus-$1$ place menus. The lower bound $\mu_2(11) \ge 32$, the finite-field slice reciprocal identity, the binary three-axis rank inequality, and the degree-$9$ and degree-$12$ tower tensor identities are formalized in Lean 4.37.1 with Mathlib v4.37.1 using only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and the $q$-ary common-coordinate frame bound is formalized in Lean 4.37.1 with the finite-field linear Kneser inequality of Section 2.2 as the hypothesis `HLX k L`.

---

## 1. Introduction and Summary of Results

Let $k = \mathbb{F}_q$ be a finite field of order $q$, let $L = \mathbb{F}_{q^n}$ be its extension of degree $n \ge 1$, and let $T = \operatorname{Tr}_{L/k} : L \to k$ be the field trace. A bilinear multiplication decomposition of length $r$ over $k$ consists of $k$-linear maps $A, B : L \to k^r$ and output vectors $c_1, \dots, c_r \in L$ satisfying

$$xy = \sum_{i=1}^r A_i(x) B_i(y) c_i \qquad \text{for all } x, y \in L.$$

The bilinear complexity (tensor rank) $\mu_q(n)$ is the minimum length $r$ of such a decomposition, with no requirement that $A = B$. Because the trace pairing $(u, v) \mapsto T(uv)$ is nondegenerate on $L$, setting $C_i(z) = T(c_i z)$ yields the symmetric three-axis trilinear form

$$\sum_{i=1}^r A_i(x) B_i(y) C_i(z) = T(xyz) \qquad \text{for all } x, y, z \in L.$$

Every property derived from this trilinear identity applies equally to all three axes $A$, $B$, and $C$, even when $A \ne B$.

In particular, fixing any nonzero $x \in L$, the map $y \mapsto (B_i(y))_{i \in \operatorname{supp} A(x)}$ is injective, so each of the three linear maps $A, B, C : L \to k^r$ generates a linear $[r, n, \ge n]_q$ code (Brockett–Dobkin [2]). Letting $N_q(n, n)$ denote the minimum length of a linear $[r, n, \ge n]_q$ code, one has $\mu_q(n) \ge N_q(n, n) \ge \sum_{i=0}^{n-1} \lceil n / q^i \rceil \ge 2n - 1$. For $q = 2$ and $n = 11$, the primitive binary BCH code has parameters $[31, 11, 11]_2$, whereas no $[30, 11, 11]_2$ code exists (Grassl [8]), so $N_2(11, 11) = 31$ and single-axis distance bounds cannot exceed $31$.

| Degree $n$ | Published bounds on $\mu_2(n)$ | Updated range | Notes |
|---:|---:|---:|---|
| $1$ | $1$ | $1$ | Scalar multiplication |
| $2, 3, 4, 5, 6$ | $3, 6, 9, 13, 15$ | $3, 6, 9, 13, 15$ | Exact values [4, 11, 1] |
| $7$ | $21$ | $21$ | Exact value [10] |
| $8$ | $24$ | $24$ | Exact value [10] |
| $9$ | $26\text{--}30$ | $26\text{--}30$ | Upper bound [3, Table 1]; explicit $30$-term tower (Section 6) |
| $10$ | $28\text{--}33$ | $28\text{--}33$ | Upper bound [3, Table 1] |
| $11$ | $31\text{--}39$ | **$32\text{--}39$** | Lower bound Theorem 4 (Section 5); upper bound [3, Table 1] |
| $12$ | $34\text{--}42$ | $34\text{--}42$ | Upper bound [3, Table 1]; explicit $42$-term tower (Section 6) |

*Table 1.* Known bounds for general binary bilinear complexity $\mu_2(n)$ for $1 \le n \le 12$, compared with the summary table of Khoruzhii–Moosbauer–Wood [10] (2026-12-21 edition), Ballet et al. [1, Table 2], Cenk–Özbudak [3, Table 1], Chudnovsky–Chudnovsky [4], Montgomery [11], Dumas–Lia–Sheekey [6], and Cotardo–Zullo [5].

Our main theorems are organized as follows:

- **Section 2 (General $q, n$ common-coordinate frame bounds):** We formalize the slice defect rank, prove the finite-field linear Kneser inequality $D_n(u, v) = \min_{e \mid n} e(\lceil u/e \rceil + \lceil v/e \rceil - 1)$, and sharpen the common-coordinate slice count by replacing the matrix-ball sum with a Gaussian binomial factor (Theorem 1).
- **Section 3 (Three-axis relation spaces in characteristic $2$):** For decompositions whose three axes contain the all-ones word, without weight-divisibility hypotheses, we prove $r + d_A + d_B + d_C \ge 3n + 1 + [2 \mid n]$ in terms of the three self-inner-product Gram ranks (Theorem 2), and recall the divisible-frame threshold $r \ge 3n - 2$ and twisted fourth-power orbit congruence at equality.
- **Section 4 (Classification-free structure of even $[32, 11, \ge 12]_2$ codes):** Using Walsh–Hadamard second, third, and fourth moment bounds and residual codes, we prove directly that every even binary $[32, 11, \ge 12]_2$ code is doubly-even and contains the all-ones word $\mathbf{1}$ (Theorem 3).
- **Section 5 (Proof of $\mu_2(11) \ge 32$):** Combining Theorem 3 with the divisible-frame orbit obstruction yields $\mu_2(11) \ge 32$ for every asymmetric bilinear decomposition (Theorem 4).
- **Section 6 (Degrees $9$ and $12$ towers and interpolation menu):** We verify explicit $30$-term ($\mathbb{F}_{2^9}$) and $42$-term ($\mathbb{F}_{2^{12}}$) tower decompositions, prove that no elementary flip move exists on any MDS tower composition, and report exact integer dynamic programming minima over genus-$0$ and genus-$1$ place menus.

---

## 2. Common-Coordinate Slice Defects over Arbitrary Finite Fields

Let $k = \mathbb{F}_q$ and $L = \mathbb{F}_{q^n}$, and write $B_i(y) = T(b_i y)$ and $C_i(z) = T(c_i z)$ for $b_i, c_i \in L$.

### 2.1 Slice Defects and Reciprocal Identities

For any $x \in L^\times$, let $S = \operatorname{supp} A(x)$ and $s = |S|$. Define $B_S : L \to k^S$ by $B_S(y) = (T(b_j y))_{j \in S}$ and $C_{S,x} : k^S \to L$ by $C_{S,x}(v) = x^{-1} \sum_{i \in S} A_i(x) c_i v_i$. The multiplication identity says $C_{S,x} B_S = \operatorname{id}_L$. Consequently $B_S$ is injective, $s \ge n$, and all three axes are $[r, n, \ge n]_q$ codes (`Mu2Rank11.distance`). Moreover $P_x = B_S C_{S,x}$ is idempotent with $\operatorname{im}(I_S - P_x) = \ker C_{S,x}$, so the defect rank satisfies

$$\operatorname{rank}(I_S - P_x) = s - n$$

(`Mu2Rank11.Common.splitDefect`). When $s = n$, $B_S$ is bijective (`Mu2Rank11.basis_slice`), $P_x = I_S$, and reversing the order of the square inverse yields the reciprocal trace identity (`Mu2Rank11.reciprocal`):

$$A_i(x)\, T(b_j c_i / x) = \delta_{ji} \qquad (i, j \in S). \tag{1}$$

Now fix a nonempty coordinate subset $J \subseteq \{1, \dots, r\}$ of size $t = |J|$, nonzero values $\delta \in (k^\times)^J$, and an integer $h \ge 0$. Consider the set of messages

$$X = \{x \in L^\times : A(x)|_J = \delta,\ \operatorname{wt}(A(x)) \le n + h\}.$$

For $t > n + h$, $X$ is empty. Set $B = B_J : L \to k^J$, $C(v) = \sum_{i \in J} \delta_i c_i v_i$, and $R(z) = B M_z C : k^J \to k^J$, where $M_z$ denotes multiplication by $z$ on $L$. Compressing $I_S - P_x$ via coordinate inclusion $k^J \hookrightarrow k^S$ and projection $k^S \twoheadrightarrow k^J$ cannot increase rank (`Mu2Rank11.Common.compress`), giving

$$E_x := I_t - R(x^{-1}), \qquad \operatorname{rank} E_x \le h, \qquad \operatorname{rank} R(x^{-1} - y^{-1}) \le 2h \quad (x, y \in X).$$

When $X \ne \varnothing$ and $d := t - h > 0$, the subspaces $U = \langle b_j : j \in J \rangle$ and $V = \langle c_i : i \in J \rangle$ each have dimension at least $d$, and $\dim \ker E_x \ge d$ for every $x \in X$ (`Mu2Rank11.Common.fixedRank`).

### 2.2 Product-Space Dimension Bound for Finite Field Extensions

For integers $1 \le u, v \le n$, define

$$D_n(u, v) := \min_{e \mid n} e\bigl(\lceil u / e \rceil + \lceil v / e \rceil - 1\bigr), \qquad D_n(u) := D_n(u, u),$$

with $D_n(u, v) = 0$ if $u \le 0$ or $v \le 0$.

**Proposition 2.1 (Finite-field linear Kneser inequality; Hou–Leung–Xiang [9], Eliahou–Lecouvey [7, Theorem 1.2]).** *Let $U, V \subseteq L = \mathbb{F}_{q^n}$ be nonzero $k$-subspaces of dimensions $u$ and $v$, and let $P = \langle UV \rangle_k$ be the $k$-linear span of $\{uv : u \in U, v \in V\}$. Then $\dim_k P \ge D_n(u, v)$.*

*Proof.* Let $H = \{a \in L : a P \subseteq P\}$ be the stabilizer of $P$. Because $P \ne 0$ and multiplication by a nonzero element of $L$ is injective, $H$ is an intermediate subfield $k \subseteq H \subseteq L$ of degree $e = [H : k] \mid n$. Replacing $U$ and $V$ by $\langle H U \rangle$ and $\langle H V \rangle$ leaves $P$ unchanged and raises their $k$-dimensions to multiples of $e$ at least $e \lceil u / e \rceil$ and $e \lceil v / e \rceil$, respectively. It therefore suffices to prove $\dim_k U + \dim_k V \le \dim_k P + e$ for arbitrary nonzero $U, V \subseteq L$.

Extend scalars to an algebraic closure $\bar{k}$ of $k$. Since $k$ is perfect, $L \otimes_k \bar{k} \cong \bar{k}^n$ via the $n$ distinct embeddings $\sigma_1, \dots, \sigma_n : L \hookrightarrow \bar{k}$, preserving $\dim U$, $\dim V$, $\dim P$, and the stabilizer dimension $e = \dim \{a \in L \otimes_k \bar{k} : a P_{\bar{k}} \subseteq P_{\bar{k}}\}$. Choose matrices over $\bar{k}$ whose row spaces are $U_{\bar{k}}$ and $V_{\bar{k}}$, and let $a_i, b_i$ denote their $i$-th columns ($1 \le i \le n$). Because every nonzero element of $L$ has all $n$ conjugates nonzero, each column $a_i$ and $b_i$ is nonzero. The row space $P_{\bar{k}}$ is spanned by the rows of the matrix whose $i$-th column is the rank-$1$ tensor $z_i = a_i \otimes b_i$, so $\dim P = \operatorname{rank}\{z_1, \dots, z_n\}$.

Choose a column basis $B \subseteq \{1, \dots, n\}$ for $\{z_1, \dots, z_n\}$, so $|B| = \dim P$. Initialize a partition of $B$ into $|B|$ singleton blocks. Process each non-basis index $i \notin B$ in turn: expand $z_i = \sum_{j \in B} \gamma_{ij} z_j$, and merge all current blocks containing any $j \in B$ with $\gamma_{ij} \ne 0$ (assigning $i$ to the merged block). A diagonal multiplier $(\lambda_1, \dots, \lambda_n) \in \bar{k}^n$ preserves $P_{\bar{k}}$ if and only if it preserves every linear relation among the columns $z_1, \dots, z_n$, which holds if and only if $\lambda_i = \lambda_j$ whenever $\gamma_{ij} \ne 0$. Hence the final number of blocks equals the stabilizer dimension $e$.

We claim that after every step, each block $M$ satisfies

$$\dim \langle a_j : j \in M \rangle + \dim \langle b_j : j \in M \rangle \le |M \cap B| + 1.$$

Initially each singleton $\{j\} \subseteq B$ has $1 + 1 \le 1 + 1$. When a new column $z_i$ meets $b$ existing blocks $M_1, \dots, M_b$, write $z_i = \sum_{r=1}^b Z_r$, where each $Z_r = \sum_{j \in M_r \cap B} \gamma_{ij} z_j$ is nonzero. Consider the block-diagonal tensor $\bigoplus_{r=1}^b Z_r$ in $\bigl(\bigoplus_{r=1}^b A_r\bigr) \otimes \bigl(\bigoplus_{r=1}^b B_r\bigr)$, where $A_r = \langle a_j : j \in M_r \rangle$ and $B_r = \langle b_j : j \in M_r \rangle$. This block-diagonal tensor has rank at least $b$. Under the natural surjections $\bigoplus_r A_r \to \sum_r A_r$ and $\bigoplus_r B_r \to \sum_r B_r$, with kernel dimensions $\ell_1$ and $\ell_2$, the image is the rank-$1$ tensor $z_i$, so $\ell_1 + \ell_2 \ge b - 1$. Contracting $z_i = a_i \otimes b_i$ against linear functionals shows $a_i \in \sum_r A_r$ and $b_i \in \sum_r B_r$. Hence

$$\dim\Bigl(\sum_{r=1}^b A_r\Bigr) + \dim\Bigl(\sum_{r=1}^b B_r\Bigr) = \sum_{r=1}^b (\dim A_r + \dim B_r) - (\ell_1 + \ell_2) \le \sum_{r=1}^b (|M_r \cap B| + 1) - (b - 1) = \Bigl|\bigcup_{r=1}^b M_r \cap B\Bigr| + 1.$$

Summing the final block inequalities over all $e$ blocks yields $\dim U + \dim V \le |B| + e = \dim P + e$. Applying this to $\langle H U \rangle$ and $\langle H V \rangle$ completes the proof. $\square$

### 2.3 Sharpened Frame-Counting Bound

Let $F_q(m, a) := \prod_{i=0}^{a-1} (q^m - q^i)$ denote the number of ordered $a$-frames of linearly independent vectors in $\mathbb{F}_q^m$ (with $F_q(m, 0) = 1$). Since $\ker R = \langle U V \rangle^{\perp_T}$, each fixed value of $R(x^{-1})$ has at most $q^{n - D_n(d)}$ preimages (`Mu2Rank11.Common.compatibility`, with the conclusion of Proposition 2.1 as the Lean hypothesis `Stabilized`), and counting $t \times t$ defect matrices of rank at most $\min(t, h)$ gives the matrix-ball bound

$$|X| \le q^{n - D_n(t - h)} \sum_{j=0}^{\min(t, h)} \frac{F_q(t, j)^2}{F_q(j, j)}. \tag{2}$$

Counting pairs $(x, (v_1, \dots, v_a))$ where $x \in X$ and $(v_1, \dots, v_a)$ is an ordered linearly independent $a$-frame in $\ker E_x$ yields a strictly stronger bound (`Mu2Rank11.Common.frameBound`, with Proposition 2.1 as the Lean hypothesis `HLX k L`).

**Theorem 1.** *Assume $X \ne \varnothing$, $d = t - h > 0$, $u = \dim_k U$, and $1 \le a \le d$. Then*

$$|X|\, F_q(d, a) \le F_q(t, a)\, q^{n - D_n(u, a)}. \tag{3}$$

*In particular, taking $a = d$ and $u \ge d$ yields*

$$|X| \le \begin{bmatrix} t \\ d \end{bmatrix}_q q^{n - D_n(d)}, \qquad \begin{bmatrix} t \\ d \end{bmatrix}_q := \frac{F_q(t, d)}{F_q(d, d)}. \tag{4}$$

*Proof.* Every $x \in X$ satisfies $\dim_k \ker E_x \ge d$, so $\ker E_x$ contains at least $F_q(d, a)$ ordered linearly independent $a$-frames in $k^J$. Conversely, fix any ordered linearly independent $a$-frame $(v_1, \dots, v_a)$ in $k^J$. If some $y \in X$ fixes all $v_i$, then $B M_{y^{-1}} C(v_i) = v_i$, so the vectors $w_i = C(v_i) \in L$ are linearly independent. Any $x \in X$ fixing all $v_i$ satisfies $B(x^{-1} w_i) = v_i$ for $1 \le i \le a$; the homogeneous kernel consists of those $z \in L$ orthogonal under $T$ to $\langle U \cdot \langle w_1, \dots, w_a \rangle \rangle$, which by Proposition 2.1 has dimension at most $n - D_n(u, a)$. Double counting the incidence pairs gives (3), and setting $a = d$ gives (4). $\square$

For $0 < h < t$, every $d$-dimensional subspace of $k^J$ is the kernel of at least one matrix of rank $h$, and the zero matrix also contributes $1$ to (2), so the coefficient $\binom{t}{d}_q$ in (4) is strictly smaller than the matrix-ball sum in (2). Exact integer evaluation in `verify.py` confirms strict improvement across all $1{,}144$ parameter tuples with $h > 0$ among the $1{,}456$ cases $2 \le q \le 5$, $1 \le t \le n \le 12$, $0 \le h < t$; for instance, at $q = 2, t = 5, h = 1$, the bound drops from $3{,}848$ to $124$ ($n = 9$), from $30{,}784$ to $992$ ($n = 10$), from $15{,}392$ to $496$ ($n = 11$), and from $246{,}272$ to $7{,}936$ ($n = 12$).

---

## 3. Three-Axis Relation Spaces and Rank Inequalities in Characteristic 2

Throughout this section let $k = \mathbb{F}_2$, $L = \mathbb{F}_{2^n}$, and let $\cdot$ denote the standard dot product on $\mathbb{F}_2^r$.

### 3.1 General Three-Axis Rank Inequality Without Divisibility

Suppose all three axes of a length-$r$ multiplication decomposition contain the all-ones vector $\mathbf{1} \in \mathbb{F}_2^r$, with preimages $u, v, w \in L^\times$. Replacing $x, y, z$ by $ux, vy, wz$ and setting $\lambda = uvw \ne 0$ and $P(t) = T(\lambda t)$ normalizes the decomposition to

$$A(1) = B(1) = C(1) = \mathbf{1}, \qquad \sum_{i=1}^r A_i(x) B_i(y) C_i(z) = P(xyz).$$

Setting one variable to $1$ gives the cross-axis inner products $A(x) \cdot B(y) = A(x) \cdot C(y) = B(x) \cdot C(y) = P(xy)$, and setting two variables to $1$ gives $A(x) \cdot \mathbf{1} = B(x) \cdot \mathbf{1} = C(x) \cdot \mathbf{1} = P(x)$. Note that $P(1) = r \bmod 2$ is not assumed to be $1$. Define the three self-inner-product Gram maps $G_A, G_B, G_C : L \to L^*$ by $G_A(x)(y) = A(x) \cdot A(y)$ (and similarly for $B, C$), let $d_A, d_B, d_C$ be their $\mathbb{F}_2$-ranks, and let $K = \ker(A + B + C)$ with $k_0 = \dim_{\mathbb{F}_2} K$.

**Theorem 2 (`Mu2Rank11.Units.half`, `Units.gram`, `Units.defect_bound`).** *For any decomposition whose three axes contain the all-ones word, without weight-divisibility hypotheses or parity assumptions on $r$,*

$$2k_0 + 1 \le n, \qquad 4n \le r + d_A + d_B + d_C + 2k_0, \tag{5}$$

*and consequently*

$$r + d_A + d_B + d_C \ge 3n + 1 + [2 \mid n]. \tag{6}$$

*Proof.* First, for any $x \in K$, dotting $A(x) + B(x) + C(x) = 0$ with $\mathbf{1}$ gives $3 P(x) = P(x) = 0$. For $x, y \in K$, let $U = A(x) B(x)$ (coordinatewise product in $\mathbb{F}_2^r$). Substituting $C(x) = A(x) + B(x)$ into the trilinear identity at $(y, x, x)$ and $(x, y, x)$ gives

$$U \cdot A(y) + P(xy) = P(x^2 y) = U \cdot B(y) + P(xy).$$

Hence $U \cdot A(y) = U \cdot B(y)$, and summing gives $P(x^2 y) = U \cdot C(y) = 0$. Therefore $\lambda K^2 \subseteq K^{\perp_T}$. Moreover $\lambda \in K^{\perp_T}$ since $P(K) = 0$. If $\lambda \in \lambda K^2$, then $1 \in K^2$, so $1 \in K$ because squaring is bijective on $L$; then $A(1) + B(1) + C(1) = \mathbf{1} = 0$, contradicting $\lambda \ne 0$ via $P(z) = A(1) \cdot B(z) = 0$. Thus $\lambda K^2 \subsetneq K^{\perp_T}$, whence $k_0 + 1 \le n - k_0$, i.e., $2k_0 + 1 \le n$.

Second, define $S : L^3 \to \mathbb{F}_2^r$ by $S(x, y, z) = A(x) + B(y) + C(z)$, $D = A + B + C : L \to \mathbb{F}_2^r$, $U_{\mathrm{gr}} = \operatorname{im} G_A \oplus \operatorname{im} G_B \oplus \operatorname{im} G_C$ (dimension $d_A + d_B + d_C$), $M(x, y, z) = (G_A x, G_B y, G_C z) \in U_{\mathrm{gr}}$, and $\Sigma : U_{\mathrm{gr}} \to L^*$ by $\Sigma(f_1, f_2, f_3) = f_1 + f_2 + f_3$. Because cross-axis terms pair off twice in characteristic $2$,

$$S(x, y, z) \cdot D(t) = (\Sigma(M(x, y, z)))(t) \qquad \text{for all } x, y, z, t \in L.$$

Thus $M(\ker S) \subseteq \ker \Sigma$. If $(x, y, z) \in \ker S \cap \ker M$, then dotting $A(x) + B(y) + C(z) = 0$ with $A(t)$ and $B(t)$ and using $G_A x = G_B y = 0$ yields $P((y + z)t) = 0$ and $P((x + z)t) = 0$ for all $t \in L$, so $x = y = z \in K$. Hence $\dim \ker S \le \dim \ker \Sigma + k_0$, giving $3n \le \operatorname{rank} S + \dim \ker \Sigma + k_0$. Dually, letting $\mathcal{L} : L \to U_{\mathrm{gr}}^*$ be the transpose of $\Sigma$ composed with $L \hookrightarrow L^{**}$, we have $D(\ker \mathcal{L}) \subseteq (\operatorname{im} S)^\perp$ and $\operatorname{rank} \mathcal{L} \le \operatorname{rank} \Sigma$, so $n \le r - \operatorname{rank} S + \operatorname{rank} \Sigma + k_0$. Adding the two inequalities and using $\dim \ker \Sigma + \operatorname{rank} \Sigma = d_A + d_B + d_C$ yields (5), and combining (5) with $2k_0 \le n - 1 - [2 \mid n]$ yields (6). $\square$

**Boundary examples (`verify.py`).** In $L = \mathbb{F}_2[u]/(u^3 + u^2 + 1)$ with $P(a + bu + cu^2) = a + c$, enumerating the $32$ admissible odd-mask triples yields a $9$-term decomposition (`mask = 315630602`) with $A(1) = B(1) = C(1) = \mathbf{1}$, $d_A = d_B = d_C = 1$, first-axis weight profile $(0, 9, 6, 3, 5, 4, 3, 6)$, and $u \in K$ with $P(u^2) = 1$, showing that the square-vanishing condition $P(K^2) = 0$ is not needed for (5)–(6). Appending the four zero-sum triples $(a, 1, 1)$ ($a \in \{1, 3, 5, 7\}$) preserves the multiplication identity while raising $d_A$, showing that all-ones words alone do not force $d_A = 1$. Removing all-ones words permits the $6$-term $\mathbb{F}_8$ decomposition used in Section 6, which lies below $3n - 2 = 7$.

### 3.2 Divisible Three-Axis Frames and Orbit Obstructions

Now assume $r \equiv 3 \pmod 4$ and that each of the three axes contains $\mathbf{1}$ and has all codeword weights congruent to $0$ or $3 \pmod 4$. Since $\operatorname{wt}(u + v) + 2\operatorname{wt}(uv) = \operatorname{wt}(u) + \operatorname{wt}(v)$, every word weight satisfies $\operatorname{wt}(A(x)) \equiv 3 P(x) \pmod 4$, which forces $A(x) \cdot A(y) = P(x) P(y)$ (and similarly for $B, C$), so $d_A = d_B = d_C = 1$. Furthermore, for $x \in K$, all three words $A(x), B(x), C(x)$ have weights divisible by $4$ and satisfy $A(x) + B(x) = C(x)$, forcing $P(x^2) = A(x) \cdot B(x) = 0$.

**Proposition 3.1 (`Mu2Rank11.Frame.threshold`, `Frame.orbit`).** *Under the above divisibility hypotheses, $r \ge 3n - 2$. At equality $r = 3n - 2$, one has $2k_0 + 1 = n$, and the twisted fourth-power map $\sigma(x) = \lambda x^4$ preserves $K$. If moreover $n = p^a$ is an odd prime power, then*

$$2^{(n-1)/2} \equiv 1 \pmod p. \tag{7}$$

*Proof.* At equality $r = 3n - 2$, Theorem 2 gives $2k_0 + 1 = n$, and since $P(K^2) = 0$ and $P(K^2 K) = 0$ while $P(1) = 1$, we have $K = (K^2)^{\perp_P} \cap \ker P$. Because absolute trace is square-invariant ($T(t^2) = T(t)$), for every $x, y \in K$ we obtain $P(\lambda x^4) = T((\lambda x^2)^2) = P(x^2) = 0$ and $P(\lambda x^4 y^2) = T((\lambda x^2 y)^2) = P(x^2 y) = 0$, so $\sigma(x) = \lambda x^4 \in K$. When $n$ is odd, $3 \mid (2^n + 1)$, so $\phi(x) = \lambda x^3$ is bijective on $L$ and conjugates $\sigma$ to the fourth-power map: $\phi(\sigma(x)) = \phi(x)^4$. Hence $\sigma^n = \operatorname{id}_K$. Any nonzero fixed point $x \in K \setminus \{0\}$ of $\sigma$ satisfies $\lambda x^3 = 1$, yielding $0 = P(x^3) = T(1) = 1$, a contradiction. Thus $0$ is the unique fixed point of $\sigma$ on $K$; when $n = p^a$, all nonzero orbits have lengths divisible by $p$, giving $2^{k_0} - 1 \equiv 0 \pmod p$. $\square$

More generally, for any odd $n$, choosing $\rho \in L$ with $\rho^3 = \lambda$ and setting $L_0 = \rho K \subseteq H_0 = \ker T$ produces a Frobenius-invariant self-orthogonal subspace $L_0 = L_0^\perp$ in $H_0$. Because Frobenius $F$ acts on $H_0$ with characteristic polynomial $(X^n - 1)/(X - 1)$ (squarefree for odd $n$) and $H_0/L_0$ is dual to $L_0$, no irreducible factor of $(X^n - 1)/(X - 1)$ over $\mathbb{F}_2$ can be self-reciprocal; thus equality is impossible whenever any prime $p \mid n$ has even multiplicative order $\operatorname{ord}_p(2)$. By contrast, at $n = 7$ ($\operatorname{ord}_7(2) = 3$ is odd), $K = \ker(x \mapsto x + x^2 + x^8)$ in $\mathbb{F}_2[t]/(t^7 + t + 1)$ is an $8$-element Frobenius-invariant subspace with $T(K) = T(K^2 K) = 0$, so the orbit test alone does not obstruct $r = 19$ in degree $7$.

---

## 4. Classification-Free Structure of Even Binary $[32, 11, \ge 12]$ Codes

For any linear map $a : V \to \mathbb{F}_2^m$ on a finite $\mathbb{F}_2$-vector space $V$, write $w(u)$ for the Hamming weight of $u \in \mathbb{F}_2^m$ and define the Walsh sum

$$W_a(x) := \sum_{i=1}^m (-1)^{a(x)_i} = m - 2 w(a(x)).$$

Since $\sum_{x \in V} (-1)^{\varphi(x)}$ equals $|V|$ if $\varphi = 0$ and $0$ otherwise for any linear functional $\varphi : V \to \mathbb{F}_2$, expanding $W_a$ and $W_a^2$ gives the basic moment bounds

$$\sum_{x \in V} W_a(x) \ge 0, \qquad \sum_{x \in V} W_a(x)^2 \ge m |V|. \tag{8}$$

For any $x \in V$, let $S = \operatorname{supp} a(x)$ and let $b(y) = a(y)|_{S^c}$ be the residual projection onto the $m - w(a(x))$ coordinates outside $S$. Every $y \in V$ satisfies the residual identity

$$w(a(y)) + w(a(x + y)) = w(a(x)) + 2 w(b(y)). \tag{9}$$

If $0 < w(a(x)) < 2 d_{\min}$, then $\ker b = \{0, x\}$, since any $y \in \ker b \setminus \{0, x\}$ would violate (9). Moreover, if a linear code $K \to \mathbb{F}_2^\ell$ contains $\mathbf{1}_\ell$ and every $z \in K \setminus \{0, \mathbf{1}_\ell\}$ has balanced weight $\ell/2$ ($W(z) = 0$), then $|K| \mid 2\ell$ (`Mu2Rank11.balanced`): fixing any coordinate $i$, $\sum_{z \in K} W(z) (-1)^{z_i} = 2\ell$, while expanding $W(z)$ writes the left-hand side as a sum of character sums, each a multiple of $|K|$.

**Lemma 4.1 (`Mu2Rank11.no13`).** *There is no even binary linear code of length $13$, dimension at least $5$, and minimum distance at least $6$.*

*Proof.* Let $D$ be such a code ($|D| \ge 32$). A word of weight $10$ has residual kernel of dimension $\le 1$, impossible since only $3$ coordinates lie outside its support and $\dim D \ge 5$. For a word $x$ of weight $12$, the kernel $K$ of restriction to the single outside coordinate has $\dim K \ge 4$ ($|K| \ge 16$), and every $z \in K \setminus \{0, x\}$ has weight $6$ inside $\operatorname{supp} x$ by (9), contradicting $|K| \mid 24$. Hence every nonzero codeword has weight $6$ or $8$, i.e., $W(x) \in \{1, -3\}$, so $W(x)^2 + 2 W(x) = 3$. Summing over $D$ (with $W(0) = 13$, $13^2 + 2 \cdot 13 - 3 = 192$) and applying (8) gives $13 |D| \le 3 |D| + 192$, contradicting $|D| \ge 32$ (margin $128$). $\square$

**Lemma 4.2 (`Mu2Rank11.no19`).** *There is no even binary linear code of length $19$, dimension $10$, and minimum distance at least $6$.*

*Proof.* Suppose $C_0 \subseteq \mathbb{F}_2^{19}$ is such a code, and let $D = C_0^\perp$ ($\dim D = 9$, $|D| = 512$). Because $C_0$ is even, $\mathbf{1} \in D$. If $D$ contained a nonzero word $u$ of weight at most $6$, choosing a $6$-subset $s \supseteq \operatorname{supp} u$ would give $\operatorname{rank}(C_0|_s) \le 5$, so shortening $C_0$ on $s$ would yield an even $[13, \ge 5, \ge 6]_2$ code, contradicting Lemma 4.1. By symmetry under adding $\mathbf{1}$, every $u \in D \setminus \{0, \mathbf{1}\}$ has weight in $\{7, 8, 9, 10, 11, 12\}$, hence $|W(u)| \le 5$ and $W(u)^4 \le 25 W(u)^2$.

Since $C_0$ has no codeword of weight $2$, distinct coordinates of $D$ have nonzero sum, so $\sum_{u \in D} W(u)^2 = 19 \cdot 512$. Expanding $\sum_{u \in D} W(u)^4 = \sum_{i, j, k, l} \sum_{u \in D} (-1)^{u_i + u_j + u_k + u_l}$ and keeping only the nonnegative diagonal pairings ($i = j, k = l$, plus $i = k \ne j = l$ and $i = l \ne j = k$) yields $\sum_{u \in D} W(u)^4 \ge (19^2 + 2 \cdot 19 \cdot 18) \cdot 512 = 1045 \cdot 512$. Combining this with the pointwise upper bound (where $0$ and $\mathbf{1}$ each exceed $25 W^2$ by $19^4 - 25 \cdot 19^2 = 121{,}296$) gives

$$1045 \cdot 512 \le \sum_{u \in D} W(u)^4 \le 25 \cdot 19 \cdot 512 + 2 \cdot 121{,}296,$$

which fails by $49{,}248$. $\square$

**Theorem 3 (`Mu2Rank11.fourDiv`, `bad24`, `bad28`, `allOne`, `codeDirect`).** *Every even binary linear code $C$ of length $32$, dimension $11$, and minimum distance at least $12$ is doubly-even (all weights divisible by $4$) and contains the all-ones vector $\mathbf{1}$.*

*Proof.* **Step 1 (Divisibility by $4$; `fourDiv`).** Suppose first that $x \in C$ has weight $14$. By (9), the residual code outside $\operatorname{supp} x$ has parameters $[18, 10, \ge 5]_2$; appending an overall parity bit produces an even $[19, 10, \ge 6]_2$ code, contradicting Lemma 4.2. Hence no word of $C$ has weight $14$.

Next suppose $x \in C$ has weight $18$. Its residual code $B$ has parameters $[14, 10, \ge 3]_2$, and $B$ contains no word of weight $4$: otherwise (9) would give $w(y) + w(x + y) = 26$ with even weights $\ge 12$, forcing one of them to be $14$. Therefore the even-weight subcode of $B$ has length $14$, dimension at least $9$, and minimum distance at least $6$; shortening on one coordinate yields an even $[13, \ge 5, \ge 6]_2$ code, contradicting Lemma 4.1. If $x \in C$ had weight $22$, its residual code would be $[10, 10, \ge 1]_2 = \mathbb{F}_2^{10}$, which contains a word of weight $2$, again forcing $w(y) + w(x + y) = 26$ and a word of weight $14$.

Finally, if $w(x) \ge 26$, the kernel of projection onto the at most $6$ coordinates outside $\operatorname{supp} x$ has dimension at least $5$, so it contains a codeword $y \notin \{0, x\}$. By (9), $w(y) + w(x + y) = w(x) \le 32$, so both $w(y)$ and $w(x + y)$ lie in $[12, 20]$ and are therefore divisible by $4$, whence $4 \mid w(x)$.

**Step 2 (Exclusion of weights $28$ and $24$; `bad28`, `bad24`).** For any $x \in C$ of weight $m$, split each $y \in C$ into $a(y) = y|_{\operatorname{supp} x}$ and $b(y) = y|_{(\operatorname{supp} x)^c}$, and let $K = \ker b$. Since $C$ is doubly-even, (9) forces $w(b(y))$ to be even for all $y \in C$, so $\operatorname{rank} b \le (32 - m) - 1$ and $\dim K \ge 12 - (32 - m)$.

- If $m = 28$, then $\dim K \ge 8$ ($|K| \ge 256$). For $y \in K \setminus \{0, x\}$, $w(a(y)) + w(a(x + y)) = 28$ with both weights $\ge 12$ and divisible by $4$, so $w(a(y)) \in \{12, 16\}$ and $W_a(y)^2 = 16$. By (8), $28 |K| \le \sum_{y \in K} W_a(y)^2 \le 16 |K| + 2(28^2 - 16)$, contradicting $|K| \ge 256$ (margin $1{,}536$).
- If $m = 24$, then $\dim K \ge 4$, and every $y \in K \setminus \{0, x\}$ has $w(a(y)) = 12$ ($W_a(y) = 0$). By the balanced-code divisibility lemma, $|K| \mid 48$, so $|K| = 16$ ($\dim K = 4$). Hence $\operatorname{im} b$ has dimension $7$ and equals the entire even-weight subspace of $\mathbb{F}_2^8$. Fixing one outside coordinate $j_0$, choose $y_1, \dots, y_8 \in C$ with $b(y_i) = e_i + e_{j_0}$. For $i = j$, $\sum_{z \in K} W_a(y_i + y_j + z)^2 = 2 \cdot 24^2$; for $i \ne j$, $b(y_i + y_j + z) = e_i + e_j$ has weight $2$, so $w(a(y_i + y_j + z)) \in \{10, 14\}$ and $W_a^2 = 16$. Thus

$$\sum_{i=1}^8 \sum_{j=1}^8 \sum_{z \in K} W_a(y_i + y_j + z)^2 = 8 \cdot 2 \cdot 24^2 + 8 \cdot 7 \cdot 16^2 = 23{,}552.$$

On the other hand, expanding $W_a^2$ over coordinate pairs $(p, q)$ inside $\operatorname{supp} x$ writes the left-hand side as $\sum_{p, q} \bigl(\sum_{i=1}^8 \chi_{p,q}(y_i)\bigr)^2 \bigl(\sum_{z \in K} \chi_{p,q}(z)\bigr)$ where $\chi_{p,q}(u) = (-1)^{u_p + u_q}$; every term is nonnegative, and the $24$ diagonal terms $p = q$ alone contribute $24 \cdot 8^2 \cdot 16 = 24{,}576 > 23{,}552$ (margin $1{,}024$), a contradiction.

**Step 3 (Existence of $\mathbf{1}$; `allOne`).** Suppose $\mathbf{1} \notin C$. Then every nonzero word of $C$ has weight in $\{12, 16, 20\}$, so $W(x) \in \{8, 0, -8\}$ and $W(x)^3 - 64 W(x) = 0$ for all $x \in C \setminus \{0\}$. Hence

$$\sum_{x \in C} \bigl(W(x)^3 - 64 W(x)\bigr) = 32^3 - 64 \cdot 32 = 30{,}720.$$

Yet for any binary linear code of length $32$, expanding $W(x)^2 = 32 + 2 \sum_{p < q} (-1)^{x_p + x_q}$ shows that $\sum_{x \in C} W(x)^3$ and $64 \sum_{x \in C} W(x)$ are both divisible by $2 |C| = 4{,}096$ (`Mu2Rank11.cubed`), contradicting $30{,}720 \equiv 2{,}048 \pmod{4{,}096}$. Therefore $\mathbf{1} \in C$. $\square$

*Remark (Sharpness of $N_2(11, 11) = 31$).* The primitive binary BCH code $[31, 11, 11]_2$ (generator polynomial integer mask $1{,}451{,}733$, verified in `verify.py`) has parity extension $[32, 11, 12]_2$ with weight enumerator $1 + 496 z^{12} + 1054 z^{16} + 496 z^{20} + z^{32}$, confirming that length-$31$ codes satisfying the distance bound exist and that the three-axis obstruction in Section 5 is necessary to rule out $r = 31$.

---

## 5. Proof of $\mu_2(11) \ge 32$

**Theorem 4 (`Mu2Rank11.mu2_11_ge32`).** *For every field extension $E / \mathbb{F}_2$ of degree $11$, every $r \in \mathbb{N}$, all $\mathbb{F}_2$-linear maps $a, b : E \to \mathbb{F}_2^r$, and all $u_1, \dots, u_r \in E$ satisfying*

$$\sum_{i=1}^r (a(x)_i b(y)_i)\, u_i = xy \qquad \text{for all } x, y \in E,$$

*we have $r \ge 32$. Hence $\mu_2(11) \ge 32$.*

*Proof.* Assume for contradiction that $r \le 31$. Padding with $31 - r$ zero coordinates yields a length-$31$ trilinear trace decomposition $\sum_{i=1}^{31} A_i(x) B_i(y) C_i(z) = \operatorname{Tr}_{E/\mathbb{F}_2}(xyz)$. By Section 2.1, each of $A, B, C : E \to \mathbb{F}_2^{31}$ has minimum weight at least $11$ on nonzero inputs. Appending an overall parity bit to each axis produces an even binary $[32, 11, \ge 12]_2$ code. By Theorem 3, each parity-extended code is doubly-even and contains $\mathbf{1}_{32}$. Deleting the appended parity coordinate shows that each of $A, B, C$ contains $\mathbf{1}_{31}$ and has every codeword weight congruent to $0$ or $3 \pmod 4$ (`Mu2Rank11.codeDirect`). Since $31 = 3 \cdot 11 - 2$ and $31 \equiv 3 \pmod 4$, normalizing via Section 3.2 and applying Proposition 3.1 at $p = 11$, $a = 1$, $k_0 = 5$ gives $2^5 \equiv 1 \pmod{11}$, contradicting $32 \equiv 10 \pmod{11}$. $\square$

*Remark on $r = 32$.* In any hypothetical $32$-term decomposition of $\mathbb{F}_{2^{11}}$, the three axes cannot all be even-weight codes: if two axes (say $A$ and $B$) were even, Theorem 3 would place $\mathbf{1}_{32}$ in both, and substituting their preimages into the trilinear identity would force $C(z) \cdot \mathbf{1}_{32} = P(z)$ for a nonzero linear functional $P$, so $C$ must contain odd-weight words. Determining whether $\mu_2(11) = 32$ or $\mu_2(11) > 32$ remains open.

---

## 6. Explicit Tower Decompositions for Degrees 9 and 12 and Interpolation Cost Bounds

### 6.1 Flip-Free Tower Decompositions of Ranks 30 and 42

Let $K = \mathbb{F}_2[v]/(v^3 + v + 1) \cong \mathbb{F}_8$. Exhaustive integer checks in `verify.py` verify that $T^3 + T + v$ (checked over all $8$ elements of $K$) and $T^4 + T + 1$ (checked over all $8$ elements and all $64$ monic quadratics over $K$) are irreducible over $K$, yielding $L_9 = K[T]/(T^3 + T + v) \cong \mathbb{F}_{2^9}$ and $L_{12} = K[T]/(T^4 + T + 1) \cong \mathbb{F}_{2^{12}}$. Evaluating degree-$(d-1)$ polynomials over $K$ at $2d - 1$ distinct points of $K$ ($d \in \{3, 4\}$), multiplying at each point using the symmetric $6$-term $\mathbb{F}_8$ decomposition (input masks $(1, 2, 4, 3, 5, 6)$, outputs $(7, 5, 1, 2, 4, 3)$), and reducing the Lagrange interpolants modulo $T^d + T + c$ yields explicit symmetric binary bilinear decompositions of length $30$ for $\mathbb{F}_{2^9}$ and length $42$ for $\mathbb{F}_{2^{12}}$.

All $9^3 = 729$ binary basis equations for $\mathbb{F}_{2^9}$ and all $12^3 = 1{,}728$ binary basis equations for $\mathbb{F}_{2^{12}}$, together with strict distinctness of all $30$ (respectively $42$) masks on every axis, are kernel-checked in `Mu2Rank11.TowerCheck.nine` and `Mu2Rank11.TowerCheck.twelve` as well as in `verify.py`.

**Proposition 6.1 (Absence of elementary flips).** *Any composition of a $(2d - 1)$-term outer multiplication over $K$ ($d \ge 2$) with a $6$-term multiplication of $K$ over $\mathbb{F}_2$ has pairwise distinct nonzero vectors on each of its three binary axes, and therefore admits no elementary flip move.*

*Proof.* Every axis of a $(2d - 1)$-term multiplication of a degree-$d$ extension of $K$ is a $[2d - 1, d, d]_K$ MDS code, so any $d$ coordinates are linearly independent; for $d \ge 2$, projection onto any pair of distinct outer coordinates is surjective onto $K^2$, so pulling back nonzero $\mathbb{F}_2$-linear functionals from two distinct outer terms cannot produce equal binary forms. Within a single outer term, two repeated binary columns in a $6$-term $\mathbb{F}_8$ decomposition would allow shortening on both coordinates to obtain a $[4, \ge 2, \ge 3]_2$ code, contradicting the Griesmer bound $3 + 2 = 5 > 4$. $\square$

### 6.2 Exact Integer Interpolation Menu Bounds

In the algebraic-curve interpolation framework of Chudnovsky–Chudnovsky [4] and Shparlinski–Tsfasman–Vlăduţ [12] (with higher-degree and multiplicity evaluations as in Cenk–Özbudak [3]), exact integer dynamic programming (`verify.py`) over places of degrees $1\text{--}8$ on the rational function field and on binary elliptic curves of Frobenius traces $\tau \in \{-2, -1, 0, 1, 2\}$ (with simple-place costs $(1, 3, 6, 9, 13, 15, 21, 24)$ and multiplicity multipliers $1, 3, 5$ for orders $1, 2, 3$; degree targets $2n - 1$ for genus $0$ and $2n$ for genus $1$) yields the minimum achievable bilinear costs in Table 2.

| Function field menu | $n = 9$ | $n = 10$ | $n = 11$ | $n = 12$ |
|---|---:|---:|---:|---:|
| Genus $0$ ($\mathbb{P}^1$) | $30$ | $35$ | $39$ | $44$ |
| Genus $1$, $\tau = -2$ | $32$ | $37$ | $41$ | $46$ |
| Genus $1$, $\tau = -1$ | $31$ | $35$ | $40$ | $44$ |
| Genus $1$, $\tau = 0$ | $30$ | $34$ | $40$ | $45$ |
| Genus $1$, $\tau = 1$ | $31$ | $35$ | $39$ | $43$ |
| Genus $1$, $\tau = 2$ | $33$ | $38$ | $42$ | $47$ |

*Table 2.* Exact integer dynamic-programming minima over the specified genus-$0$ and genus-$1$ place menus. These values match or exceed the known upper bounds $(30, 33, 39, 42)$.

---

## 7. Formalization and Verification Summary

The declarations in Table 3 are formalized in Lean 4.37.1 with Mathlib v4.37.1 (tag `v4.37.1`, commit `58f6e1ab`) and depend only on `propext`, `Classical.choice` and `Quot.sound`; `verify.py` checks the finite computations in exact integer arithmetic.

| Result | Lean 4.37.1 declaration | Axioms | Hypotheses / Scope |
|---|---|---|---|
| Slice distance & reciprocal identity (1) | `Mu2Rank11.distance`, `basis_slice`, `reciprocal` | `propext`, `Classical.choice`, `Quot.sound` | Arbitrary finite field $L/k$ |
| Defect rank & frame bound (3) | `Mu2Rank11.Common.splitDefect`, `compress`, `fixedRank`, `frameBound` | `propext`, `Classical.choice`, `Quot.sound` | Lean hypothesis `HLX k L` (proved in Section 2.2) |
| General binary rank bound (5)–(6) | `Mu2Rank11.Units.half`, `gram`, `defect_bound` | `propext`, `Classical.choice`, `Quot.sound` | Three axes containing $\mathbf{1}$ |
| Divisible frame & orbit (7) | `Mu2Rank11.Frame.threshold`, `orbit` | `propext`, `Classical.choice`, `Quot.sound` | Divisible three-axis frames |
| Even $[32, 11, \ge 12]_2$ structure (Thm 3) | `Mu2Rank11.no13`, `no19`, `fourDiv`, `bad24`, `bad28`, `allOne`, `codeDirect` | `propext`, `Classical.choice`, `Quot.sound` | No hypotheses beyond even $[32, 11, \ge 12]_2$ |
| Degree-$11$ lower bound $\mu_2(11) \ge 32$ (Thm 4) | `Mu2Rank11.mu2_11_ge32` | `propext`, `Classical.choice`, `Quot.sound` | No hypotheses |
| Degrees $9$ and $12$ tower identities | `Mu2Rank11.TowerCheck.nine`, `twelve` | `propext`, `Classical.choice` | Basis equations & mask distinctness; irreducibility in `verify.py` |

*Table 3.* Lean 4.37.1 declarations, axiom dependencies, and scope.

The companion script `verify.py` checks the Walsh moment margins, the $\mathbb{F}_{2^{11}}$ Frobenius-orbit counts, all $1{,}456$ common-coordinate parameter tuples, the degree-$3$ Gram boundary decompositions, the degree-$9$ and degree-$12$ tower constructions and irreducibility proofs, the genus-$0$/$1$ interpolation menu table, and the primitive BCH $[31, 11, 11]_2$ sharpness witness.

---

## AI-Assistance Disclosure

This preprint has not been peer reviewed. Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.

---

## References

1. S. Ballet, J. Chaumine, J. Pieltant, M. Rambaud, H. Randriambololona, and R. Rolland, *On the tensor rank of multiplication in finite extensions of finite fields and related issues in algebraic geometry*, Russian Math. Surveys **76** (2021), no. 1, 29–89, doi:10.1070/RM9928, arXiv:1906.07456.
2. R. W. Brockett and D. Dobkin, *On the optimal evaluation of a set of bilinear forms*, Linear Algebra Appl. **19** (1978), no. 3, 207–235, doi:10.1016/0024-3795(78)90012-5.
3. M. Cenk and F. Özbudak, *On multiplication in finite fields*, J. Complexity **26** (2010), no. 2, 172–186, doi:10.1016/j.jco.2009.11.002.
4. D. V. Chudnovsky and G. V. Chudnovsky, *Algebraic complexities and algebraic curves over finite fields*, J. Complexity **4** (1988), no. 4, 285–316, doi:10.1016/0885-064X(88)90012-X.
5. G. Cotardo and F. Zullo, *Symmetric tensor decompositions over finite fields*, arXiv:2605.12295 (2026).
6. J.-G. Dumas, S. Lia, and J. Sheekey, *Computational explorations on semifields*, arXiv:2602.09577 (2026).
7. S. Eliahou and C. Lecouvey, *On linear versions of some addition theorems*, Linear Multilinear Algebra **57** (2009), no. 8, 759–775, doi:10.1080/03081080802018083, arXiv:0802.3523.
8. M. Grassl, *Bounds on the minimum distance of linear codes and quantum codes*, https://www.codetables.de (accessed 2026-12-30).
9. X.-D. Hou, K. H. Leung, and Q. Xiang, *A generalization of an addition theorem of Kneser*, J. Number Theory **97** (2002), no. 1, 1–9, doi:10.1006/jnth.2002.2793.
10. K. Khoruzhii, J. Moosbauer, and I. Wood, *Bilinear complexity of $\mathrm{GF}(2^7)$ multiplication is 21*, https://lemmata.iol.berlin/gf128-rank/ (2026).
11. P. L. Montgomery, *Five, six, and seven-term Karatsuba-like formulae*, IEEE Trans. Comput. **54** (2005), no. 3, 362–369, doi:10.1109/TC.2005.49.
12. I. Shparlinski, M. Tsfasman, and S. Vlăduţ, *Curves with many points and multiplication in finite fields*, in *Coding Theory and Algebraic Geometry* (Luminy, 1991), Lecture Notes in Math. **1518**, Springer, Berlin, 1992, pp. 145–169, doi:10.1007/BFb0087999.
