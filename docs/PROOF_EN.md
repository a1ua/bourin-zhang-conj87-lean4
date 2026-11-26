# Complete Mathematical Proof (English): Disproof and Sharp Characterization of Bourin–Zhang Conjecture 8.7

**English** | **[中文完整证明 (PROOF_ZH.md)](PROOF_ZH.md)**

This document presents the complete, self-contained mathematical proof of **Theorem 1** and **Theorem 2**, together with exact cross-references to the corresponding machine-verified **Lean 4** lemmas in [`BourinZhangConj87/`](../BourinZhangConj87/).

---

## 1. Background and Problem Statement

In *Matrix Triangle Inequalities: Past, Present, and Future* (*Reviews in Mathematical Physics* / `arXiv:2610.30538v1`, October 2026), Jean-Christophe Bourin and Teng Zhang introduced the **power-mean symmetric modulus** of a complex matrix $X \in \mathbb{M}_n(\mathbb{C})$ for $p > 0$:

$$
|X|_{p,\mathrm{sym}} := \left(\frac{|X|^p + |X^*|^p}{2}\right)^{1/p}
  = \left(\frac{(X^* X)^{p/2} + (X X^*)^{p/2}}{2}\right)^{1/p}.
$$

They posed **Conjecture 8.7**, conjecturing that for every $p \ge 1$ and every symmetric (unitarily invariant) norm $N$ on $\mathbb{M}_n(\mathbb{C})$, the functional $X \mapsto N(|X|_{p,\mathrm{sym}})$ is a weakly unitarily invariant norm (i.e., a norm invariant under unitary similarity $X \mapsto U^* X U$), as well as **Problem 8.6** asking about subadditivity for specific symmetric norms such as Schatten $q$-norms and the trace norm.

We completely refute Conjecture 8.7 for every $p \ne 2$ and establish the following sharp characterization and quantitative Schatten-norm failure theorem.

---

## 2. Main Theorems

### Theorem 1 (Sharp Characterization; Lean: [`theorem_1_characterization`](../BourinZhangConj87/Main.lean) / [`En.theorem1_characterization`](../BourinZhangConj87/En.lean))
Fix $n \ge 2$ and $p > 0$. The following three statements are equivalent:
1. $p = 2$;
2. For **every** symmetric (unitarily invariant) norm $N$ on $\mathbb{M}_n(\mathbb{C})$, $X \mapsto N(|X|_{p,\mathrm{sym}})$ is a weakly unitarily invariant norm;
3. The operator-norm functional $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$ satisfies the triangle inequality on $\mathbb{M}_n(\mathbb{C})$.

In particular, **Conjecture 8.7 fails for every $p \in [1, \infty) \setminus \{2\}$** ([`disproof_bourin_zhang_conjecture_8_7`](../BourinZhangConj87/Main.lean)).

### Theorem 2 (Quantitative Schatten $q$-Norm Failure; Lean: [`theorem_2_schatten_failure`](../BourinZhangConj87/Main.lean) / [`En.theorem2_schatten_failure`](../BourinZhangConj87/En.lean))
Fix $n \ge 2$, $1 \le q < \infty$, and $p > 2q$. Then the Schatten $q$-norm functional

$$
X \longmapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_q
$$

fails the triangle inequality on $\mathbb{M}_n(\mathbb{C})$. In particular, for $q = 1$, the trace-norm functional $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$ fails the triangle inequality for **every** $p > 2$ ([`corollary_trace_norm_failure`](../BourinZhangConj87/Main.lean)).

---

## 3. Proof of Theorem 1

The implication $(2) \implies (3)$ is immediate by taking $N = \|\cdot\|_\infty$ (`opSymmetricNorm n`). It remains to prove $(1) \implies (2)$ and $(3) \implies (1)$.

### 3.1 Positive Direction: $(1) \implies (2)$ ($p = 2$)
*Formalized in [`BourinZhangConj87/PositiveCaseTwo.lean`](../BourinZhangConj87/PositiveCaseTwo.lean).*

For $p = 2$, $|X|_{2,\mathrm{sym}} = \left(\frac{X^* X + X X^*}{2}\right)^{1/2}$. Nonnegativity, definiteness (`symModulus_two_eq_zero_iff`), complex homogeneity (`symModulus_two_smul`), and unitary similarity invariance (`symModulus_two_unitary_conj`) follow directly from functional calculus and $N$'s symmetry.

For the triangle inequality, define the $\mathbb{R}$-linear stacking map (`stackPhi`):

$$
\Phi : \mathbb{M}_n(\mathbb{C}) \longrightarrow \mathbb{M}_{2n \times n}(\mathbb{C}), \qquad
\Phi(X) := \frac{1}{\sqrt{2}} \begin{pmatrix} X \\ X^* \end{pmatrix}.
$$

Then $\Phi(X + Y) = \Phi(X) + \Phi(Y)$ and $\Phi(X)^* \Phi(X) = \frac{1}{2}(X^* X + X X^*) = |X|_{2,\mathrm{sym}}^2$ (`stackPhi_conjTranspose_mul_self`).

1. **Isometric polar factorization** (`exists_isometry_mul_eq`): Since $2n \ge n$ and $\Phi(X + Y)^* \Phi(X + Y) = |X + Y|_{2,\mathrm{sym}}^2$, there exists an isometry $W \in \mathbb{M}_{2n \times n}(\mathbb{C})$ with $W^* W = I_n$ such that $\Phi(X + Y) = W |X + Y|_{2,\mathrm{sym}}$. Left-multiplying by $W^*$ yields

   $$
   |X + Y|_{2,\mathrm{sym}} = W^* \Phi(X + Y) = W^* \Phi(X) + W^* \Phi(Y).
   $$

2. **Contraction factorization** (`exists_contraction_factor`): For any $Z \in \mathbb{M}_n(\mathbb{C})$, since $W^* W = I_n$ and $\Phi(Z)^* \Phi(Z) = |Z|_{2,\mathrm{sym}}^2$, the linear map sending $|Z|_{2,\mathrm{sym}} v \mapsto W^* \Phi(Z) v$ (and $0$ on $(\operatorname{ran} |Z|_{2,\mathrm{sym}})^\perp$) defines a contraction $K \in \mathbb{M}_n(\mathbb{C})$ with $\|K\|_\infty \le 1$ and $W^* \Phi(Z) = K |Z|_{2,\mathrm{sym}}$.

3. **Russo–Dye / Fan–Hoffman decomposition** (`contraction_eq_avg_unitaries`): Every contraction $K$ admits a polar factorization $K = U P$ ($U$ unitary, $0 \le P \le I_n$). Setting $Q = (I_n - P^2)^{1/2}$ (so $P Q = Q P$ and $P^2 + Q^2 = I_n$), the matrices $U_1 = U(P + i Q)$ and $U_2 = U(P - i Q)$ are unitary and satisfy $K = \frac{1}{2}(U_1 + U_2)$.

4. **Conclusion** (`symModulus_two_isWeaklyUnitarilyInvariantNorm`): For every symmetric norm $N$ and any $Z$,

   $$
   N(W^* \Phi(Z)) = N\left(\tfrac{1}{2} U_1 |Z|_{2,\mathrm{sym}} + \tfrac{1}{2} U_2 |Z|_{2,\mathrm{sym}}\right)
   \le \tfrac{1}{2} N(U_1 |Z|_{2,\mathrm{sym}}) + \tfrac{1}{2} N(U_2 |Z|_{2,\mathrm{sym}})
   = N(|Z|_{2,\mathrm{sym}}).
   $$

   Applying subadditivity of $N$ gives $N(|X + Y|_{2,\mathrm{sym}}) \le N(W^* \Phi(X)) + N(W^* \Phi(Y)) \le N(|X|_{2,\mathrm{sym}}) + N(|Y|_{2,\mathrm{sym}})$.

---

### 3.2 Reduction to $n = 2$
*Formalized in [`BourinZhangConj87/Basic.lean`](../BourinZhangConj87/Basic.lean) (`embed2`, `symModulusOpNorm_embed2`).*

The block embedding $A \mapsto A \oplus 0_{n-2}$ is a non-unital $*$-algebra homomorphism preserving `psdRpow` (for positive exponents), `symModulus`, and both operator norm and Schatten $q$-norms. Thus any $2 \times 2$ counterexample embeds directly into $\mathbb{M}_n(\mathbb{C})$ for every $n \ge 2$.

---

### 3.3 Failure for $0 < p < 2$
*Formalized in [`BourinZhangConj87/Theorem1BelowTwo.lean`](../BourinZhangConj87/Theorem1BelowTwo.lean).*

For $d \in (0, 1]$ and $b > 0$, consider

$$
M(d, b) := \begin{pmatrix} 1 & b \\ -b & d \end{pmatrix}.
$$

With the unitary reflection $D = \operatorname{diag}(1, -1)$, we have $M M^* = D (M^* M) D$, so $|M(d, b)|_{p,\mathrm{sym}}$ is diagonal (`symModulusOpNorm_matM_eq`). When $d = 1$, $M(1, b)$ is normal with singular values $\sqrt{1 + b^2}$, so $\bigl\||M(1, b)|_{p,\mathrm{sym}}\bigr\|_\infty = \sqrt{1 + b^2}$ (`symModulusOpNorm_matM_one`).

For $0 < d < 1$, quadratic Lagrange interpolation (`psdRpow_eq_lagrange`) expresses $\bigl\||M(d, b)|_{p,\mathrm{sym}}\bigr\|_\infty = g_p(d, u)$ where $u = b^2$. Differentiating at $u = 0$ (`hasDerivAt_gFun_zero`) gives

$$
g_p(d, 0) = 1, \qquad
\left.\frac{\partial}{\partial u} g_p(d, u)\right|_{u=0} = h_p(d) := \frac{1}{1 + d} - \frac{1 - d^p}{p (1 + d)^2}.
$$

Computing the derivatives of $h_p$ at $d = 1$ (`hasDerivAt_hFun`, `hasDerivAt_hDeriv_one`) yields

$$
h_p(1) = \frac{1}{2}, \qquad h_p'(1) = 0, \qquad h_p''(1) = \frac{p - 2}{4} < 0.
$$

Therefore, setting $G(t) := 2 h_p(1 - t) - \frac{1}{2} - h_p(1 - 2t)$, we have $G(0) = G'(0) = 0$ and $G''(0) = \frac{2 - p}{2} > 0$, so there exists $\varepsilon \in (0, 1/4)$ with $G(\varepsilon) > 0$ (`exists_eps_G_pos`). Then the function

$$
\Psi(u) := 2 g_p(1 - \varepsilon, u) - \sqrt{1 + u} - g_p(1 - 2\varepsilon, u)
$$

satisfies $\Psi(0) = 0$ and $\Psi'(0) = G(\varepsilon) > 0$, hence $\Psi(b^2) > 0$ for sufficiently small $b > 0$. Since $M(1, b) + M(1 - 2\varepsilon, b) = 2 M(1 - \varepsilon, b)$, we obtain

$$
\bigl\||M(1, b) + M(1 - 2\varepsilon, b)|_{p,\mathrm{sym}}\bigr\|_\infty
> \bigl\||M(1, b)|_{p,\mathrm{sym}}\bigr\|_\infty + \bigl\||M(1 - 2\varepsilon, b)|_{p,\mathrm{sym}}\bigr\|_\infty
$$

(`opNorm_triangle_fails_of_lt_two`).

---

### 3.4 Failure for $p > 2$
*Formalized in [`BourinZhangConj87/Theorem1AboveTwo.lean`](../BourinZhangConj87/Theorem1AboveTwo.lean).*

For $b \in (0, 1)$, $\theta \in (0, \pi/2)$, and $\varepsilon > 0$, set

$$
X(b) := \begin{pmatrix} 0 & 1 \\ b & 0 \end{pmatrix}, \qquad
Y(\varepsilon, \theta) := \varepsilon R(\theta) = \varepsilon \begin{pmatrix} \cos\theta & \sin\theta \\ -\sin\theta & \cos\theta \end{pmatrix}.
$$

Immediately $\bigl\||X(b)|_{p,\mathrm{sym}}\bigr\|_\infty = \left(\frac{1 + b^p}{2}\right)^{1/p}$ (`symModulusOpNorm_matAnti`) and $\bigl\||Y(\varepsilon, \theta)|_{p,\mathrm{sym}}\bigr\|_\infty = \varepsilon$ (`symModulusOpNorm_smul_matRot`).

For $Z(\varepsilon) = X(b) + \varepsilon R(\theta)$, equal diagonal entries imply $Z Z^* = J (Z^* Z) J$ where $J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. Using quadratic Lagrange interpolation and Hadamard diagonalization (`l2_opNorm_psdRpow_symm2`), we obtain the exact formula $\bigl\||Z(\varepsilon)|_{p,\mathrm{sym}}\bigr\|_\infty = z_p(b, \theta; \varepsilon)$ (`symModulusOpNorm_add_matRot`). Its right derivative at $\varepsilon = 0$ (`hasDerivAt_zNorm_zero`) is

$$
\left.\frac{\partial}{\partial \varepsilon} z_p(b, \theta; \varepsilon)\right|_{\varepsilon=0}
= \left(\frac{1 + b^p}{2}\right)^{\frac{1}{p} - 1}
  \left( A(p, b)\sin\theta + B(p, b)\cos\theta \right),
$$

where $A(p, b) := \frac{1 - b^{p-1}}{2}$ and $B(p, b) := \frac{1 - b^p}{p(1 - b)}$. Choosing the optimal angle $\theta = \arctan(A / B) \in (0, \pi/2)$ gives the maximal slope $S(p, b)$ satisfying

$$
S(p, b)^2 = \left(\frac{1 + b^p}{2}\right)^{\frac{2}{p} - 2} \bigl(A(p, b)^2 + B(p, b)^2\bigr).
$$

Setting $b = 1 - \delta$ and applying second- and third-order Taylor expansions via the Mean Value Theorem (`tendsto_sub_quad_div_sq`, `tendsto_div_t_sub_quad_div_sq`), we prove the exact limit (`exists_b_theta_slope_gt_one`):

$$
\lim_{\delta \to 0^+} \frac{S(p, 1 - \delta)^2 - 1}{\delta^2} = \frac{(p - 1)(p - 2)}{12} > 0 \qquad (p > 2).
$$

Hence $S(p, 1 - \delta) > 1$ for sufficiently small $\delta > 0$, and then for sufficiently small $\varepsilon > 0$,

$$
\bigl\||X(b) + \varepsilon R(\theta)|_{p,\mathrm{sym}}\bigr\|_\infty
> \bigl\||X(b)|_{p,\mathrm{sym}}\bigr\|_\infty + \varepsilon
= \bigl\||X(b)|_{p,\mathrm{sym}}\bigr\|_\infty + \bigl\||\varepsilon R(\theta)|_{p,\mathrm{sym}}\bigr\|_\infty
$$

(`opNorm_triangle_fails_of_gt_two`). This completes Theorem 1.

---

## 4. Proof of Theorem 2
*Formalized in [`BourinZhangConj87/Theorem2Schatten.lean`](../BourinZhangConj87/Theorem2Schatten.lean).*

Fix $1 \le q < \infty$ and $p > 2q$, and consider the rank-one pair

$$
A := \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad
B(t) := \begin{pmatrix} 0 & t \\ 0 & 0 \end{pmatrix} \qquad (t > 0).
$$

1. **Exact individual norms** (`symModulusSchattenNorm_matA`, `symModulusSchattenNorm_matB`):
   - $|A|_{p,\mathrm{sym}} = \operatorname{diag}(1, 0)$, so $\bigl\||A|_{p,\mathrm{sym}}\bigr\|_q = 1$.
   - $|B(t)|_{p,\mathrm{sym}} = 2^{-1/p} t I_2$, so $\bigl\||B(t)|_{p,\mathrm{sym}}\bigr\|_q = 2^{1/q - 1/p} t$.

2. **Exact spectrum of $|A + B(t)|_{p,\mathrm{sym}}$** (`symModulusSchattenNorm_matA_add_matB`):
   With $Z(t) = A + B(t)$ and $s = \sqrt{1 + t^2}$, both $Z^* Z$ and $Z Z^*$ have rank $1$ with single nonzero eigenvalue $1 + t^2$. Explicit characteristic polynomial computation yields the two eigenvalues of $|Z(t)|_{p,\mathrm{sym}}$:

   $$
   \lambda_\pm(t) = (1 + t^2)^{1/2} \left(\frac{1 \pm s^{-1}}{2}\right)^{1/p}.
   $$

   Notice that $\lambda_+(t) \ge 1$ for $t \in (0, 1)$, while

   $$
   \frac{1 - s^{-1}}{2} = \frac{t^2}{2 s (s + 1)} \ge \frac{t^2}{6} \qquad (0 < t \le 1),
   $$

   giving $\lambda_-(t)^q \ge 6^{-q/p} t^{2q/p}$.

3. **Non-asymptotic concavity bound** (`one_add_rpow_ge_linear`):
   By concavity of $u \mapsto u^{1/q}$ on $[0, \infty)$ for $q \ge 1$ and the elementary inequality $2^{1/q} \ge 1 + \frac{1}{2q}$ (since $(1 + \frac{1}{2q})^q \le e^{1/2} < 2$), we have

   $$
   (1 + x)^{1/q} \ge 1 + \frac{x}{2q} \qquad \forall x \in [0, 1].
   $$

4. **Conclusion** (`schattenNorm_triangle_fails_of_gt_two_mul`):
   For $t \in (0, 1)$, setting $x := 6^{-q/p} t^{2q/p} \in (0, 1]$, we obtain

   $$
   \bigl\||A + B(t)|_{p,\mathrm{sym}}\bigr\|_q
   = \bigl(\lambda_+(t)^q + \lambda_-(t)^q\bigr)^{1/q}
   > (1 + x)^{1/q}
   \ge 1 + \frac{6^{-q/p}}{2q} t^{2q/p}.
   $$

   Since $p > 2q$, the exponent $2q/p$ is strictly less than $1$. Choosing $t > 0$ small enough that $t^{1 - 2q/p} < \frac{6^{-q/p}}{2q \cdot 2^{1/q - 1/p}}$ yields

   $$
   \bigl\||A + B(t)|_{p,\mathrm{sym}}\bigr\|_q > 1 + 2^{1/q - 1/p} t
   = \bigl\||A|_{p,\mathrm{sym}}\bigr\|_q + \bigl\||B(t)|_{p,\mathrm{sym}}\bigr\|_q.
   $$

   Setting $q = 1$ gives the trace-norm failure for all $p > 2$ (`traceNorm_triangle_fails_of_gt_two`). $\square$
