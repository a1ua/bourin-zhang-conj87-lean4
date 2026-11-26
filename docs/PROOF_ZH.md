# 完整数学证明（中文）：Bourin–Zhang 猜想 8.7 的完全反证与精确刻画

**[English Complete Proof (PROOF_EN.md)](PROOF_EN.md)** | **中文完整证明**

本文档给出 **定理 1** 与 **定理 2** 的完整、自包含的中文数学证明，并在每一步标注与 [`BourinZhangConj87/`](../BourinZhangConj87/) 中机器验证的 **Lean 4** 引理和定理的一一对应关系。

---

## 1. 问题背景

在 Jean-Christophe Bourin 与 Teng Zhang 的论文 *Matrix Triangle Inequalities: Past, Present, and Future*（*Reviews in Mathematical Physics* / `arXiv:2610.30538v1`，2026 年 10 月）中，作者对复矩阵 $X \in \mathbb{M}_n(\mathbb{C})$ 与指数 $p > 0$ 定义了**幂平均对称模**（power-mean symmetric modulus）：

$$
|X|_{p,\mathrm{sym}} := \left(\frac{|X|^p + |X^*|^p}{2}\right)^{1/p}
  = \left(\frac{(X^* X)^{p/2} + (X X^*)^{p/2}}{2}\right)^{1/p}.
$$

文中提出 **Conjecture 8.7**，猜想对一切 $p \ge 1$ 及 $\mathbb{M}_n(\mathbb{C})$ 上一切对称（双边酉不变）范数 $N$，泛函 $X \mapsto N(|X|_{p,\mathrm{sym}})$ 都是弱酉不变范数（即在酉相似 $X \mapsto U^* X U$ 下不变的范数）；同时在 **Problem 8.6** 中询问诸如 Schatten $q$-范数与迹范数等具体对称范数何时满足次可加性。

本文彻底否证了 $p \ne 2$ 情形下的 Conjecture 8.7，并建立如下精确刻画与定量失效定理。

---

## 2. 主要定理

### 定理 1（精确刻画；Lean：[`theorem_1_characterization`](../BourinZhangConj87/Main.lean) / [`Zh.«定理1_精确刻画»`](../BourinZhangConj87/Zh.lean)）
固定维数 $n \ge 2$ 与指数 $p > 0$，以下三条命题两两等价：
1. $p = 2$；
2. 对 $\mathbb{M}_n(\mathbb{C})$ 上**任意**对称（双边酉不变）范数 $N$，泛函 $X \mapsto N(|X|_{p,\mathrm{sym}})$ 均为弱酉不变范数；
3. 算子范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$ 在 $\mathbb{M}_n(\mathbb{C})$ 上满足三角不等式。

特别地，**Bourin–Zhang Conjecture 8.7 对一切 $p \in [1, \infty) \setminus \{2\}$ 均不成立**（[`disproof_bourin_zhang_conjecture_8_7`](../BourinZhangConj87/Main.lean) / [`Zh.«反证_BourinZhang猜想8_7»`](../BourinZhangConj87/Zh.lean)）。

### 定理 2（Schatten $q$-范数的定量失效范围；Lean：[`theorem_2_schatten_failure`](../BourinZhangConj87/Main.lean) / [`Zh.«定理2_Schatten范数失效»`](../BourinZhangConj87/Zh.lean)）
固定维数 $n \ge 2$、$1 \le q < \infty$ 与 $p > 2q$，则 Schatten $q$-范数泛函

$$
X \longmapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_q
$$

在 $\mathbb{M}_n(\mathbb{C})$ 上不满足三角不等式。特别地，取 $q = 1$ 得：迹范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$ 对**一切** $p > 2$ 均不满足三角不等式（[`corollary_trace_norm_failure`](../BourinZhangConj87/Main.lean) / [`Zh.«推论_迹范数失效»`](../BourinZhangConj87/Zh.lean)）。

---

## 3. 定理 1 的证明

$(2) \implies (3)$ 直接取算子范数 $N = \|\cdot\|_\infty$（`opSymmetricNorm n`）即得。下面分步证明 $(1) \implies (2)$ 与 $(3) \implies (1)$。

### 3.1 正面方向：$(1) \implies (2)$（$p = 2$）
*形式化文件：[`BourinZhangConj87/PositiveCaseTwo.lean`](../BourinZhangConj87/PositiveCaseTwo.lean)。*

当 $p = 2$ 时，$|X|_{2,\mathrm{sym}} = \left(\frac{X^* X + X X^*}{2}\right)^{1/2}$。非负性、正定性（`symModulus_two_eq_zero_iff`）、复齐次性（`symModulus_two_smul`）与酉相似不变性（`symModulus_two_unitary_conj`）直接由连续泛函演算与 $N$ 的对称性推出。

为证三角不等式，定义实线性堆叠映射（`stackPhi`）：

$$
\Phi : \mathbb{M}_n(\mathbb{C}) \longrightarrow \mathbb{M}_{2n \times n}(\mathbb{C}), \qquad
\Phi(X) := \frac{1}{\sqrt{2}} \begin{pmatrix} X \\ X^* \end{pmatrix}.
$$

显然 $\Phi(X + Y) = \Phi(X) + \Phi(Y)$，且 $\Phi(X)^* \Phi(X) = \frac{1}{2}(X^* X + X X^*) = |X|_{2,\mathrm{sym}}^2$（`stackPhi_conjTranspose_mul_self`）。

1. **等距极分解**（`exists_isometry_mul_eq`）：因 $2n \ge n$ 且 $\Phi(X + Y)^* \Phi(X + Y) = |X + Y|_{2,\mathrm{sym}}^2$，存在等距矩阵 $W \in \mathbb{M}_{2n \times n}(\mathbb{C})$（$W^* W = I_n$）使 $\Phi(X + Y) = W |X + Y|_{2,\mathrm{sym}}$。左乘 $W^*$ 得

   $$
   |X + Y|_{2,\mathrm{sym}} = W^* \Phi(X + Y) = W^* \Phi(X) + W^* \Phi(Y).
   $$

2. **压缩因子分解**（`exists_contraction_factor`）：对任意 $Z \in \mathbb{M}_n(\mathbb{C})$，由 $W^* W = I_n$ 与 $\Phi(Z)^* \Phi(Z) = |Z|_{2,\mathrm{sym}}^2$，在 $|Z|_{2,\mathrm{sym}}$ 的像空间上定义 $|Z|_{2,\mathrm{sym}} v \mapsto W^* \Phi(Z) v$（在正交补上取 $0$），即得压缩矩阵 $K \in \mathbb{M}_n(\mathbb{C})$ 满足 $\|K\|_\infty \le 1$ 且 $W^* \Phi(Z) = K |Z|_{2,\mathrm{sym}}$。

3. **Russo–Dye / Fan–Hoffman 双酉中点分解**（`contraction_eq_avg_unitaries`）：对任意压缩矩阵 $K$ 作极分解 $K = U P$（$U$ 为酉阵，$0 \le P \le I_n$），令 $Q = (I_n - P^2)^{1/2}$（则 $P Q = Q P$ 且 $P^2 + Q^2 = I_n$），于是 $U_1 = U(P + i Q)$ 与 $U_2 = U(P - i Q)$ 均为酉阵且 $K = \frac{1}{2}(U_1 + U_2)$。

4. **结论**（`symModulus_two_isWeaklyUnitarilyInvariantNorm`）：对任意对称范数 $N$ 与任意 $Z$，

   $$
   N(W^* \Phi(Z)) = N\left(\tfrac{1}{2} U_1 |Z|_{2,\mathrm{sym}} + \tfrac{1}{2} U_2 |Z|_{2,\mathrm{sym}}\right)
   \le \tfrac{1}{2} N(U_1 |Z|_{2,\mathrm{sym}}) + \tfrac{1}{2} N(U_2 |Z|_{2,\mathrm{sym}})
   = N(|Z|_{2,\mathrm{sym}}).
   $$

   结合 $N$ 的三角不等式即得 $N(|X + Y|_{2,\mathrm{sym}}) \le N(W^* \Phi(X)) + N(W^* \Phi(Y)) \le N(|X|_{2,\mathrm{sym}}) + N(|Y|_{2,\mathrm{sym}})$。

---

### 3.2 归约至 $n = 2$
*形式化文件：[`BourinZhangConj87/Basic.lean`](../BourinZhangConj87/Basic.lean)（`embed2`、`symModulusOpNorm_embed2`）。*

块嵌入 $A \mapsto A \oplus 0_{n-2}$ 是非含幺 $*$-代数同态，保持正幂 `psdRpow`、对称模 `symModulus`，并保持算子范数与 Schatten $q$-范数。因此任意 $2 \times 2$ 反例均可直接嵌入到一切 $n \ge 2$ 的 $\mathbb{M}_n(\mathbb{C})$ 中。

---

### 3.3 情形 A：$0 < p < 2$ 时算子范数三角不等式失效
*形式化文件：[`BourinZhangConj87/Theorem1BelowTwo.lean`](../BourinZhangConj87/Theorem1BelowTwo.lean)。*

对 $d \in (0, 1]$ 与 $b > 0$，考察矩阵族

$$
M(d, b) := \begin{pmatrix} 1 & b \\ -b & d \end{pmatrix}.
$$

取对角反射酉矩阵 $D = \operatorname{diag}(1, -1)$，有 $M M^* = D (M^* M) D$，故 $|M(d, b)|_{p,\mathrm{sym}}$ 恒为对角阵（`symModulusOpNorm_matM_eq`）。当 $d = 1$ 时，$M(1, b)$ 为正规阵，奇异值均为 $\sqrt{1 + b^2}$，故 $\bigl\||M(1, b)|_{p,\mathrm{sym}}\bigr\|_\infty = \sqrt{1 + b^2}$（`symModulusOpNorm_matM_one`）。

对 $0 < d < 1$，利用二次 Lagrange 插值公式（`psdRpow_eq_lagrange`），可将 $\bigl\||M(d, b)|_{p,\mathrm{sym}}\bigr\|_\infty$ 精确写为 $g_p(d, u)$（其中 $u = b^2$）。在 $u = 0$ 处求导（`hasDerivAt_gFun_zero`）得

$$
g_p(d, 0) = 1, \qquad
\left.\frac{\partial}{\partial u} g_p(d, u)\right|_{u=0} = h_p(d) := \frac{1}{1 + d} - \frac{1 - d^p}{p (1 + d)^2}.
$$

计算 $h_p$ 在 $d = 1$ 处的各阶导数（`hasDerivAt_hFun`、`hasDerivAt_hDeriv_one`）：

$$
h_p(1) = \frac{1}{2}, \qquad h_p'(1) = 0, \qquad h_p''(1) = \frac{p - 2}{4} < 0.
$$

于是令 $G(t) := 2 h_p(1 - t) - \frac{1}{2} - h_p(1 - 2t)$，有 $G(0) = G'(0) = 0$ 且 $G''(0) = \frac{2 - p}{2} > 0$，故存在 $\varepsilon \in (0, 1/4)$ 使 $G(\varepsilon) > 0$（`exists_eps_G_pos`）。此时函数

$$
\Psi(u) := 2 g_p(1 - \varepsilon, u) - \sqrt{1 + u} - g_p(1 - 2\varepsilon, u)
$$

满足 $\Psi(0) = 0$ 与 $\Psi'(0) = G(\varepsilon) > 0$，因而对充分小的 $b > 0$ 有 $\Psi(b^2) > 0$。由于 $M(1, b) + M(1 - 2\varepsilon, b) = 2 M(1 - \varepsilon, b)$，立得

$$
\bigl\||M(1, b) + M(1 - 2\varepsilon, b)|_{p,\mathrm{sym}}\bigr\|_\infty
> \bigl\||M(1, b)|_{p,\mathrm{sym}}\bigr\|_\infty + \bigl\||M(1 - 2\varepsilon, b)|_{p,\mathrm{sym}}\bigr\|_\infty
$$

（`opNorm_triangle_fails_of_lt_two`）。

---

### 3.4 情形 B：$p > 2$ 时算子范数三角不等式失效
*形式化文件：[`BourinZhangConj87/Theorem1AboveTwo.lean`](../BourinZhangConj87/Theorem1AboveTwo.lean)。*

对 $b \in (0, 1)$、$\theta \in (0, \pi/2)$ 与 $\varepsilon > 0$，取反对角矩阵与旋转微扰：

$$
X(b) := \begin{pmatrix} 0 & 1 \\ b & 0 \end{pmatrix}, \qquad
Y(\varepsilon, \theta) := \varepsilon R(\theta) = \varepsilon \begin{pmatrix} \cos\theta & \sin\theta \\ -\sin\theta & \cos\theta \end{pmatrix}.
$$

直接计算得 $\bigl\||X(b)|_{p,\mathrm{sym}}\bigr\|_\infty = \left(\frac{1 + b^p}{2}\right)^{1/p}$（`symModulusOpNorm_matAnti`）及 $\bigl\||Y(\varepsilon, \theta)|_{p,\mathrm{sym}}\bigr\|_\infty = \varepsilon$（`symModulusOpNorm_smul_matRot`）。

对 $Z(\varepsilon) = X(b) + \varepsilon R(\theta)$，因其两对角元相等，故有 $Z Z^* = J (Z^* Z) J$（其中 $J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$）。结合二次 Lagrange 插值与 Hadamard 对角化（`l2_opNorm_psdRpow_symm2`），得到精确公式 $\bigl\||Z(\varepsilon)|_{p,\mathrm{sym}}\bigr\|_\infty = z_p(b, \theta; \varepsilon)$（`symModulusOpNorm_add_matRot`）。在 $\varepsilon = 0$ 处求导（`hasDerivAt_zNorm_zero`）得

$$
\left.\frac{\partial}{\partial \varepsilon} z_p(b, \theta; \varepsilon)\right|_{\varepsilon=0}
= \left(\frac{1 + b^p}{2}\right)^{\frac{1}{p} - 1}
  \left( A(p, b)\sin\theta + B(p, b)\cos\theta \right),
$$

其中 $A(p, b) := \frac{1 - b^{p-1}}{2}$，$B(p, b) := \frac{1 - b^p}{p(1 - b)}$。选取最优转角 $\theta = \arctan(A / B) \in (0, \pi/2)$，最大右导数 $S(p, b)$ 满足

$$
S(p, b)^2 = \left(\frac{1 + b^p}{2}\right)^{\frac{2}{p} - 2} \bigl(A(p, b)^2 + B(p, b)^2\bigr).
$$

令 $b = 1 - \delta$，由中值定理建立的二阶与三阶 Taylor 余项引理（`tendsto_sub_quad_div_sq`、`tendsto_div_t_sub_quad_div_sq`），严格证得精确极限（`exists_b_theta_slope_gt_one`）：

$$
\lim_{\delta \to 0^+} \frac{S(p, 1 - \delta)^2 - 1}{\delta^2} = \frac{(p - 1)(p - 2)}{12} > 0 \qquad (p > 2).
$$

因此对充分小的 $\delta > 0$ 有 $S(p, 1 - \delta) > 1$，进而取充分小的 $\varepsilon > 0$ 即得

$$
\bigl\||X(b) + \varepsilon R(\theta)|_{p,\mathrm{sym}}\bigr\|_\infty
> \bigl\||X(b)|_{p,\mathrm{sym}}\bigr\|_\infty + \varepsilon
= \bigl\||X(b)|_{p,\mathrm{sym}}\bigr\|_\infty + \bigl\||\varepsilon R(\theta)|_{p,\mathrm{sym}}\bigr\|_\infty
$$

（`opNorm_triangle_fails_of_gt_two`）。至此定理 1 证毕。

---

## 4. 定理 2 的证明
*形式化文件：[`BourinZhangConj87/Theorem2Schatten.lean`](../BourinZhangConj87/Theorem2Schatten.lean)。*

固定 $1 \le q < \infty$ 与 $p > 2q$，构造秩一反例对：

$$
A := \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad
B(t) := \begin{pmatrix} 0 & t \\ 0 & 0 \end{pmatrix} \qquad (t > 0).
$$

1. **单个矩阵的精确范数**（`symModulusSchattenNorm_matA`、`symModulusSchattenNorm_matB`）：
   - $|A|_{p,\mathrm{sym}} = \operatorname{diag}(1, 0)$，故 $\bigl\||A|_{p,\mathrm{sym}}\bigr\|_q = 1$；
   - $|B(t)|_{p,\mathrm{sym}} = 2^{-1/p} t I_2$，故 $\bigl\||B(t)|_{p,\mathrm{sym}}\bigr\|_q = 2^{1/q - 1/p} t$。

2. **$|A + B(t)|_{p,\mathrm{sym}}$ 的精确特征值**（`symModulusSchattenNorm_matA_add_matB`）：
   记 $Z(t) = A + B(t)$ 及 $s = \sqrt{1 + t^2}$，则 $Z^* Z$ 与 $Z Z^*$ 均为秩一正半定阵，唯一非零特征值为 $1 + t^2$。经特征多项式显式计算，$|Z(t)|_{p,\mathrm{sym}}$ 的两个特征值为

   $$
   \lambda_\pm(t) = (1 + t^2)^{1/2} \left(\frac{1 \pm s^{-1}}{2}\right)^{1/p}.
   $$

   对 $t \in (0, 1)$，易见 $\lambda_+(t) \ge 1$，且

   $$
   \frac{1 - s^{-1}}{2} = \frac{t^2}{2 s (s + 1)} \ge \frac{t^2}{6} \qquad (0 < t \le 1),
   $$

   从而 $\lambda_-(t)^q \ge 6^{-q/p} t^{2q/p}$。

3. **初等非渐近凹性下界**（`one_add_rpow_ge_linear`）：
   由 $u \mapsto u^{1/q}$ 在 $[0, \infty)$ 上的凹性（$q \ge 1$）与不等式 $2^{1/q} \ge 1 + \frac{1}{2q}$（因 $(1 + \frac{1}{2q})^q \le e^{1/2} < 2$），有

   $$
   (1 + x)^{1/q} \ge 1 + \frac{x}{2q} \qquad \forall x \in [0, 1].
   $$

4. **完成证明**（`schattenNorm_triangle_fails_of_gt_two_mul`）：
   对 $t \in (0, 1)$，取 $x := 6^{-q/p} t^{2q/p} \in (0, 1]$，得

   $$
   \bigl\||A + B(t)|_{p,\mathrm{sym}}\bigr\|_q
   = \bigl(\lambda_+(t)^q + \lambda_-(t)^q\bigr)^{1/q}
   > (1 + x)^{1/q}
   \ge 1 + \frac{6^{-q/p}}{2q} t^{2q/p}.
   $$

   因 $p > 2q$，指数 $2q/p < 1$。取足够小的 $t > 0$ 使 $t^{1 - 2q/p} < \frac{6^{-q/p}}{2q \cdot 2^{1/q - 1/p}}$，立得

   $$
   \bigl\||A + B(t)|_{p,\mathrm{sym}}\bigr\|_q > 1 + 2^{1/q - 1/p} t
   = \bigl\||A|_{p,\mathrm{sym}}\bigr\|_q + \bigl\||B(t)|_{p,\mathrm{sym}}\bigr\|_q.
   $$

   令 $q = 1$ 即得迹范数对一切 $p > 2$ 失效（`traceNorm_triangle_fails_of_gt_two`）。$\square$
