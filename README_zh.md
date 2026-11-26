# Bourin–Zhang 猜想 8.7 的完全反证与精确刻画（Lean 4 形式化证明）

**[English (README.md)](README.md)** | **中文说明** | **[完整数学证明 (ZH)](docs/PROOF_ZH.md)** | **[Complete Proof (EN)](docs/PROOF_EN.md)**

本项目基于 **Lean 4**（`leanprover/lean4:v4.36.0`）与 **Mathlib4**，给出 **定理 1** 与 **定理 2** 的完整、自包含、零 `sorry` 机器验证形式化证明，彻底反证并精确刻画了以下论文中的 **Conjecture 8.7**（并对 **Problem 8.6** 给出直接推进）：

> Jean-Christophe Bourin & Teng Zhang, *Matrix Triangle Inequalities: Past, Present, and Future*, Reviews in Mathematical Physics / `arXiv:2610.30538v1`（2026 年 10 月）。

所有顶层定理均通过 `lake build` 完整编译，且 `#print axioms` 审计仅依赖 Lean 4 的三个标准基础公理（`propext`、`Classical.choice`、`Quot.sound`）。

---

## 形式化的数学定理

对 $X \in \mathbb{M}_n(\mathbb{C})$ 与指数 $p > 0$，定义**幂平均对称模**（power-mean symmetric modulus）：

$$
|X|_{p,\mathrm{sym}} := \left(\frac{|X|^p + |X^*|^p}{2}\right)^{1/p}
  = \left(\frac{(X^* X)^{p/2} + (X X^*)^{p/2}}{2}\right)^{1/p}.
$$

Bourin 与 Zhang 在 Conjecture 8.7 中猜想：对所有 $p \ge 1$ 与 $\mathbb{M}_n(\mathbb{C})$ 上任意对称（双边酉不变）范数 $N$，泛函 $X \mapsto N(|X|_{p,\mathrm{sym}})$ 都是弱酉不变范数。我们证明该猜想对**一切** $p \ne 2$ 均不成立：

### 定理 1（`BourinZhangConj87.theorem_1_characterization`）
对任意固定维数 $n \ge 2$ 与指数 $p > 0$，以下三条命题两两等价：
1. $p = 2$；
2. 对 $\mathbb{M}_n(\mathbb{C})$ 上**任意**对称（双边酉不变）范数 $N$，泛函 $X \mapsto N(|X|_{p,\mathrm{sym}})$ 为弱酉不变范数；
3. 算子范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$ 在 $\mathbb{M}_n(\mathbb{C})$ 上满足三角不等式。

特别地（**`BourinZhangConj87.disproof_bourin_zhang_conjecture_8_7`**），Conjecture 8.7 对一切 $p \in [1, \infty) \setminus \{2\}$ 均不成立，且在最基本的算子范数 $N = \|\cdot\|_\infty$ 处即已失效。

### 定理 2（`BourinZhangConj87.theorem_2_schatten_failure`）
对任意固定维数 $n \ge 2$、$1 \le q < \infty$ 与 $p > 2q$，Schatten $q$-范数泛函

$$
X \longmapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_q
$$

在 $\mathbb{M}_n(\mathbb{C})$ 上不满足三角不等式。

特别地（**`BourinZhangConj87.corollary_trace_norm_failure`**），取 $q = 1$ 得：迹范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$ 对一切 $p > 2$ 均不满足三角不等式。

---

## 仓库结构

| 文件 | 说明 |
| :--- | :--- |
| [`BourinZhangConj87/Basic.lean`](BourinZhangConj87/Basic.lean) | 基础定义（`psdRpow`、`symModulus`、`symModulusOpNorm`、`symModulusSchattenNorm`、`SymmetricNorm`、`IsWeaklyUnitarilyInvariantNorm`）、基于 `cfc` 的 $2 \times 2$ 二次 Lagrange 插值公式、等对角对称矩阵的 Hadamard 范数公式，以及块嵌入 $\mathbb{M}_2(\mathbb{C}) \hookrightarrow \mathbb{M}_n(\mathbb{C})$。 |
| [`BourinZhangConj87/PositiveCaseTwo.lean`](BourinZhangConj87/PositiveCaseTwo.lean) | 定理 1 正面方向（$p = 2$）：构造堆叠映射 $\Phi(X) = \frac{1}{\sqrt{2}}\binom{X}{X^*}$，经等距极分解、压缩因子分解与 Russo–Dye / Fan–Hoffman 压缩矩阵双酉中点分解，自包含地证明对一切对称范数 $N$，$X \mapsto N(|X|_{2,\mathrm{sym}})$ 均为弱酉不变范数。 |
| [`BourinZhangConj87/Theorem1BelowTwo.lean`](BourinZhangConj87/Theorem1BelowTwo.lean) | 定理 1 情形 A（$0 < p < 2$）：构造反例族 $M(d, b) = \begin{pmatrix} 1 & b \\ -b & d \end{pmatrix}$，通过二阶右导数分析证明算子范数三角不等式对所有 $0 < p < 2$ 失效。 |
| [`BourinZhangConj87/Theorem1AboveTwo.lean`](BourinZhangConj87/Theorem1AboveTwo.lean) | 定理 1 情形 B（$p > 2$）：取反对角矩阵 $X = \begin{pmatrix} 0 & 1 \\ b & 0 \end{pmatrix}$ 与旋转微扰 $Y = \varepsilon R(\theta)$，严格证明精确渐近式 $S(p, 1-\delta)^2 = 1 + \frac{(p-1)(p-2)}{12}\delta^2 + o(\delta^2)$（$\delta \to 0^+$），推出算子范数三角不等式对所有 $p > 2$ 失效。 |
| [`BourinZhangConj87/Theorem2Schatten.lean`](BourinZhangConj87/Theorem2Schatten.lean) | 定理 2（$p > 2q \ge 2$）：构造秩一反例对 $A = E_{11}$、$B(t) = t E_{12}$，精确计算 $|A + B(t)|_{p,\mathrm{sym}}$ 的特征值并结合初等凹性下界 $(1 + x)^{1/q} \ge 1 + \frac{x}{2q}$ 证毕。 |
| [`BourinZhangConj87/Main.lean`](BourinZhangConj87/Main.lean) | 中英双语顶层主定理汇总导出（`theorem_1_characterization`、`disproof_bourin_zhang_conjecture_8_7`、`theorem_2_schatten_failure`、`corollary_trace_norm_failure`）。 |
| [`BourinZhangConj87/Zh.lean`](BourinZhangConj87/Zh.lean) | **中文专用** Lean 4 接口（`BourinZhangConj87.Zh.«定理1_精确刻画»`、`«反证_BourinZhang猜想8_7»`、`«定理2_Schatten范数失效»`、`«推论_迹范数失效»`）。 |
| [`BourinZhangConj87/En.lean`](BourinZhangConj87/En.lean) | **英文专用** Lean 4 接口（`BourinZhangConj87.En.theorem1_characterization`、`disproof_conjecture_8_7`、`theorem2_schatten_failure`、`corollary_trace_norm_failure`）。 |
| [`docs/PROOF_ZH.md`](docs/PROOF_ZH.md) | 定理 1 与定理 2 的完整独立**中文数学证明**（含与 Lean 4 引理的一一对应索引）。 |
| [`docs/PROOF_EN.md`](docs/PROOF_EN.md) | 定理 1 与定理 2 的完整独立**英文数学证明**（含与 Lean 4 引理的一一对应索引）。 |

---

## 本地构建与公理审计

环境要求：[elan](https://github.com/leanprover/elan)（Lean 4 工具链 `leanprover/lean4:v4.36.0`）。

```bash
# 拉取预编译 Mathlib4 缓存
lake exe cache get

# 完整构建并验证所有模块
lake build
```

### 公理依赖审计

运行以下命令可确认全部主定理不含 `sorry` 且仅依赖标准公理：

```bash
lake env lean --stdin <<'EOF'
import BourinZhangConj87
#print axioms BourinZhangConj87.theorem_1_characterization
#print axioms BourinZhangConj87.disproof_bourin_zhang_conjecture_8_7
#print axioms BourinZhangConj87.theorem_2_schatten_failure
#print axioms BourinZhangConj87.corollary_trace_norm_failure
EOF
```

预期输出：

```text
'BourinZhangConj87.theorem_1_characterization' depends on axioms: [propext, Classical.choice, Quot.sound]
'BourinZhangConj87.disproof_bourin_zhang_conjecture_8_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'BourinZhangConj87.theorem_2_schatten_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'BourinZhangConj87.corollary_trace_norm_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 开源协议

本项目采用 MIT 协议，详见 [`LICENSE`](LICENSE)。
