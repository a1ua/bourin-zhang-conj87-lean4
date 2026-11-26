import BourinZhangConj87.Main

/-!
# 中文接口：Bourin–Zhang 猜想 8.7 的完全反证与精确刻画

本文件为 `BourinZhangConj87` 提供纯中文文档与中文命名的 Lean 4 顶层导出接口，
对应论文：

* J.-C. Bourin & T. Zhang, *Matrix Triangle Inequalities: Past, Present, and Future*,
  Reviews in Mathematical Physics / `arXiv:2610.30538v1`（2026 年 10 月）

中的 **Conjecture 8.7**（完全反证与精确刻画）及 **Problem 8.6**（Schatten $q$-范数的定量推进）。

## 导出的核心中文定理
1. `BourinZhangConj87.Zh.«定理1_精确刻画»`：
   对任意固定维数 $n \ge 2$ 与 $p > 0$，下列三条命题两两等价：
   - $p = 2$；
   - 对 $\mathbb{M}_n(\mathbb{C})$ 上任意对称（双边酉不变）范数 $N$，$X \mapsto N(|X|_{p,\mathrm{sym}})$ 均为弱酉不变范数；
   - 算子范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$ 满足三角不等式。
2. `BourinZhangConj87.Zh.«反证_BourinZhang猜想8_7»`：
   对任意 $n \ge 2$ 与任意 $p \in [1, \infty) \setminus \{2\}$，猜想 8.7 不成立。
3. `BourinZhangConj87.Zh.«定理2_Schatten范数失效»`：
   对任意 $n \ge 2$、$1 \le q < \infty$ 与 $p > 2q$，Schatten $q$-范数泛函
   $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_q$ 在 $\mathbb{M}_n(\mathbb{C})$ 上不满足三角不等式。
4. `BourinZhangConj87.Zh.«推论_迹范数失效»`：
   对任意 $n \ge 2$ 与 $p > 2$，迹范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$ 不满足三角不等式。
-/

namespace BourinZhangConj87.Zh

/-- 幂平均对称模 $|X|_{p,\mathrm{sym}} := \left(\frac{|X|^p + |X^*|^p}{2}\right)^{1/p}$。 -/
noncomputable abbrev «幂平均对称模» {n : ℕ} := @BourinZhangConj87.symModulus n

/-- 幂平均对称模的算子范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$。 -/
noncomputable abbrev «对称模算子范数» {n : ℕ} := @BourinZhangConj87.symModulusOpNorm n

/-- 幂平均对称模的 Schatten $q$-范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_q$。 -/
noncomputable abbrev «对称模Schatten范数» {n : ℕ} := @BourinZhangConj87.symModulusSchattenNorm n

/-- 幂平均对称模的迹范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$。 -/
noncomputable abbrev «对称模迹范数» {n : ℕ} := @BourinZhangConj87.symModulusTraceNorm n

/-- $\mathbb{M}_n(\mathbb{C})$ 上的对称（双边酉不变）范数结构。 -/
abbrev «对称范数» := BourinZhangConj87.SymmetricNorm

/-- $\mathbb{M}_n(\mathbb{C})$ 上的弱酉不变范数谓词。 -/
abbrev «是弱酉不变范数» {n : ℕ} := @BourinZhangConj87.IsWeaklyUnitarilyInvariantNorm n

/-- 三角不等式谓词。 -/
abbrev «满足三角不等式» {n : ℕ} := @BourinZhangConj87.SatisfiesTriangleIneq n

/-- **定理 1（精确刻画）**：对任意固定维数 $n \ge 2$ 与 $p > 0$，以下三款两两等价：
1. $p = 2$；
2. 对 $\mathbb{M}_n(\mathbb{C})$ 上任意对称范数 $N$，$X \mapsto N(|X|_{p,\mathrm{sym}})$ 均为弱酉不变范数；
3. 算子范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$ 满足三角不等式。 -/
theorem «定理1_精确刻画» {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) :
    (p = 2 ↔
      ∀ N : «对称范数» n, «是弱酉不变范数» (fun X => N («幂平均对称模» p X))) ∧
    ((∀ N : «对称范数» n, «是弱酉不变范数» (fun X => N («幂平均对称模» p X))) ↔
      «满足三角不等式» («对称模算子范数» (n := n) p)) :=
  BourinZhangConj87.theorem_1_characterization hn hp

/-- **Bourin–Zhang 猜想 8.7 的反证**：对任意维数 $n \ge 2$ 与任意 $p \in [1, \infty) \setminus \{2\}$，
猜想 8.7 不成立（在算子范数处即已失效）。 -/
theorem «反证_BourinZhang猜想8_7» {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : 1 ≤ p) (hpne : p ≠ 2) :
    ¬ (∀ N : «对称范数» n, «是弱酉不变范数» (fun X => N («幂平均对称模» p X))) :=
  BourinZhangConj87.disproof_bourin_zhang_conjecture_8_7 hn hp1 hpne

/-- **定理 2（Schatten $q$-范数的定量失效范围）**：对任意维数 $n \ge 2$、$1 \le q < \infty$ 与 $p > 2q$，
Schatten $q$-范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_q$ 在 $\mathbb{M}_n(\mathbb{C})$ 上不满足三角不等式。 -/
theorem «定理2_Schatten范数失效» {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hq : 1 ≤ q) (hp : 2 * q < p) :
    ¬ «满足三角不等式» («对称模Schatten范数» (n := n) p q) :=
  BourinZhangConj87.theorem_2_schatten_failure hn hq hp

/-- **推论（迹范数对一切 $p > 2$ 失效）**：对任意维数 $n \ge 2$ 与 $p > 2$，
迹范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$ 在 $\mathbb{M}_n(\mathbb{C})$ 上不满足三角不等式。 -/
theorem «推论_迹范数失效» {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 < p) :
    ¬ «满足三角不等式» («对称模迹范数» (n := n) p) :=
  BourinZhangConj87.corollary_trace_norm_failure hn hp

end BourinZhangConj87.Zh
