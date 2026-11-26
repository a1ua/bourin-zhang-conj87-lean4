import BourinZhangConj87.Basic
import BourinZhangConj87.PositiveCaseTwo
import BourinZhangConj87.Theorem1BelowTwo
import BourinZhangConj87.Theorem1AboveTwo
import BourinZhangConj87.Theorem2Schatten

/-!
# 主定理汇总：Bourin–Zhang 猜想 8.7 的完全反证与精确刻画
# Main Theorems: Complete Disproof and Sharp Characterization of Bourin–Zhang Conjecture 8.7

本文件汇总并导出本项目的全部核心定理，彻底解决 J.-C. Bourin 与 T. Zhang（*Reviews in Mathematical Physics*,
`arXiv:2610.30538v1`, 2026 年 10 月）中的 **Conjecture 8.7**，并对 **Problem 8.6** 给出直接推进。

This file gathers and exports the main theorems of the formalization, completely refuting
**Conjecture 8.7** and sharply advancing **Problem 8.6** from J.-C. Bourin and T. Zhang,
*Matrix Triangle Inequalities: Past, Present, and Future* (`arXiv:2610.30538v1`, October 2026).

## 主要结果 / Main Results
- **`theorem_1_characterization`**（定理 1 / Theorem 1）：
  对任意固定维数 $n \ge 2$ 与指数 $p > 0$，以下三款等价：
  1. $p = 2$；
  2. 对 $\mathbb{M}_n(\mathbb{C})$ 上**任意**对称（双边酉不变）范数 $N$，$X \mapsto N(|X|_{p,\mathrm{sym}})$ 均为弱酉不变范数；
  3. 算子范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$ 在 $\mathbb{M}_n(\mathbb{C})$ 上满足三角不等式。
- **`disproof_bourin_zhang_conjecture_8_7`**（猜想 8.7 的反证 / Disproof of Conjecture 8.7）：
  对任意 $n \ge 2$ 及任意 $p \in [1, \infty) \setminus \{2\}$，Conjecture 8.7 不成立。
- **`theorem_2_schatten_failure`**（定理 2 / Theorem 2）：
  对任意 $n \ge 2$、$1 \le q < \infty$ 与 $p > 2q$，Schatten $q$-范数泛函
  $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_q$ 在 $\mathbb{M}_n(\mathbb{C})$ 上不满足三角不等式。
- **`corollary_trace_norm_failure`**（迹范数推论 / Trace-norm Corollary）：
  对任意 $n \ge 2$ 与 $p > 2$，迹范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$ 不满足三角不等式。
-/

namespace BourinZhangConj87

/-- **定理 1（精确刻画）**：对任意固定维数 $n \ge 2$ 与 $p > 0$，下列三条命题两两等价：
1. $p = 2$；
2. 对 $\mathbb{M}_n(\mathbb{C})$ 上任意对称范数 $N$，泛函 $X \mapsto N(|X|_{p,\mathrm{sym}})$ 为弱酉不变范数；
3. 算子范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$ 满足三角不等式。

**Theorem 1 (Sharp Characterization)**: For fixed $n \ge 2$ and $p > 0$, the following are equivalent:
1. $p = 2$;
2. For every symmetric (unitarily invariant) norm $N$ on $\mathbb{M}_n(\mathbb{C})$,
   $X \mapsto N(|X|_{p,\mathrm{sym}})$ is a weakly unitarily invariant norm;
3. The operator-norm functional $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$ satisfies the
   triangle inequality on $\mathbb{M}_n(\mathbb{C})$. -/
theorem theorem_1_characterization {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) :
    (p = 2 ↔
      ∀ N : SymmetricNorm n, IsWeaklyUnitarilyInvariantNorm (fun X => N (symModulus p X))) ∧
    ((∀ N : SymmetricNorm n, IsWeaklyUnitarilyInvariantNorm (fun X => N (symModulus p X))) ↔
      SatisfiesTriangleIneq (symModulusOpNorm (n := n) p)) := by
  have h12 : p = 2 →
      ∀ N : SymmetricNorm n, IsWeaklyUnitarilyInvariantNorm (fun X => N (symModulus p X)) := by
    rintro rfl N
    exact symModulus_two_isWeaklyUnitarilyInvariantNorm N
  have h23 :
      (∀ N : SymmetricNorm n, IsWeaklyUnitarilyInvariantNorm (fun X => N (symModulus p X))) →
      SatisfiesTriangleIneq (symModulusOpNorm (n := n) p) := by
    intro hAll
    exact (hAll (opSymmetricNorm n)).2.2.1
  have h31 : SatisfiesTriangleIneq (symModulusOpNorm (n := n) p) → p = 2 := by
    intro htri
    rcases lt_trichotomy p 2 with hlt | heq | hgt
    · exact (opNorm_triangle_fails_of_lt_two hn hp hlt htri).elim
    · exact heq
    · exact (opNorm_triangle_fails_of_gt_two hn hgt htri).elim
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 h3)⟩⟩

/-- **Bourin–Zhang 猜想 8.7 的反证**：对任意维数 $n \ge 2$ 及任意 $p \in [1, \infty) \setminus \{2\}$，
猜想 8.7（断言 $X \mapsto N(|X|_{p,\mathrm{sym}})$ 对所有对称范数 $N$ 与所有 $p \ge 1$ 皆为弱酉不变范数）不成立；
事实上连算子范数 $N = \|\cdot\|_\infty$ 的三角不等式都失效。

**Disproof of Bourin–Zhang Conjecture 8.7**: For every $n \ge 2$ and every $p \ge 1$ with $p \ne 2$,
Conjecture 8.7 fails (already at the operator norm $N = \|\cdot\|_\infty$). -/
theorem disproof_bourin_zhang_conjecture_8_7 {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp1 : 1 ≤ p) (hpne : p ≠ 2) :
    ¬ (∀ N : SymmetricNorm n, IsWeaklyUnitarilyInvariantNorm (fun X => N (symModulus p X))) := by
  intro hAll
  have hp0 : 0 < p := by linarith
  exact hpne ((theorem_1_characterization hn hp0).1.mpr hAll)

/-- **定理 2（Schatten $q$-范数的定量失效范围）**：
对任意 $n \ge 2$、$1 \le q < \infty$ 与 $p > 2q$，Schatten $q$-范数泛函
$X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_q$ 在 $\mathbb{M}_n(\mathbb{C})$ 上不满足三角不等式。

**Theorem 2 (Quantitative Failure of Schatten $q$-Norms)**: For fixed $n \ge 2$, $1 \le q < \infty$,
and $p > 2q$, the Schatten $q$-norm functional $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_q$
fails the triangle inequality on $\mathbb{M}_n(\mathbb{C})$. -/
theorem theorem_2_schatten_failure {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hq : 1 ≤ q) (hp : 2 * q < p) :
    ¬ SatisfiesTriangleIneq (symModulusSchattenNorm (n := n) p q) :=
  schattenNorm_triangle_fails_of_gt_two_mul hn hq hp

/-- **推论（迹范数对一切 $p > 2$ 失效）**：
对任意 $n \ge 2$ 与 $p > 2$，迹范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$ 不满足三角不等式。

**Corollary (Trace-Norm Failure for All $p > 2$)**: For fixed $n \ge 2$ and $p > 2$,
the trace-norm functional $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$ fails the
triangle inequality on $\mathbb{M}_n(\mathbb{C})$. -/
theorem corollary_trace_norm_failure {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 < p) :
    ¬ SatisfiesTriangleIneq (symModulusTraceNorm (n := n) p) :=
  traceNorm_triangle_fails_of_gt_two hn hp

end BourinZhangConj87
