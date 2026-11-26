import BourinZhangConj87.Main

/-!
# English Interface: Disproof and Sharp Characterization of Bourin–Zhang Conjecture 8.7

This file provides a clean, English-documented Lean 4 entry point for all definitions and
main theorems proved in `BourinZhangConj87`, completely resolving **Conjecture 8.7** and
advancing **Problem 8.6** of:

* J.-C. Bourin and T. Zhang, *Matrix Triangle Inequalities: Past, Present, and Future*,
  Reviews in Mathematical Physics / `arXiv:2610.30538v1` (October 2026).

## Main Theorems Exported
1. `BourinZhangConj87.En.theorem1_characterization`:
   For fixed $n \ge 2$ and $p > 0$, the following are equivalent:
   - $p = 2$;
   - For every symmetric (unitarily invariant) norm $N$ on $\mathbb{M}_n(\mathbb{C})$,
     $X \mapsto N(|X|_{p,\mathrm{sym}})$ is a weakly unitarily invariant norm;
   - The operator-norm functional $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$
     satisfies the triangle inequality on $\mathbb{M}_n(\mathbb{C})$.
2. `BourinZhangConj87.En.disproof_conjecture_8_7`:
   For every $n \ge 2$ and every $p \ge 1$ with $p \ne 2$, Conjecture 8.7 fails.
3. `BourinZhangConj87.En.theorem2_schatten_failure`:
   For every $n \ge 2$, $1 \le q < \infty$, and $p > 2q$, the Schatten $q$-norm functional
   $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_q$ fails the triangle inequality.
4. `BourinZhangConj87.En.corollary_trace_norm_failure`:
   For every $n \ge 2$ and $p > 2$, the trace-norm functional
   $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$ fails the triangle inequality.
-/

namespace BourinZhangConj87.En

/-- Power-mean symmetric modulus $|X|_{p,\mathrm{sym}} := \left(\frac{|X|^p + |X^*|^p}{2}\right)^{1/p}$. -/
noncomputable abbrev powerMeanSymModulus {n : ℕ} := @BourinZhangConj87.symModulus n

/-- Operator-norm functional $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$. -/
noncomputable abbrev opNormFunctional {n : ℕ} := @BourinZhangConj87.symModulusOpNorm n

/-- Schatten $q$-norm functional $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_q$. -/
noncomputable abbrev schattenNormFunctional {n : ℕ} := @BourinZhangConj87.symModulusSchattenNorm n

/-- Trace-norm functional $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$. -/
noncomputable abbrev traceNormFunctional {n : ℕ} := @BourinZhangConj87.symModulusTraceNorm n

/-- **Theorem 1 (Sharp Characterization)**: For fixed $n \ge 2$ and $p > 0$, the following
three conditions are equivalent:
1. $p = 2$;
2. For every symmetric (unitarily invariant) norm $N$ on $\mathbb{M}_n(\mathbb{C})$,
   $X \mapsto N(|X|_{p,\mathrm{sym}})$ is a weakly unitarily invariant norm;
3. The operator-norm functional $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$
   satisfies the triangle inequality on $\mathbb{M}_n(\mathbb{C})$. -/
theorem theorem1_characterization {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) :
    (p = 2 ↔
      ∀ N : SymmetricNorm n, IsWeaklyUnitarilyInvariantNorm (fun X => N (powerMeanSymModulus p X))) ∧
    ((∀ N : SymmetricNorm n, IsWeaklyUnitarilyInvariantNorm (fun X => N (powerMeanSymModulus p X))) ↔
      SatisfiesTriangleIneq (opNormFunctional (n := n) p)) :=
  BourinZhangConj87.theorem_1_characterization hn hp

/-- **Disproof of Bourin–Zhang Conjecture 8.7**: For every $n \ge 2$ and every
$p \in [1, \infty) \setminus \{2\}$, Conjecture 8.7 fails (already at the operator norm). -/
theorem disproof_conjecture_8_7 {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : 1 ≤ p) (hpne : p ≠ 2) :
    ¬ (∀ N : SymmetricNorm n, IsWeaklyUnitarilyInvariantNorm (fun X => N (powerMeanSymModulus p X))) :=
  BourinZhangConj87.disproof_bourin_zhang_conjecture_8_7 hn hp1 hpne

/-- **Theorem 2 (Quantitative Failure of Schatten $q$-Norms)**: For fixed $n \ge 2$,
$1 \le q < \infty$, and $p > 2q$, the Schatten $q$-norm functional
$X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_q$ fails the triangle inequality on $\mathbb{M}_n(\mathbb{C})$. -/
theorem theorem2_schatten_failure {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hq : 1 ≤ q) (hp : 2 * q < p) :
    ¬ SatisfiesTriangleIneq (schattenNormFunctional (n := n) p q) :=
  BourinZhangConj87.theorem_2_schatten_failure hn hq hp

/-- **Corollary (Trace-Norm Failure for All $p > 2$)**: For fixed $n \ge 2$ and $p > 2$,
the trace-norm functional $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$ fails the
triangle inequality on $\mathbb{M}_n(\mathbb{C})$. -/
theorem corollary_trace_norm_failure {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 < p) :
    ¬ SatisfiesTriangleIneq (traceNormFunctional (n := n) p) :=
  BourinZhangConj87.corollary_trace_norm_failure hn hp

end BourinZhangConj87.En
