# Disproof and Sharp Characterization of Bourin–Zhang Conjecture 8.7 (Lean 4)

**English** | **[中文说明 (README_zh.md)](README_zh.md)** | **[Complete Proof (EN)](docs/PROOF_EN.md)** | **[完整数学证明 (ZH)](docs/PROOF_ZH.md)**

A complete, machine-verified **Lean 4** (+ Mathlib `v4.36.0`) formalization of **Theorem 1** and **Theorem 2**, which completely refute **Conjecture 8.7** and sharply advance **Problem 8.6** from:

> Jean-Christophe Bourin and Teng Zhang, *Matrix Triangle Inequalities: Past, Present, and Future*, Reviews in Mathematical Physics / `arXiv:2610.30538v1` (October 2026).

All proofs are **zero-`sorry`** and depend only on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Mathematical Results Formalized

For $X \in \mathbb{M}_n(\mathbb{C})$ and $p > 0$, define the **power-mean symmetric modulus**

$$
|X|_{p,\mathrm{sym}} := \left(\frac{|X|^p + |X^*|^p}{2}\right)^{1/p}
  = \left(\frac{(X^* X)^{p/2} + (X X^*)^{p/2}}{2}\right)^{1/p}.
$$

Bourin and Zhang (Conjecture 8.7) conjectured that for every $p \ge 1$ and every symmetric (unitarily invariant) norm $N$ on $\mathbb{M}_n(\mathbb{C})$, the functional $X \mapsto N(|X|_{p,\mathrm{sym}})$ is a weakly unitarily invariant norm. We prove that this fails for **every** $p \ne 2$:

### Theorem 1 (`BourinZhangConj87.theorem_1_characterization`)
For any fixed dimension $n \ge 2$ and exponent $p > 0$, the following three statements are equivalent:
1. $p = 2$;
2. For **every** symmetric (unitarily invariant) norm $N$ on $\mathbb{M}_n(\mathbb{C})$, $X \mapsto N(|X|_{p,\mathrm{sym}})$ is a weakly unitarily invariant norm;
3. The operator-norm functional $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$ satisfies the triangle inequality on $\mathbb{M}_n(\mathbb{C})$.

In particular (**`BourinZhangConj87.disproof_bourin_zhang_conjecture_8_7`**), Conjecture 8.7 fails for every $p \in [1, \infty) \setminus \{2\}$, already at the operator norm $N = \|\cdot\|_\infty$.

### Theorem 2 (`BourinZhangConj87.theorem_2_schatten_failure`)
For any fixed dimension $n \ge 2$, $1 \le q < \infty$, and $p > 2q$, the Schatten $q$-norm functional

$$
X \longmapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_q
$$

fails the triangle inequality on $\mathbb{M}_n(\mathbb{C})$.

In particular (**`BourinZhangConj87.corollary_trace_norm_failure`**), for $q = 1$, the trace-norm functional $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$ fails the triangle inequality for all $p > 2$.

---

## Repository Structure

| File | Description |
| :--- | :--- |
| [`BourinZhangConj87/Basic.lean`](BourinZhangConj87/Basic.lean) | Core definitions (`psdRpow`, `symModulus`, `symModulusOpNorm`, `symModulusSchattenNorm`, `SymmetricNorm`, `IsWeaklyUnitarilyInvariantNorm`), $2 \times 2$ Lagrange interpolation for `cfc`, Hadamard norm evaluation, and block embedding $\mathbb{M}_2(\mathbb{C}) \hookrightarrow \mathbb{M}_n(\mathbb{C})$. |
| [`BourinZhangConj87/PositiveCaseTwo.lean`](BourinZhangConj87/PositiveCaseTwo.lean) | Positive direction ($p = 2$): self-contained proof that $X \mapsto N(|X|_{2,\mathrm{sym}})$ is a weakly unitarily invariant norm for **every** symmetric norm $N$, via isometric polar factorization of $\Phi(X) = \frac{1}{\sqrt{2}}\binom{X}{X^*}$, contraction factorization, and the Russo–Dye / Fan–Hoffman decomposition of contractions as midpoints of two unitaries. |
| [`BourinZhangConj87/Theorem1BelowTwo.lean`](BourinZhangConj87/Theorem1BelowTwo.lean) | Theorem 1, Case A ($0 < p < 2$): counterexample family $M(d, b) = \begin{pmatrix} 1 & b \\ -b & d \end{pmatrix}$ and second-order right-derivative analysis proving failure of the operator-norm triangle inequality. |
| [`BourinZhangConj87/Theorem1AboveTwo.lean`](BourinZhangConj87/Theorem1AboveTwo.lean) | Theorem 1, Case B ($p > 2$): counterexample family $X = \begin{pmatrix} 0 & 1 \\ b & 0 \end{pmatrix}$ perturbed by $Y = \varepsilon R(\theta)$, proving the sharp asymptotic $S(p, 1-\delta)^2 = 1 + \frac{(p-1)(p-2)}{12}\delta^2 + o(\delta^2)$ as $\delta \to 0^+$. |
| [`BourinZhangConj87/Theorem2Schatten.lean`](BourinZhangConj87/Theorem2Schatten.lean) | Theorem 2 ($p > 2q \ge 2$): rank-one counterexample pair $A = E_{11}$, $B(t) = t E_{12}$, exact spectral evaluation of $|A + B(t)|_{p,\mathrm{sym}}$, and non-asymptotic concavity bound $(1 + x)^{1/q} \ge 1 + \frac{x}{2q}$. |
| [`BourinZhangConj87/Main.lean`](BourinZhangConj87/Main.lean) | Bilingual top-level theorems (`theorem_1_characterization`, `disproof_bourin_zhang_conjecture_8_7`, `theorem_2_schatten_failure`, `corollary_trace_norm_failure`). |
| [`BourinZhangConj87/En.lean`](BourinZhangConj87/En.lean) | Dedicated **English** Lean 4 interface (`BourinZhangConj87.En.*`) with English mathematical docstrings. |
| [`BourinZhangConj87/Zh.lean`](BourinZhangConj87/Zh.lean) | Dedicated **Chinese** Lean 4 interface (`BourinZhangConj87.Zh.«定理1_精确刻画»`, `«反证_BourinZhang猜想8_7»`, `«定理2_Schatten范数失效»`, `«推论_迹范数失效»`). |
| [`docs/PROOF_EN.md`](docs/PROOF_EN.md) | Complete standalone **English** mathematical proof of Theorem 1 & Theorem 2 with Lean lemma cross-references. |
| [`docs/PROOF_ZH.md`](docs/PROOF_ZH.md) | Complete standalone **Chinese** mathematical proof of Theorem 1 & Theorem 2 with Lean lemma cross-references. |

---

## Building and Verifying Locally

Prerequisites: [elan](https://github.com/leanprover/elan) (Lean 4 toolchain `leanprover/lean4:v4.36.0`).

```bash
# Fetch prebuilt Mathlib4 olean cache
lake exe cache get

# Build and verify all modules
lake build
```

### Axiom Audit

You can confirm directly that all main theorems use only standard axioms and zero `sorry`:

```bash
lake env lean --stdin <<'EOF'
import BourinZhangConj87
#print axioms BourinZhangConj87.theorem_1_characterization
#print axioms BourinZhangConj87.disproof_bourin_zhang_conjecture_8_7
#print axioms BourinZhangConj87.theorem_2_schatten_failure
#print axioms BourinZhangConj87.corollary_trace_norm_failure
EOF
```

Expected output:

```text
'BourinZhangConj87.theorem_1_characterization' depends on axioms: [propext, Classical.choice, Quot.sound]
'BourinZhangConj87.disproof_bourin_zhang_conjecture_8_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'BourinZhangConj87.theorem_2_schatten_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'BourinZhangConj87.corollary_trace_norm_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## License

MIT License — see [`LICENSE`](LICENSE).
