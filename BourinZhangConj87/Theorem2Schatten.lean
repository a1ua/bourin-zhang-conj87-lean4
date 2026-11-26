import BourinZhangConj87.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 定理 2：Schatten $q$-范数与迹范数的三角不等式失效（$p > 2q$）
# Theorem 2: Failure of the Triangle Inequality for Schatten $q$-Norms ($p > 2q$) and Trace Norm ($p > 2$)

本文件对任意维数 $n \ge 2$、$1 \le q < \infty$ 与 $p > 2q$，构造显式的秩一反例对
$$A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix} \oplus 0_{n-2}, \qquad
  B(t) = \begin{pmatrix} 0 & t \\ 0 & 0 \end{pmatrix} \oplus 0_{n-2},$$
给出完全初等、非渐近的严格证明：当 $t > 0$ 足够小时，
$$\bigl\||A + B(t)|_{p,\mathrm{sym}}\bigr\|_q > \bigl\||A|_{p,\mathrm{sym}}\bigr\|_q + \bigl\||B(t)|_{p,\mathrm{sym}}\bigr\|_q.$$
特别地，取 $q = 1$ 即得迹范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$ 对一切 $p > 2$ 均不满足三角不等式，
从而直接回应了 Bourin–Zhang (arXiv:2610.30538) 中的 **Problem 8.6**，并给出了 **Conjecture 8.7** 在 $p > 2$
情形下的极简独立否证。

This file gives a completely elementary, non-asymptotic proof that for every $n \ge 2$,
$1 \le q < \infty$, and $p > 2q$, the Schatten $q$-norm functional $X \mapsto \||X|_{p,\mathrm{sym}}\|_q$
fails the triangle inequality on $\mathbb{M}_n(\mathbb{C})$. In particular, the trace-norm functional
($q = 1$) fails for every $p > 2$.
-/

open Matrix Complex Polynomial
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace BourinZhangConj87

section SpectralHelpers

/-- 对任意埃尔米特矩阵 $H$ 与函数 $f : \mathbb{R} \to \mathbb{R}$，特征值之和等于特征多项式根的实部经 $f$ 映射之和。
Sum of $f(\lambda_i)$ over eigenvalues equals the sum over roots of the characteristic polynomial. -/
lemma sum_eigenvalues_eq_charpoly_roots {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (f : ℝ → ℝ) :
    ∑ i : Fin m, f (hH.eigenvalues i) = (H.charpoly.roots.map (fun z : ℂ => f z.re)).sum := by
  rw [hH.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp [Function.comp_def, Finset.sum_eq_multiset_sum]

/-- 若 $2 \times 2$ 埃尔米特矩阵 $H$ 的特征多项式为 $(X - \lambda_1)(X - \lambda_2)$，
则 $\sum_i f(\lambda_i(H)) = f(\lambda_1) + f(\lambda_2)$。
If a $2\times 2$ Hermitian matrix has charpoly $(X - \lambda_1)(X - \lambda_2)$,
then $\sum_i f(\lambda_i(H)) = f(\lambda_1) + f(\lambda_2)$. -/
lemma sum_eigenvalues_fin2_of_charpoly {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : H.IsHermitian) {l1 l2 : ℝ}
    (hcp : H.charpoly = (X - C (l1 : ℂ)) * (X - C (l2 : ℂ))) (f : ℝ → ℝ) :
    ∑ i : Fin 2, f (hH.eigenvalues i) = f l1 + f l2 := by
  rw [sum_eigenvalues_eq_charpoly_roots hH f, hcp,
    Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp

/-- $n \times n$ 分块对角矩阵 $U \oplus I_{n-2}$ 的底层矩阵定义。 -/
def embed2UnitaryMat {n : ℕ} (_hn : 2 ≤ n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then U ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0

lemma embed2UnitaryMat_lt_lt {n : ℕ} (hn : 2 ≤ n) (U : Matrix (Fin 2) (Fin 2) ℂ)
    {i j : Fin n} (hi : i.val < 2) (hj : j.val < 2) :
    embed2UnitaryMat hn U i j = U ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  simp only [embed2UnitaryMat, Matrix.of_apply, hi, hj, dite_true]

lemma embed2UnitaryMat_lt_ge {n : ℕ} (hn : 2 ≤ n) (U : Matrix (Fin 2) (Fin 2) ℂ)
    {i j : Fin n} (hi : i.val < 2) (hj : ¬ j.val < 2) :
    embed2UnitaryMat hn U i j = 0 := by
  simp only [embed2UnitaryMat, Matrix.of_apply, hi, hj, dite_true, dite_false]

lemma embed2UnitaryMat_ge {n : ℕ} (hn : 2 ≤ n) (U : Matrix (Fin 2) (Fin 2) ℂ)
    {i j : Fin n} (hi : ¬ i.val < 2) :
    embed2UnitaryMat hn U i j = if i = j then 1 else 0 := by
  simp only [embed2UnitaryMat, Matrix.of_apply, hi, dite_false]

/-- 将 $2 \times 2$ 酉矩阵嵌入为 $n \times n$ 分块对角酉矩阵 $U \oplus I_{n-2}$。
Block unitary embedding $U \mapsto U \oplus I_{n-2}$ for $n \ge 2$. -/
def embed2Unitary {n : ℕ} (hn : 2 ≤ n) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨embed2UnitaryMat hn (U : Matrix (Fin 2) (Fin 2) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self U
    let idx0 : Fin n := ⟨0, by omega⟩
    let idx1 : Fin n := ⟨1, by omega⟩
    have h01 : idx0 ≠ idx1 := by intro h; simp [idx0, idx1, Fin.ext_iff] at h
    have h0lt : idx0.val < 2 := by simp [idx0]
    have h1lt : idx1.val < 2 := by simp [idx1]
    have hnotlt : ∀ k : Fin n, k ∉ ({idx0, idx1} : Finset (Fin n)) → ¬ k.val < 2 := by
      intro k hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rcases (by omega : k.val = 0 ∨ k.val = 1) with h0 | h1
      · exact hk.1 (Fin.ext h0)
      · exact hk.2 (Fin.ext h1)
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · rw [← Finset.sum_subset (s₁ := {idx0, idx1}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair h01,
            embed2UnitaryMat_lt_lt hn _ hi h0lt, embed2UnitaryMat_lt_lt hn _ hj h0lt,
            embed2UnitaryMat_lt_lt hn _ hi h1lt, embed2UnitaryMat_lt_lt hn _ hj h1lt]
          have hij := congr_fun (congr_fun hU ⟨i.val, hi⟩) ⟨j.val, hj⟩
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            Matrix.one_apply] at hij
          have hfin : (⟨i.val, hi⟩ : Fin 2) = ⟨j.val, hj⟩ ↔ i = j := by
            simp [Fin.ext_iff]
          simp only [hfin] at hij
          exact hij
        · intro k _ hk
          have hk2 : ¬ k.val < 2 := hnotlt k hk
          rw [embed2UnitaryMat_lt_ge hn _ hi hk2, zero_mul]
      · have hne : i ≠ j := fun h => hj (h ▸ hi)
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k.val < 2
        · have hjk : j ≠ k := fun h => hj (h ▸ hk)
          rw [embed2UnitaryMat_ge hn _ hj, if_neg hjk, star_zero, mul_zero]
        · rw [embed2UnitaryMat_lt_ge hn _ hi hk, zero_mul]
    · by_cases hj : j.val < 2
      · have hne : i ≠ j := fun h => hi (h ▸ hj)
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k.val < 2
        · have hik : i ≠ k := fun h => hi (h ▸ hk)
          rw [embed2UnitaryMat_ge hn _ hi, if_neg hik, zero_mul]
        · rw [embed2UnitaryMat_lt_ge hn _ hj hk, star_zero, mul_zero]
      · rw [Finset.sum_eq_single i]
        · rw [embed2UnitaryMat_ge hn _ hi, if_pos rfl, one_mul,
            embed2UnitaryMat_ge hn _ hj]
          by_cases hij : i = j
          · subst hij; simp
          · rw [if_neg (Ne.symm hij), if_neg hij, star_zero]
        · intro k _ hki
          rw [embed2UnitaryMat_ge hn _ hi, if_neg (Ne.symm hki), zero_mul]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'⟩

/-- 分块嵌入 $A \mapsto A \oplus 0_{n-2}$ 保持埃尔米特矩阵的 Schatten $q$-范数（$q > 0$）。
The block embedding preserves $\sum_i \lambda_i(H)^q$ for every $q > 0$. -/
lemma sum_rpow_eigenvalues_embed2 {n : ℕ} (hn : 2 ≤ n) {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : H.IsHermitian) {q : ℝ} (hq : 0 < q) :
    ∑ i : Fin n, (((by rw [Matrix.IsHermitian, embed2_conjTranspose, hH.eq] :
      (embed2 hn H).IsHermitian)).eigenvalues i) ^ q =
      ∑ i : Fin 2, (hH.eigenvalues i) ^ q := by
  have hE : (embed2 hn H).IsHermitian := by rw [Matrix.IsHermitian, embed2_conjTranspose, hH.eq]
  let d : Fin n → ℝ := fun i => if hi : i.val < 2 then hH.eigenvalues ⟨i.val, hi⟩ else 0
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => (d i : ℂ))
  let U := hH.eigenvectorUnitary
  let Un := embed2Unitary hn U
  have hspec : H = (U : Matrix (Fin 2) (Fin 2) ℂ) *
      diagonal (fun i : Fin 2 => (hH.eigenvalues i : ℂ)) *
      (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := by intro h; simp [idx0, idx1, Fin.ext_iff] at h
  have h0lt : idx0.val < 2 := by simp [idx0]
  have h1lt : idx1.val < 2 := by simp [idx1]
  have hnotlt : ∀ k : Fin n, k ∉ ({idx0, idx1} : Finset (Fin n)) → ¬ k.val < 2 := by
    intro k hk hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases (by omega : k.val = 0 ∨ k.val = 1) with h0 | h1
    · exact hk.1 (Fin.ext h0)
    · exact hk.2 (Fin.ext h1)
  have hconj : embed2 hn H = (Un : Matrix (Fin n) (Fin n) ℂ) * D *
      (Un : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, D, d,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      apply_dite Complex.ofReal, Complex.ofReal_zero]
    change embed2 hn H i j =
      ∑ k : Fin n,
        (embed2UnitaryMat hn (U : Matrix (Fin 2) (Fin 2) ℂ) i k *
          (if hk : k.val < 2 then (hH.eigenvalues ⟨k.val, hk⟩ : ℂ) else 0)) *
        star (embed2UnitaryMat hn (U : Matrix (Fin 2) (Fin 2) ℂ) j k)
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · have hentry := congr_fun (congr_fun hspec ⟨i.val, hi⟩) ⟨j.val, hj⟩
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
          Fin.sum_univ_two, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] at hentry
        simp only [embed2, Matrix.of_apply, hi, hj, dite_true, hentry]
        rw [← Finset.sum_subset (s₁ := {idx0, idx1}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair h01,
            embed2UnitaryMat_lt_lt hn _ hi h0lt, embed2UnitaryMat_lt_lt hn _ hj h0lt,
            embed2UnitaryMat_lt_lt hn _ hi h1lt, embed2UnitaryMat_lt_lt hn _ hj h1lt]
          simp only [h0lt, h1lt, dite_true]
          rfl
        · intro k _ hk
          have hk2 : ¬ k.val < 2 := hnotlt k hk
          simp only [hk2, dite_false, mul_zero, zero_mul]
      · simp only [embed2, Matrix.of_apply, hi, hj, dite_true, dite_false]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k.val < 2
        · have hjk : j ≠ k := fun h => hj (h ▸ hk)
          rw [embed2UnitaryMat_ge hn _ hj, if_neg hjk, star_zero, mul_zero]
        · simp only [hk, dite_false, mul_zero, zero_mul]
    · simp only [embed2, Matrix.of_apply, hi, dite_false]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < 2
      · have hik : i ≠ k := fun h => hi (h ▸ hk)
        rw [embed2UnitaryMat_ge hn _ hi, if_neg hik, zero_mul, zero_mul]
      · simp only [hk, dite_false, mul_zero, zero_mul]
  have hcp : (embed2 hn H).charpoly = D.charpoly := by
    rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    have hUn : (Un : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Un : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Unitary.coe_star_mul_self Un
    rw [hUn, Matrix.one_mul]
  rw [sum_eigenvalues_eq_charpoly_roots hE (fun t => t ^ q), hcp]
  have hD_cp : D.charpoly = ∏ i : Fin n, (X - C (d i : ℂ)) := charpoly_diagonal _
  rw [hD_cp, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
      Function.comp_def, Complex.ofReal_re, ← Finset.sum_eq_multiset_sum]
    rw [← Finset.sum_subset (s₁ := {idx0, idx1}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair h01, Fin.sum_univ_two]
      simp only [d, h0lt, h1lt, dite_true]
      rfl
    · intro k _ hk
      have hk2 : ¬ k.val < 2 := hnotlt k hk
      simp only [d, hk2, dite_false, Real.zero_rpow hq.ne']
  · simp [Finset.prod_ne_zero_iff, X_sub_C_ne_zero]

lemma symModulusSchattenNorm_embed2 {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    symModulusSchattenNorm p q (embed2 hn X) = symModulusSchattenNorm p q X := by
  unfold symModulusSchattenNorm
  congr 1
  have hEq : symModulus p (embed2 hn X) = embed2 hn (symModulus p X) :=
    symModulus_embed2 hn hp X
  have h1 := symModulus_isHermitian p (embed2 hn X)
  have h2 : (embed2 hn (symModulus p X)).IsHermitian := by
    rw [Matrix.IsHermitian, embed2_conjTranspose, (symModulus_isHermitian p X).eq]
  have heig : h1.eigenvalues = h2.eigenvalues := by
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff, hEq]
  rw [heig]
  exact sum_rpow_eigenvalues_embed2 hn (symModulus_isHermitian p X) hq

end SpectralHelpers

section RankOneCounterexample

/-- 反例矩阵 $A = E_{11} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$。 -/
def matE11 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]

/-- 反例矩阵 $B(t) = t E_{12} = \begin{pmatrix} 0 & t \\ 0 & 0 \end{pmatrix}$。 -/
def matTE12 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, (t : ℂ); 0, 0]

lemma psdRpow_diag2 (r a b : ℝ) :
    psdRpow r (diagonal ![(a : ℂ), (b : ℂ)]) =
      diagonal ![((a ^ r : ℝ) : ℂ), ((b ^ r : ℝ) : ℂ)] := by
  have hEq : (diagonal ![(a : ℂ), (b : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal (fun i : Fin 2 => ((![a, b] i : ℝ) : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hEq, psdRpow_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma symModulus_matE11 {p : ℝ} (hp : 0 < p) :
    symModulus p matE11 = diagonal ![(1 : ℂ), 0] := by
  have hAA : matE11ᴴ * matE11 = diagonal ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matE11, Matrix.mul_apply, Fin.sum_univ_two]
  have hAA' : matE11 * matE11ᴴ = diagonal ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matE11, Matrix.mul_apply, Fin.sum_univ_two]
  unfold symModulus
  rw [hAA, hAA', psdRpow_diag2 (p / 2) 1 0]
  have hhalf : (1 / 2 : ℝ) •
      (diagonal ![(((1 : ℝ) ^ (p / 2) : ℝ) : ℂ), (((0 : ℝ) ^ (p / 2) : ℝ) : ℂ)] +
       diagonal ![(((1 : ℝ) ^ (p / 2) : ℝ) : ℂ), (((0 : ℝ) ^ (p / 2) : ℝ) : ℂ)]) =
      diagonal ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by
    rw [Real.one_rpow, Real.zero_rpow (by positivity)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> norm_num
  rw [hhalf, psdRpow_diag2 (1 / p) 1 0, Real.one_rpow, Real.zero_rpow (by positivity)]
  simp

lemma symModulusSchattenNorm_matE11 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    symModulusSchattenNorm p q matE11 = 1 := by
  unfold symModulusSchattenNorm
  have hS := symModulus_matE11 hp
  have hcp : (symModulus p matE11).charpoly = (X - C (1 : ℂ)) * (X - C (0 : ℂ)) := by
    rw [hS, charpoly_diagonal, Fin.prod_univ_two]; simp
  rw [sum_eigenvalues_fin2_of_charpoly (symModulus_isHermitian p matE11) hcp (fun t => t ^ q)]
  simp [Real.zero_rpow hq.ne']

lemma symModulus_matTE12 {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    symModulus p (matTE12 t) =
      (((2 : ℝ) ^ (-(1 / p)) * t : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hBB : (matTE12 t)ᴴ * matTE12 t = diagonal ![((0 : ℝ) : ℂ), ((t ^ 2 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matTE12, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hBB' : matTE12 t * (matTE12 t)ᴴ = diagonal ![((t ^ 2 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matTE12, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have htp : (t ^ 2) ^ (p / 2) = t ^ p := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht]; congr 1; ring
  unfold symModulus
  rw [hBB, hBB', psdRpow_diag2 (p / 2) 0 (t ^ 2), psdRpow_diag2 (p / 2) (t ^ 2) 0,
    Real.zero_rpow (by positivity), htp]
  have havg : (1 / 2 : ℝ) •
      (diagonal ![((0 : ℝ) : ℂ), ((t ^ p : ℝ) : ℂ)] +
       diagonal ![((t ^ p : ℝ) : ℂ), ((0 : ℝ) : ℂ)]) =
      (((t ^ p / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Complex.real_smul] <;> ring
  rw [havg, psdRpow_smul_one]
  congr 1
  norm_cast
  rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg ht p) (by norm_num),
    ← Real.rpow_mul ht, mul_one_div_cancel hp.ne', Real.rpow_one,
    Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

lemma symModulusSchattenNorm_matTE12 {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 ≤ t) :
    symModulusSchattenNorm p q (matTE12 t) = (2 : ℝ) ^ (1 / q - 1 / p) * t := by
  unfold symModulusSchattenNorm
  set c : ℝ := (2 : ℝ) ^ (-(1 / p)) * t
  have hc : 0 ≤ c := mul_nonneg (Real.rpow_nonneg (by norm_num) _) ht
  have hS : symModulus p (matTE12 t) = diagonal ![(c : ℂ), (c : ℂ)] := by
    rw [symModulus_matTE12 hp ht]
    ext i j; fin_cases i <;> fin_cases j <;> simp [c]
  have hcp : (symModulus p (matTE12 t)).charpoly = (X - C (c : ℂ)) * (X - C (c : ℂ)) := by
    rw [hS, charpoly_diagonal, Fin.prod_univ_two]; simp
  rw [sum_eigenvalues_fin2_of_charpoly (symModulus_isHermitian p (matTE12 t)) hcp (fun x => x ^ q)]
  have hsum : c ^ q + c ^ q = 2 * c ^ q := by ring
  rw [hsum, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hc q),
    ← Real.rpow_mul hc, mul_one_div_cancel hq.ne', Real.rpow_one]
  simp only [c]
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]

/-- 对 $Z(t) = A + B(t) = \begin{pmatrix} 1 & t \\ 0 & 0 \end{pmatrix}$，显式计算
$|Z(t)|_{p,\mathrm{sym}}$ 的两个特征值并得到精确的 Schatten $q$-范数公式：
$$\bigl\||Z(t)|_{p,\mathrm{sym}}\bigr\|_q = \bigl(\lambda_+(t)^q + \lambda_-(t)^q\bigr)^{1/q},$$
其中 $\lambda_\pm(t) = \left(\frac{(1+t^2)^{p/2}}{2}\bigl(1 \pm (1+t^2)^{-1/2}\bigr)\right)^{1/p}$。 -/
lemma symModulusSchattenNorm_sum_eq {p q t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    let s := Real.sqrt (1 + t ^ 2)
    let lp := (((1 + t ^ 2) ^ (p / 2) / 2) * (1 + 1 / s)) ^ (1 / p)
    let lm := (((1 + t ^ 2) ^ (p / 2) / 2) * (1 - 1 / s)) ^ (1 / p)
    symModulusSchattenNorm p q (matE11 + matTE12 t) = (lp ^ q + lm ^ q) ^ (1 / q) := by
  intro s lp lm
  set Z : Matrix (Fin 2) (Fin 2) ℂ := matE11 + matTE12 t
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1t
  have hs_sq : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt h1t.le
  have hZ : Z = !![(1 : ℂ), (t : ℂ); 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z, matE11, matTE12]
  have hZZ1 : Zᴴ * Z = !![(1 : ℂ), (t : ℂ); (t : ℂ), ((t ^ 2 : ℝ) : ℂ)] := by
    rw [hZ]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hZZ2 : Z * Zᴴ = diagonal ![((1 + t ^ 2 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by
    rw [hZ]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hpoly1 : (Zᴴ * Z - ((1 + t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (Zᴴ * Z - ((0 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    rw [hZZ1]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hpow1 : psdRpow (p / 2) (Zᴴ * Z) =
      (((1 + t ^ 2) ^ (p / 2) / (1 + t ^ 2) : ℝ) : ℂ) • (Zᴴ * Z) := by
    rw [psdRpow_eq_lagrange (isHermitian_conjTranspose_mul_self Z) h1t.ne' hpoly1 (p / 2)]
    simp [Real.zero_rpow (by positivity : p / 2 ≠ 0)]
  have hpow2 : psdRpow (p / 2) (Z * Zᴴ) =
      diagonal ![(((1 + t ^ 2) ^ (p / 2) : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by
    rw [hZZ2, psdRpow_diag2 (p / 2) (1 + t ^ 2) 0, Real.zero_rpow (by positivity)]
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 / 2 : ℝ) • (psdRpow (p / 2) (Zᴴ * Z) + psdRpow (p / 2) (Z * Zᴴ))
  have hM_herm : M.IsHermitian := (symModulus_inner_posSemidef p Z).isHermitian
  set c : ℝ := (1 + t ^ 2) ^ (p / 2) / (2 * (1 + t ^ 2))
  have hM_eq : M = !![((c * (2 + t ^ 2) : ℝ) : ℂ), ((c * t : ℝ) : ℂ);
                      ((c * t : ℝ) : ℂ), ((c * t ^ 2 : ℝ) : ℂ)] := by
    have h1tC : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1t.ne'
    have hM_unfold : M = (1 / 2 : ℝ) •
        ((((1 + t ^ 2) ^ (p / 2) / (1 + t ^ 2) : ℝ) : ℂ) •
          !![(1 : ℂ), (t : ℂ); (t : ℂ), ((t ^ 2 : ℝ) : ℂ)] +
        diagonal ![(((1 + t ^ 2) ^ (p / 2) : ℝ) : ℂ), ((0 : ℝ) : ℂ)]) := by
      show (1 / 2 : ℝ) • (psdRpow (p / 2) (Zᴴ * Z) + psdRpow (p / 2) (Z * Zᴴ)) = _
      rw [hpow1, hpow2, hZZ1]
    rw [hM_unfold]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [c, Complex.real_smul] <;> field_simp [h1tC] <;> ring
  set mp : ℝ := ((1 + t ^ 2) ^ (p / 2) / 2) * (1 + 1 / s)
  set mm : ℝ := ((1 + t ^ 2) ^ (p / 2) / 2) * (1 - 1 / s)
  have hcpM : M.charpoly = (X - C (mp : ℂ)) * (X - C (mm : ℂ)) := by
    rw [hM_eq, Matrix.charpoly_fin_two]
    have htr : ((c * (2 + t ^ 2) : ℝ) : ℂ) + ((c * t ^ 2 : ℝ) : ℂ) = (mp : ℂ) + (mm : ℂ) := by
      norm_cast; simp only [c, mp, mm]; field_simp [h1t.ne', hs_pos.ne']; ring
    have hdet : ((c * (2 + t ^ 2) : ℝ) : ℂ) * ((c * t ^ 2 : ℝ) : ℂ) -
        ((c * t : ℝ) : ℂ) * ((c * t : ℝ) : ℂ) = (mp : ℂ) * (mm : ℂ) := by
      norm_cast
      simp only [c, mp, mm]
      have h1 : (1 + 1 / s) * (1 - 1 / s) = t ^ 2 / (1 + t ^ 2) := by
        field_simp [hs_pos.ne', h1t.ne']
        nlinarith [hs_sq]
      calc (1 + t ^ 2) ^ (p / 2) / (2 * (1 + t ^ 2)) * (2 + t ^ 2) *
              ((1 + t ^ 2) ^ (p / 2) / (2 * (1 + t ^ 2)) * t ^ 2) -
            (1 + t ^ 2) ^ (p / 2) / (2 * (1 + t ^ 2)) * t *
              ((1 + t ^ 2) ^ (p / 2) / (2 * (1 + t ^ 2)) * t)
          = ((1 + t ^ 2) ^ (p / 2) / 2) ^ 2 * (t ^ 2 / (1 + t ^ 2)) := by
            field_simp [h1t.ne']; ring
        _ = ((1 + t ^ 2) ^ (p / 2) / 2) ^ 2 * ((1 + 1 / s) * (1 - 1 / s)) := by rw [h1]
        _ = (1 + t ^ 2) ^ (p / 2) / 2 * (1 + 1 / s) *
              ((1 + t ^ 2) ^ (p / 2) / 2 * (1 - 1 / s)) := by ring
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [htr, hdet]
    simp only [map_add, map_mul]
    ring
  have hcpS : (symModulus p Z).charpoly = (X - C (lp : ℂ)) * (X - C (lm : ℂ)) := by
    change (cfc (fun x : ℝ => x ^ (1 / p)) M).charpoly = _
    rw [hM_herm.charpoly_cfc_eq]
    have hroots : M.charpoly.roots = {(mp : ℂ), (mm : ℂ)} := by
      rw [hcpM, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      rfl
    have heigs : Multiset.map (fun i : Fin 2 => (hM_herm.eigenvalues i : ℂ)) Finset.univ.val =
        {(mp : ℂ), (mm : ℂ)} := by
      rw [← hroots]
      simpa [Function.comp_def] using hM_herm.roots_charpoly_eq_eigenvalues.symm
    calc ∏ i : Fin 2, (X - C (((hM_herm.eigenvalues i) ^ (1 / p) : ℝ) : ℂ))
        = (Multiset.map (fun z : ℂ => X - C ((z.re ^ (1 / p) : ℝ) : ℂ))
            (Multiset.map (fun i : Fin 2 => (hM_herm.eigenvalues i : ℂ)) Finset.univ.val)).prod := by
          rw [Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
      _ = (Multiset.map (fun z : ℂ => X - C ((z.re ^ (1 / p) : ℝ) : ℂ))
            {(mp : ℂ), (mm : ℂ)}).prod := by rw [heigs]
      _ = (X - C (lp : ℂ)) * (X - C (lm : ℂ)) := by simp [lp, lm, mp, mm]
  unfold symModulusSchattenNorm
  rw [sum_eigenvalues_fin2_of_charpoly (symModulus_isHermitian p Z) hcpS (fun x => x ^ q)]

/-- 初等凹性下界：对 $q \ge 1$ 与 $x \in [0, 1]$，有 $(1 + x)^{1/q} \ge 1 + \frac{x}{2q}$。
Elementary concavity bound: $(1 + x)^{1/q} \ge 1 + x / (2q)$ for $q \ge 1$ and $x \in [0, 1]$. -/
lemma one_add_rpow_ge_linear {q x : ℝ} (hq : 1 ≤ q) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + x / (2 * q) ≤ (1 + x) ^ (1 / q) := by
  have hqpos : 0 < q := by linarith
  have hinv_le : 1 / q ≤ 1 := by rw [div_le_one hqpos]; exact hq
  have hinv_nonneg : 0 ≤ 1 / q := by positivity
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ => u ^ (1 / q)) :=
    Real.concaveOn_rpow hinv_nonneg hinv_le
  have h1 : (1 - x) * (1 : ℝ) ^ (1 / q) + x * (2 : ℝ) ^ (1 / q) ≤
      ((1 - x) * 1 + x * 2) ^ (1 / q) := by
    have := hconc.2 (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by norm_num : (2 : ℝ) ∈ Set.Ici 0)
      (by linarith : 0 ≤ 1 - x) hx0 (by ring : (1 - x) + x = 1)
    simpa [smul_eq_mul] using this
  have hlin : (1 - x) * 1 + x * 2 = 1 + x := by ring
  rw [hlin, Real.one_rpow, mul_one] at h1
  have h2 : 1 + 1 / (2 * q) ≤ (2 : ℝ) ^ (1 / q) := by
    have hbase : 0 ≤ 1 + 1 / (2 * q) := by positivity
    rw [← Real.rpow_le_rpow_iff hbase (Real.rpow_nonneg (by norm_num) _) hqpos,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hqpos.ne', Real.rpow_one]
    have hexp : (1 + 1 / (2 * q)) ^ q ≤ Real.exp (1 / 2) := by
      have hle : 1 + 1 / (2 * q) ≤ Real.exp (1 / (2 * q)) := by
        linarith [Real.add_one_le_exp (1 / (2 * q))]
      calc (1 + 1 / (2 * q)) ^ q
          ≤ (Real.exp (1 / (2 * q))) ^ q := Real.rpow_le_rpow hbase hle hqpos.le
        _ = Real.exp (1 / (2 * q) * q) := (Real.exp_mul _ _).symm
        _ = Real.exp (1 / 2) := by congr 1; field_simp [hqpos.ne']
    have hexp2 : Real.exp (1 / 2) ≤ 2 := by
      rw [← sq_le_sq₀ (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    exact hexp.trans hexp2
  have hmul : x * (1 + 1 / (2 * q)) ≤ x * (2 : ℝ) ^ (1 / q) :=
    mul_le_mul_of_nonneg_left h2 hx0
  have hrew : 1 - x + x * (1 + 1 / (2 * q)) = 1 + x / (2 * q) := by ring
  linarith

/-- **定理 2（Schatten $q$-范数失效定理）**：
对任意 $n \ge 2$、$1 \le q < \infty$ 与 $p > 2q$，存在 $X, Y \in \mathbb{M}_n(\mathbb{C})$ 使得
$$\bigl\||X + Y|_{p,\mathrm{sym}}\bigr\|_q > \bigl\||X|_{p,\mathrm{sym}}\bigr\|_q + \bigl\||Y|_{p,\mathrm{sym}}\bigr\|_q.$$
**Theorem 2 (Failure of Schatten $q$-norms for $p > 2q$)**: For all $n \ge 2$, $q \ge 1$, and
$p > 2q$, the Schatten $q$-norm of the power-mean symmetric modulus fails the triangle inequality. -/
theorem schattenNorm_triangle_fails_of_gt_two_mul {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hq : 1 ≤ q) (hp : 2 * q < p) :
    ¬ SatisfiesTriangleIneq (symModulusSchattenNorm (n := n) p q) := by
  have hqpos : 0 < q := by linarith
  have hppos : 0 < p := by linarith
  set C : ℝ := 2 * q * (2 : ℝ) ^ (1 / q - 1 / p) * (6 : ℝ) ^ (q / p)
  have hCpos : 0 < C := by positivity
  have hexp_pos : 0 < 1 - 2 * q / p := by
    rw [sub_pos, div_lt_one hppos]; exact hp
  set t : ℝ := min 1 ((2 * C) ^ (-(1 / (1 - 2 * q / p))))
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_pow_lt : t ^ (1 - 2 * q / p) < 1 / C := by
    have hle : t ≤ (2 * C) ^ (-(1 / (1 - 2 * q / p))) := min_le_right _ _
    have h1 : t ^ (1 - 2 * q / p) ≤ ((2 * C) ^ (-(1 / (1 - 2 * q / p)))) ^ (1 - 2 * q / p) :=
      Real.rpow_le_rpow ht_pos.le hle hexp_pos.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * C),
      neg_mul, one_div_mul_cancel hexp_pos.ne', Real.rpow_neg_one] at h1
    have h2 : (2 * C)⁻¹ < 1 / C := by
      rw [one_div, inv_lt_inv₀ (by positivity) hCpos]; linarith
    exact lt_of_le_of_lt h1 h2
  intro htri
  have hspec := htri (embed2 hn matE11) (embed2 hn (matTE12 t))
  rw [← embed2_add,
    symModulusSchattenNorm_embed2 hn hppos hqpos,
    symModulusSchattenNorm_embed2 hn hppos hqpos,
    symModulusSchattenNorm_embed2 hn hppos hqpos,
    symModulusSchattenNorm_matE11 hppos hqpos,
    symModulusSchattenNorm_matTE12 hppos hqpos ht_pos.le,
    symModulusSchattenNorm_sum_eq hppos ht_pos] at hspec
  set s := Real.sqrt (1 + t ^ 2)
  set lp := (((1 + t ^ 2) ^ (p / 2) / 2) * (1 + 1 / s)) ^ (1 / p)
  set lm := (((1 + t ^ 2) ^ (p / 2) / 2) * (1 - 1 / s)) ^ (1 / p)
  have h1t : 1 ≤ 1 + t ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by linarith)
  have hs_ge1 : 1 ≤ s := by
    rw [← sq_le_sq₀ zero_le_one hs_pos.le, one_pow, hs_sq]; exact h1t
  have hs_lt2 : s < 2 := by
    rw [← sq_lt_sq₀ hs_pos.le (by norm_num : (0 : ℝ) ≤ 2), hs_sq]
    nlinarith
  have hdiv : (1 + t ^ 2) ^ (p / 2) / s = (1 + t ^ 2) ^ ((p - 1) / 2) := by
    have hs_rpow : s = (1 + t ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    rw [hs_rpow, ← Real.rpow_sub (by linarith : 0 < 1 + t ^ 2)]
    congr 1; ring
  -- 下界 1：lp ≥ 1
  have hlp_ge1 : 1 ≤ lp := by
    have hinner : 1 ≤ ((1 + t ^ 2) ^ (p / 2) / 2) * (1 + 1 / s) := by
      have hp1 : 1 ≤ (1 + t ^ 2) ^ ((p - 1) / 2) := Real.one_le_rpow h1t (by linarith)
      have hp2 : 1 ≤ (1 + t ^ 2) ^ (p / 2) := Real.one_le_rpow h1t (by positivity)
      have hrewrite : ((1 + t ^ 2) ^ (p / 2) / 2) * (1 + 1 / s) =
          ((1 + t ^ 2) ^ (p / 2) + (1 + t ^ 2) ^ (p / 2) / s) / 2 := by ring
      rw [hrewrite, hdiv]
      linarith
    simpa [lp] using Real.one_le_rpow hinner (by positivity : 0 ≤ 1 / p)
  -- 下界 2：lm > 6^(-1/p) * t^(2/p)
  have hlm_gt : (6 : ℝ) ^ (-(1 / p)) * t ^ (2 / p) < lm := by
    have hrat : 1 - 1 / s = t ^ 2 / (s * (s + 1)) := by
      field_simp [hs_pos.ne', (by linarith : s + 1 ≠ 0)]
      nlinarith [hs_sq]
    have hinner_eq : ((1 + t ^ 2) ^ (p / 2) / 2) * (1 - 1 / s) =
        ((1 + t ^ 2) ^ ((p - 1) / 2) / (2 * (s + 1))) * t ^ 2 := by
      rw [hrat, ← hdiv]
      field_simp [hs_pos.ne', (by linarith : s + 1 ≠ 0)]
    have hinner_gt : (6 : ℝ)⁻¹ * t ^ 2 < ((1 + t ^ 2) ^ (p / 2) / 2) * (1 - 1 / s) := by
      rw [hinner_eq]
      have hnum : 1 ≤ (1 + t ^ 2) ^ ((p - 1) / 2) := Real.one_le_rpow h1t (by linarith)
      have hden : 2 * (s + 1) < 6 := by linarith
      have hfrac : (6 : ℝ)⁻¹ < (1 + t ^ 2) ^ ((p - 1) / 2) / (2 * (s + 1)) := by
        rw [← one_div, div_lt_div_iff₀ (by norm_num) (by linarith)]
        linarith
      exact mul_lt_mul_of_pos_right hfrac (by positivity)
    have hrpow_lt := Real.rpow_lt_rpow (by positivity) hinner_gt (by positivity : 0 < 1 / p)
    have hlhs : ((6 : ℝ)⁻¹ * t ^ 2) ^ (1 / p) = (6 : ℝ) ^ (-(1 / p)) * t ^ (2 / p) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg t),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 6),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6),
        ← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
      congr 2; ring
    rwa [hlhs] at hrpow_lt
  set x : ℝ := (6 : ℝ) ^ (-(q / p)) * t ^ (2 * q / p)
  have hx_pos : 0 < x := by positivity
  have hx_le_one : x ≤ 1 := by
    have h6 : (6 : ℝ) ^ (-(q / p)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
    have htq : t ^ (2 * q / p) ≤ 1 := Real.rpow_le_one ht_pos.le ht_le_one (by positivity)
    calc x = (6 : ℝ) ^ (-(q / p)) * t ^ (2 * q / p) := rfl
      _ ≤ 1 * 1 := mul_le_mul h6 htq (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hx_lt_lmq : x < lm ^ q := by
    have hpow := Real.rpow_lt_rpow (by positivity) hlm_gt hqpos
    have hlhs : ((6 : ℝ) ^ (-(1 / p)) * t ^ (2 / p)) ^ q = x := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6),
        ← Real.rpow_mul ht_pos.le]
      simp only [x]; congr 2 <;> ring
    rwa [hlhs] at hpow
  have hlpq_ge1 : 1 ≤ lp ^ q := Real.one_le_rpow hlp_ge1 hqpos.le
  have hsum_gt : 1 + x < lp ^ q + lm ^ q := by linarith
  have hnorm_gt : (1 + x) ^ (1 / q) < (lp ^ q + lm ^ q) ^ (1 / q) :=
    Real.rpow_lt_rpow (by linarith) hsum_gt (by positivity)
  have hconc := one_add_rpow_ge_linear hq hx_pos.le hx_le_one
  have hstrict : (2 : ℝ) ^ (1 / q - 1 / p) * t < x / (2 * q) := by
    have hrew : x / (2 * q) = ((2 : ℝ) ^ (1 / q - 1 / p) / C) * t ^ (2 * q / p) := by
      simp only [x, C]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
      field_simp [hqpos.ne', (by positivity : (2 : ℝ) ^ (1 / q - 1 / p) ≠ 0),
        (by positivity : (6 : ℝ) ^ (q / p) ≠ 0)]
    rw [hrew]
    have ht_split : t = t ^ (1 - 2 * q / p) * t ^ (2 * q / p) := by
      rw [← Real.rpow_add ht_pos]; ring_nf; rw [Real.rpow_one]
    conv_lhs => rw [ht_split]
    have hmul : (2 : ℝ) ^ (1 / q - 1 / p) * t ^ (1 - 2 * q / p) <
        (2 : ℝ) ^ (1 / q - 1 / p) / C := by
      have h1 : (2 : ℝ) ^ (1 / q - 1 / p) * t ^ (1 - 2 * q / p) <
          (2 : ℝ) ^ (1 / q - 1 / p) * (1 / C) :=
        mul_lt_mul_of_pos_left ht_pow_lt (by positivity)
      simpa [div_eq_mul_inv] using h1
    calc (2 : ℝ) ^ (1 / q - 1 / p) * (t ^ (1 - 2 * q / p) * t ^ (2 * q / p))
        = ((2 : ℝ) ^ (1 / q - 1 / p) * t ^ (1 - 2 * q / p)) * t ^ (2 * q / p) := by ring
      _ < ((2 : ℝ) ^ (1 / q - 1 / p) / C) * t ^ (2 * q / p) :=
          mul_lt_mul_of_pos_right hmul (by positivity)
  linarith

/-- **推论（迹范数在一切 $p > 2$ 时失效）**：
对任意 $n \ge 2$ 与 $p > 2$，迹范数泛函 $X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_1$ 在 $\mathbb{M}_n(\mathbb{C})$ 上不满足三角不等式。
**Corollary (Trace norm fails for all $p > 2$)**. -/
theorem traceNorm_triangle_fails_of_gt_two {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 < p) :
    ¬ SatisfiesTriangleIneq (symModulusTraceNorm (n := n) p) :=
  schattenNorm_triangle_fails_of_gt_two_mul hn le_rfl (by linarith)

end RankOneCounterexample

end BourinZhangConj87
