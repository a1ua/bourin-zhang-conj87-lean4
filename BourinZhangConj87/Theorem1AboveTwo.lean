import BourinZhangConj87.Theorem1BelowTwo
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Asymptotics.Defs

/-!
# 定理 1（情形 B：$p > 2$）：算子范数三角不等式失效
# Theorem 1 (Case B: $p > 2$): Failure of the Operator-Norm Triangle Inequality

本文件证明：对任意维数 $n \ge 2$ 与任意 $p > 2$，幂平均对称模的算子范数泛函
$X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$ 在 $\mathbb{M}_n(\mathbb{C})$ 上不满足三角不等式。

This file proves that for every $n \ge 2$ and every $p > 2$, the operator-norm functional
$X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$ fails the triangle inequality on $\mathbb{M}_n(\mathbb{C})$.

## 证明思路 / Proof Idea
取反对角矩阵 $X = \begin{pmatrix} 0 & 1 \\ b & 0 \end{pmatrix}$（$b \in (0, 1)$）与微小旋转矩阵
$Y = \varepsilon R(\theta) = \varepsilon \begin{pmatrix} \cos\theta & \sin\theta \\ -\sin\theta & \cos\theta \end{pmatrix}$。
由于 $Z(\varepsilon) = X + Y$ 具有等对角元，故 $Z Z^* = J (Z^* Z) J$（其中 $J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$），
由二次 Lagrange 插值与 Hadamard 对角化（`l2_opNorm_psdRpow_symm2`）精确算得 $\bigl\||Z(\varepsilon)|_{p,\mathrm{sym}}\bigr\|_\infty$。
对 $\varepsilon$ 在 $0^+$ 求右导数并选取最优转角 $\theta$，右导数最大值满足精确渐近公式
$$S(p, 1 - \delta)^2 = 1 + \frac{(p-1)(p-2)}{12}\delta^2 + o(\delta^2) \qquad (\delta \to 0^+).$$
对一切 $p > 2$，$\frac{(p-1)(p-2)}{12} > 0$，故取充分小的 $\delta > 0$（使 $S(p, 1-\delta) > 1$）与充分小的
$\varepsilon > 0$，即得 $\bigl\||X + Y|_{p,\mathrm{sym}}\bigr\|_\infty > \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty + \bigl\||Y|_{p,\mathrm{sym}}\bigr\|_\infty$。

Take the anti-diagonal matrix $X = \begin{pmatrix} 0 & 1 \\ b & 0 \end{pmatrix}$ ($b \in (0, 1)$) perturbed by
a small rotation $Y = \varepsilon R(\theta)$. Because $Z(\varepsilon) = X + Y$ has equal diagonal entries,
$Z Z^* = J (Z^* Z) J$ with $J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, allowing an exact formula
for $\bigl\||Z(\varepsilon)|_{p,\mathrm{sym}}\bigr\|_\infty$ via quadratic Lagrange interpolation and Hadamard
diagonalization (`l2_opNorm_psdRpow_symm2`). Optimizing the right derivative at $\varepsilon = 0^+$ over $\theta$
yields the sharp asymptotic $S(p, 1-\delta)^2 = 1 + \frac{(p-1)(p-2)}{12}\delta^2 + o(\delta^2)$ ($\delta \to 0^+$),
which strictly exceeds $1$ for all $p > 2$ and small $\delta > 0$, breaking subadditivity for small $\varepsilon > 0$.
-/

open Matrix Complex Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace BourinZhangConj87

section SecondOrderExpansion

/-- 通用二阶 Taylor 展开引理（由中值定理）：
若 $f(0) = a_0$、$f'(t) = f_1(t)$ 在 $[0, r]$ 上成立、$f_1(0) = a_1$ 且 $f_1'(0) = 2 a_2$，则
$(f(t) - (a_0 + a_1 t + a_2 t^2)) / t^2 \to 0$（$t \to 0^+$）。
Elementary 2nd-order Taylor limit via the Mean Value Theorem. -/
lemma tendsto_sub_quad_div_sq {f f1 : ℝ → ℝ} {a0 a1 a2 r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = a0) (hf1_0 : f1 0 = a1)
    (hdf : ∀ t ∈ Set.Icc (0 : ℝ) r, HasDerivAt f (f1 t) t)
    (hdf1 : HasDerivAt f1 (2 * a2) 0) :
    Tendsto (fun t : ℝ => (f t - (a0 + a1 * t + a2 * t ^ 2)) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have htend1 : Tendsto (fun t : ℝ => (f1 t - (a1 + 2 * a2 * t)) / t) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => (f1 t - f1 0) / t) (𝓝[>] 0) (𝓝 (2 * a2)) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hdf1.tendsto_slope_zero_right
    have hsub : Tendsto (fun t : ℝ => (f1 t - f1 0) / t - 2 * a2) (𝓝[>] 0) (𝓝 (2 * a2 - 2 * a2)) :=
      h.sub tendsto_const_nhds
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := ne_of_gt ht
    rw [hf1_0]; field_simp [htne]; ring
  rw [Metric.tendsto_nhds] at htend1 ⊢
  intro ε hε
  have h1 := htend1 ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1 ⊢
  obtain ⟨δ, hδpos, hδ⟩ := h1
  refine ⟨min δ r, lt_min hδpos hr, fun t ht_dist ht_pos => ?_⟩
  have ht0 : 0 < t := ht_pos
  have ht_lt_min : t < min δ r := by
    simpa [Real.dist_eq, sub_zero, abs_of_pos ht0] using ht_dist
  have ht_lt_r : t < r := lt_of_lt_of_le ht_lt_min (min_le_right _ _)
  have ht_lt_δ : t < δ := lt_of_lt_of_le ht_lt_min (min_le_left _ _)
  let R : ℝ → ℝ := fun x => f x - (a0 + a1 * x + a2 * x ^ 2)
  let R' : ℝ → ℝ := fun x => f1 x - (a1 + 2 * a2 * x)
  have hR0 : R 0 = 0 := by simp [R, hf0]
  have hdR : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt R (R' x) x := by
    intro x hx
    have hf' := hdf x ⟨hx.1, hx.2.trans ht_lt_r.le⟩
    have hq : HasDerivAt (fun y : ℝ => a0 + a1 * y + a2 * y ^ 2) (a1 + 2 * a2 * x) x := by
      have h1' : HasDerivAt (fun y : ℝ => a0 + a1 * y) a1 x := by
        simpa using ((hasDerivAt_id' x).const_mul a1).const_add a0
      have h2' : HasDerivAt (fun y : ℝ => a2 * y ^ 2) (2 * a2 * x) x := by
        have h := ((hasDerivAt_id' x).fun_pow 2).const_mul a2
        have hv : a2 * (((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1) = 2 * a2 * x := by norm_num; ring
        rwa [hv] at h
      exact h1'.fun_add h2'
    exact hf'.fun_sub hq
  have hcont : ContinuousOn R (Set.Icc 0 t) := fun x hx =>
    (hdR x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope R R' ht0 hcont
    (fun x hx => hdR x ⟨hx.1.le, hx.2.le⟩)
  have hξ_dist : dist ξ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
    exact hξ.2.trans ht_lt_δ
  have hR'_lt : |R' ξ / ξ| < ε := by
    have hmem : dist ((f1 ξ - (a1 + 2 * a2 * ξ)) / ξ) 0 < ε := hδ hξ_dist hξ.1
    rw [Real.dist_eq, sub_zero] at hmem
    exact hmem
  have hRt_eq : R t = R' ξ * t := by
    rw [hR0, sub_zero, sub_zero] at hslope
    have := congr_arg (· * t) hslope
    simpa [div_mul_cancel₀ _ ht0.ne'] using this.symm
  rw [Real.dist_eq, sub_zero]
  have hdiv_eq : (f t - (a0 + a1 * t + a2 * t ^ 2)) / t ^ 2 = (R' ξ / ξ) * (ξ / t) := by
    change R t / t ^ 2 = (R' ξ / ξ) * (ξ / t)
    rw [hRt_eq]
    field_simp [ht0.ne', hξ.1.ne']
  rw [hdiv_eq, abs_mul, abs_of_pos (div_pos hξ.1 ht0)]
  have hξ_le : ξ / t ≤ 1 := (div_le_one ht0).mpr hξ.2.le
  calc |R' ξ / ξ| * (ξ / t) ≤ |R' ξ / ξ| * 1 :=
        mul_le_mul_of_nonneg_left hξ_le (abs_nonneg _)
    _ = |R' ξ / ξ| := mul_one _
    _ < ε := hR'_lt

/-- 三阶 Taylor 展开除以 $t$ 的二阶余项引理（针对 $(1 - (1-t)^p)/(pt)$）：
若 $g(0)=0$、$g'(t)=g_1(t)$、$g_1(0)=b_1$、$g_1'(t)=g_2(t)$、$g_2(0)=2 b_2$、$g_2'(0)=6 b_3$，则
$(g(t)/t - (b_1 + b_2 t + b_3 t^2)) / t^2 \to 0$（$t \to 0^+$）。
3rd-order Taylor limit divided by $t$. -/
lemma tendsto_div_t_sub_quad_div_sq {g g1 g2 : ℝ → ℝ} {b1 b2 b3 r : ℝ} (hr : 0 < r)
    (hg0 : g 0 = 0) (hg1_0 : g1 0 = b1) (hg2_0 : g2 0 = 2 * b2)
    (hdg : ∀ t ∈ Set.Icc (0 : ℝ) r, HasDerivAt g (g1 t) t)
    (hdg1 : ∀ t ∈ Set.Icc (0 : ℝ) r, HasDerivAt g1 (g2 t) t)
    (hdg2 : HasDerivAt g2 (6 * b3) 0) :
    Tendsto (fun t : ℝ => (g t / t - (b1 + b2 * t + b3 * t ^ 2)) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have htend1 : Tendsto (fun t : ℝ => (g1 t - (b1 + 2 * b2 * t + 3 * b3 * t ^ 2)) / t ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hdg2' : HasDerivAt g2 (2 * (3 * b3)) 0 := by
      rw [show (2 : ℝ) * (3 * b3) = 6 * b3 by ring]; exact hdg2
    have h := tendsto_sub_quad_div_sq hr hg1_0 hg2_0 hdg1 hdg2'
    simpa [mul_assoc] using h
  rw [Metric.tendsto_nhds] at htend1 ⊢
  intro ε hε
  have h1 := htend1 ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1 ⊢
  obtain ⟨δ, hδpos, hδ⟩ := h1
  refine ⟨min δ r, lt_min hδpos hr, fun t ht_dist ht_pos => ?_⟩
  have ht0 : 0 < t := ht_pos
  have ht_lt_min : t < min δ r := by
    simpa [Real.dist_eq, sub_zero, abs_of_pos ht0] using ht_dist
  have ht_lt_r : t < r := lt_of_lt_of_le ht_lt_min (min_le_right _ _)
  have ht_lt_δ : t < δ := lt_of_lt_of_le ht_lt_min (min_le_left _ _)
  let R : ℝ → ℝ := fun x => g x - (b1 * x + b2 * x ^ 2 + b3 * x ^ 3)
  let R' : ℝ → ℝ := fun x => g1 x - (b1 + 2 * b2 * x + 3 * b3 * x ^ 2)
  have hR0 : R 0 = 0 := by simp [R, hg0]
  have hdR : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt R (R' x) x := by
    intro x hx
    have hg' := hdg x ⟨hx.1, hx.2.trans ht_lt_r.le⟩
    have hp : HasDerivAt (fun y : ℝ => b1 * y + b2 * y ^ 2 + b3 * y ^ 3)
        (b1 + 2 * b2 * x + 3 * b3 * x ^ 2) x := by
      have h1' : HasDerivAt (fun y : ℝ => b1 * y) b1 x := by
        simpa using (hasDerivAt_id' x).const_mul b1
      have h2' : HasDerivAt (fun y : ℝ => b2 * y ^ 2) (2 * b2 * x) x := by
        have h := ((hasDerivAt_id' x).fun_pow 2).const_mul b2
        have hv : b2 * (((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1) = 2 * b2 * x := by norm_num; ring
        rwa [hv] at h
      have h3' : HasDerivAt (fun y : ℝ => b3 * y ^ 3) (3 * b3 * x ^ 2) x := by
        have h := ((hasDerivAt_id' x).fun_pow 3).const_mul b3
        have hv : b3 * (((3 : ℕ) : ℝ) * x ^ (3 - 1) * 1) = 3 * b3 * x ^ 2 := by norm_num; ring
        rwa [hv] at h
      exact (h1'.fun_add h2').fun_add h3'
    exact hg'.fun_sub hp
  have hcont : ContinuousOn R (Set.Icc 0 t) := fun x hx =>
    (hdR x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope R R' ht0 hcont
    (fun x hx => hdR x ⟨hx.1.le, hx.2.le⟩)
  have hξ_dist : dist ξ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
    exact hξ.2.trans ht_lt_δ
  have hR'_lt : |R' ξ / ξ ^ 2| < ε := by
    have hmem : dist ((g1 ξ - (b1 + 2 * b2 * ξ + 3 * b3 * ξ ^ 2)) / ξ ^ 2) 0 < ε :=
      hδ hξ_dist hξ.1
    rw [Real.dist_eq, sub_zero] at hmem
    exact hmem
  have hRt_eq : R t = R' ξ * t := by
    rw [hR0, sub_zero, sub_zero] at hslope
    have := congr_arg (· * t) hslope
    simpa [div_mul_cancel₀ _ ht0.ne'] using this.symm
  rw [Real.dist_eq, sub_zero]
  have hdiv_eq : (g t / t - (b1 + b2 * t + b3 * t ^ 2)) / t ^ 2 =
      (R' ξ / ξ ^ 2) * (ξ / t) ^ 2 := by
    have hnum : g t / t - (b1 + b2 * t + b3 * t ^ 2) = R t / t := by
      simp only [R]; field_simp [ht0.ne']
    rw [hnum, hRt_eq]
    field_simp [ht0.ne', hξ.1.ne']
  rw [hdiv_eq, abs_mul, abs_of_nonneg (sq_nonneg (ξ / t))]
  have hξ_le : (ξ / t) ^ 2 ≤ 1 := by
    have hle : ξ / t ≤ 1 := (div_le_one ht0).mpr hξ.2.le
    nlinarith [div_nonneg hξ.1.le ht0.le]
  calc |R' ξ / ξ ^ 2| * (ξ / t) ^ 2 ≤ |R' ξ / ξ ^ 2| * 1 :=
        mul_le_mul_of_nonneg_left hξ_le (abs_nonneg _)
    _ = |R' ξ / ξ ^ 2| := mul_one _
    _ < ε := hR'_lt

end SecondOrderExpansion

section MatrixFamilyAboveTwo

/-- 反对角矩阵 $X(b) = \begin{pmatrix} 0 & 1 \\ b & 0 \end{pmatrix}$。 -/
def matAnti (b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (1 : ℂ); (b : ℂ), 0]

/-- $2 \times 2$ 旋转矩阵 $R(\theta) = \begin{pmatrix} \cos\theta & \sin\theta \\ -\sin\theta & \cos\theta \end{pmatrix}$。 -/
noncomputable def matRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), (Real.sin θ : ℂ); -(Real.sin θ : ℂ), (Real.cos θ : ℂ)]

/-- 置换反射酉矩阵 $J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$。 -/
def swapFlip2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![(0 : ℂ), 1; 1, 0], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma swapFlip2_conj_symm2 (d1 d2 o : ℂ) :
    (swapFlip2 : Matrix (Fin 2) (Fin 2) ℂ) * !![d1, o; o, d2] *
      (swapFlip2 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![d2, o; o, d1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapFlip2, Matrix.mul_apply, Fin.sum_univ_two]

lemma symModulusOpNorm_matAnti {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b) :
    symModulusOpNorm p (matAnti b) = ((1 + b ^ p) / 2) ^ (1 / p) := by
  have h1 : (matAnti b)ᴴ * matAnti b = diagonal ![((b ^ 2 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matAnti, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have h2 : matAnti b * (matAnti b)ᴴ = diagonal ![((1 : ℝ) : ℂ), ((b ^ 2 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matAnti, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hbp : (b ^ 2) ^ (p / 2) = b ^ p := by
    rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb]; congr 1; push_cast; ring
  have hd_pow : ∀ x y : ℝ, psdRpow (p / 2) (diagonal ![(x : ℂ), (y : ℂ)]) =
      diagonal ![((x ^ (p / 2) : ℝ) : ℂ), ((y ^ (p / 2) : ℝ) : ℂ)] := fun x y => by
    have hEq : (diagonal ![(x : ℂ), (y : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
        diagonal (fun i : Fin 2 => ((![x, y] i : ℝ) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hEq, psdRpow_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  unfold symModulusOpNorm symModulus
  rw [h1, h2, hd_pow (b ^ 2) 1, hd_pow 1 (b ^ 2), Real.one_rpow, hbp]
  have havg : (1 / 2 : ℝ) •
      (diagonal ![((b ^ p : ℝ) : ℂ), ((1 : ℝ) : ℂ)] +
       diagonal ![((1 : ℝ) : ℂ), ((b ^ p : ℝ) : ℂ)]) =
      ((((1 + b ^ p) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring
  rw [havg, psdRpow_smul_one]
  set v : ℝ := ((1 + b ^ p) / 2) ^ (1 / p)
  have hv : 0 ≤ v := Real.rpow_nonneg (div_nonneg (by positivity) (by norm_num)) _
  have hdiag : ((v : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = diagonal ![(v : ℂ), (v : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, l2_opNorm_diagonal_fin2, abs_of_nonneg hv, max_self]

lemma symModulusOpNorm_smul_matRot {p θ ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) :
    symModulusOpNorm p ((ε : ℂ) • matRot θ) = ε := by
  have hcs : ((Real.cos θ : ℝ) : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 = 1 := by
    norm_cast; exact Real.cos_sq_add_sin_sq θ
  have h1 : ((ε : ℂ) • matRot θ)ᴴ * ((ε : ℂ) • matRot θ) =
      ((ε ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matRot, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · linear_combination (ε : ℂ) ^ 2 * hcs
    · ring
    · ring
    · linear_combination (ε : ℂ) ^ 2 * hcs
  have h2 : ((ε : ℂ) • matRot θ) * ((ε : ℂ) • matRot θ)ᴴ =
      ((ε ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matRot, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · linear_combination (ε : ℂ) ^ 2 * hcs
    · ring
    · ring
    · linear_combination (ε : ℂ) ^ 2 * hcs
  unfold symModulusOpNorm symModulus
  rw [h1, h2, psdRpow_smul_one]
  have havg : (1 / 2 : ℝ) •
      ((((ε ^ 2) ^ (p / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
       (((ε ^ 2) ^ (p / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((((ε ^ 2) ^ (p / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring
  rw [havg, psdRpow_smul_one]
  have hpow : ((ε ^ 2) ^ (p / 2)) ^ (1 / p) = ε := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε, ← Real.rpow_mul hε]
    have hexp : ((2 : ℕ) : ℝ) * (p / 2) * (1 / p) = 1 := by push_cast; field_simp [hp.ne']
    rw [hexp, Real.rpow_one]
  rw [hpow]
  have hdiag : ((ε : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = diagonal ![(ε : ℂ), (ε : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, l2_opNorm_diagonal_fin2, abs_of_nonneg hε, max_self]

/-- 扰动后 $Z(\varepsilon) = X(b) + \varepsilon R(\theta)$ 的精确算子范数表达式。 -/
noncomputable def zDisc (b θ ε : ℝ) : ℝ :=
  Real.sqrt (((1 + b) * (1 - b + 2 * ε * Real.sin θ)) ^ 2 +
    4 * (ε * Real.cos θ * (1 + b)) ^ 2)

noncomputable def zTr (b θ ε : ℝ) : ℝ :=
  2 * (ε * Real.cos θ) ^ 2 + (1 + ε * Real.sin θ) ^ 2 + (b - ε * Real.sin θ) ^ 2

noncomputable def zS1 (b θ ε : ℝ) : ℝ := (zTr b θ ε + zDisc b θ ε) / 2
noncomputable def zS2 (b θ ε : ℝ) : ℝ := (zTr b θ ε - zDisc b θ ε) / 2

noncomputable def zNormPow (p b θ ε : ℝ) : ℝ :=
  ((zS1 b θ ε) ^ (p / 2) + (zS2 b θ ε) ^ (p / 2)) / 2 +
    ε * Real.cos θ * (1 + b) * ((zS1 b θ ε) ^ (p / 2) - (zS2 b θ ε) ^ (p / 2)) / zDisc b θ ε

noncomputable def zNorm (p b θ ε : ℝ) : ℝ :=
  (zNormPow p b θ ε) ^ (1 / p)

lemma symModulusOpNorm_add_matRot {p b θ ε : ℝ} (hp : 0 < p)
    (hb0 : 0 < b) (hb1 : b < 1) (hcos : 0 < Real.cos θ) (hsin : 0 < Real.sin θ)
    (hε0 : 0 < ε) (hε_small : ε < b / 2) :
    symModulusOpNorm p (matAnti b + (ε : ℂ) • matRot θ) = zNorm p b θ ε := by
  set Z : Matrix (Fin 2) (Fin 2) ℂ := matAnti b + (ε : ℂ) • matRot θ
  set c := ε * Real.cos θ
  set α := 1 + ε * Real.sin θ
  set β := b - ε * Real.sin θ
  have hc_pos : 0 < c := mul_pos hε0 hcos
  have hβ_pos : 0 < β := by
    have : Real.sin θ ≤ 1 := Real.sin_le_one θ
    nlinarith
  have hα_gt_β : β < α := by nlinarith
  have hZ : Z = !![(c : ℂ), (α : ℂ); (β : ℂ), (c : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z, matAnti, matRot, c, α, β] <;> ring
  have hαβ_sum : α + β = 1 + b := by simp only [α, β]; ring
  have hαβ_diff : α ^ 2 - β ^ 2 = (1 + b) * (1 - b + 2 * ε * Real.sin θ) := by
    simp only [α, β]; ring
  have hA : Zᴴ * Z = !![((c ^ 2 + β ^ 2 : ℝ) : ℂ), ((c * (1 + b) : ℝ) : ℂ);
                        ((c * (1 + b) : ℝ) : ℂ), ((c ^ 2 + α ^ 2 : ℝ) : ℂ)] := by
    rw [hZ]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, sq] <;> norm_cast <;> nlinarith [hαβ_sum]
  have hconj : Z * Zᴴ = (swapFlip2 : Matrix (Fin 2) (Fin 2) ℂ) * (Zᴴ * Z) *
      (swapFlip2 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    rw [hA, hZ]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [swapFlip2, Matrix.mul_apply, Fin.sum_univ_two, sq] <;> norm_cast <;> nlinarith [hαβ_sum]
  have hdisc_pos : 0 < zDisc b θ ε := by
    unfold zDisc
    refine Real.sqrt_pos.mpr ?_
    have h1 : 0 < (1 + b) * (1 - b + 2 * ε * Real.sin θ) := by nlinarith
    positivity
  have hdisc_sq : (zDisc b θ ε) ^ 2 =
      ((1 + b) * (1 - b + 2 * ε * Real.sin θ)) ^ 2 + 4 * (c * (1 + b)) ^ 2 := by
    unfold zDisc; exact Real.sq_sqrt (by positivity)
  set l1 := zS1 b θ ε
  set l2 := zS2 b θ ε
  have hl_sub : l1 - l2 = zDisc b θ ε := by simp only [l1, l2, zS1, zS2]; ring
  have hl_ne : l1 ≠ l2 := by intro h; linarith [hl_sub]
  have hl_sum : l1 + l2 = (c ^ 2 + β ^ 2) + (c ^ 2 + α ^ 2) := by
    simp only [l1, l2, zS1, zS2, zTr, c, α, β]; ring
  have hl_prod : l1 * l2 = (c ^ 2 + β ^ 2) * (c ^ 2 + α ^ 2) - (c * (1 + b)) ^ 2 := by
    have h1 : l1 * l2 = ((zTr b θ ε) ^ 2 - (zDisc b θ ε) ^ 2) / 4 := by
      simp only [l1, l2, zS1, zS2]; ring
    rw [h1, hdisc_sq, ← hαβ_diff]
    simp only [zTr, c, α, β]; ring
  have hl2_nonneg : 0 ≤ l2 := by
    have hprod_nonneg : 0 ≤ l1 * l2 := by
      rw [hl_prod]
      have : (c ^ 2 + β ^ 2) * (c ^ 2 + α ^ 2) - (c * (1 + b)) ^ 2 = (c ^ 2 - α * β) ^ 2 := by
        nlinarith [hαβ_sum]
      rw [this]; exact sq_nonneg _
    have hl1_pos : 0 < l1 := by
      simp only [l1, zS1, zTr]; positivity
    exact nonneg_of_mul_nonneg_right hprod_nonneg hl1_pos
  have hpoly : (Zᴴ * Z - (l1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (Zᴴ * Z - (l2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    rw [hA]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_cast
    · linear_combination -((c ^ 2 + β ^ 2) * hl_sum) + hl_prod
    · linear_combination -(c * (1 + b) * hl_sum)
    · linear_combination -(c * (1 + b) * hl_sum)
    · linear_combination -((c ^ 2 + α ^ 2) * hl_sum) + hl_prod
  have hpow1 := psdRpow_eq_lagrange (isHermitian_conjTranspose_mul_self Z) hl_ne hpoly (p / 2)
  have hpow2 : psdRpow (p / 2) (Z * Zᴴ) =
      (swapFlip2 : Matrix (Fin 2) (Fin 2) ℂ) * psdRpow (p / 2) (Zᴴ * Z) *
      (swapFlip2 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    rw [hconj]
    exact psdRpow_conj_unitary (p / 2) swapFlip2 (isHermitian_conjTranspose_mul_self Z)
  set diagVal : ℝ := (l1 ^ (p / 2) + l2 ^ (p / 2)) / 2
  set offVal : ℝ := c * (1 + b) * (l1 ^ (p / 2) - l2 ^ (p / 2)) / zDisc b θ ε
  have havg : (1 / 2 : ℝ) • (psdRpow (p / 2) (Zᴴ * Z) + psdRpow (p / 2) (Z * Zᴴ)) =
      !![(diagVal : ℂ), (offVal : ℂ); (offVal : ℂ), (diagVal : ℂ)] := by
    set a1 : ℝ := (l1 ^ (p / 2) - l2 ^ (p / 2)) / (l1 - l2)
    set a0 : ℝ := (l1 * l2 ^ (p / 2) - l2 * l1 ^ (p / 2)) / (l1 - l2)
    have hpow1_mat : psdRpow (p / 2) (Zᴴ * Z) =
        !![((a1 * (c ^ 2 + β ^ 2) + a0 : ℝ) : ℂ), ((a1 * (c * (1 + b)) : ℝ) : ℂ);
           ((a1 * (c * (1 + b)) : ℝ) : ℂ), ((a1 * (c ^ 2 + α ^ 2) + a0 : ℝ) : ℂ)] := by
      have hpow1' : psdRpow (p / 2) (Zᴴ * Z) =
          (a1 : ℂ) • (Zᴴ * Z) + (a0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := hpow1
      rw [hpow1', hA]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hdiag_id : a1 * ((c ^ 2 + β ^ 2) + (c ^ 2 + α ^ 2)) / 2 + a0 = diagVal := by
      simp only [a1, a0, diagVal]; rw [← hl_sum]; field_simp [sub_ne_zero.mpr hl_ne]; ring
    have hoff_id : a1 * (c * (1 + b)) = offVal := by
      simp only [a1, offVal]; rw [hl_sub]; ring
    have h2inv : (((2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by norm_num
    rw [hpow2, hpow1_mat, swapFlip2_conj_symm2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;>
      rw [← h2inv]
    · exact_mod_cast (by linear_combination hdiag_id :
        (2 : ℝ)⁻¹ * (a1 * (c ^ 2 + β ^ 2)) + (2 : ℝ)⁻¹ * a0 +
          ((2 : ℝ)⁻¹ * (a1 * (c ^ 2 + α ^ 2)) + (2 : ℝ)⁻¹ * a0) = diagVal)
    · exact_mod_cast (by linear_combination hoff_id :
        (2 : ℝ)⁻¹ * (a1 * (c * (1 + b))) + (2 : ℝ)⁻¹ * (a1 * (c * (1 + b))) = offVal)
    · exact_mod_cast (by linear_combination hoff_id :
        (2 : ℝ)⁻¹ * (a1 * (c * (1 + b))) + (2 : ℝ)⁻¹ * (a1 * (c * (1 + b))) = offVal)
    · exact_mod_cast (by linear_combination hdiag_id :
        (2 : ℝ)⁻¹ * (a1 * (c ^ 2 + α ^ 2)) + (2 : ℝ)⁻¹ * a0 +
          ((2 : ℝ)⁻¹ * (a1 * (c ^ 2 + β ^ 2)) + (2 : ℝ)⁻¹ * a0) = diagVal)
  have hoff_nonneg : 0 ≤ offVal := by
    have hdiff_nonneg : 0 ≤ l1 ^ (p / 2) - l2 ^ (p / 2) :=
      sub_nonneg.mpr (Real.rpow_le_rpow hl2_nonneg (by linarith [hl_sub]) (by positivity))
    exact div_nonneg (mul_nonneg (by positivity) hdiff_nonneg) hdisc_pos.le
  have hoff_le_diag : |offVal| ≤ diagVal := by
    rw [abs_of_nonneg hoff_nonneg]
    have hratio : c * (1 + b) / zDisc b θ ε ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hdisc_pos (by norm_num : (0 : ℝ) < 2), one_mul]
      rw [← sq_le_sq₀ (by positivity) hdisc_pos.le, hdisc_sq]
      nlinarith
    have hdiff_nonneg : 0 ≤ l1 ^ (p / 2) - l2 ^ (p / 2) :=
      sub_nonneg.mpr (Real.rpow_le_rpow hl2_nonneg (by linarith [hl_sub]) (by positivity))
    have h1 : offVal ≤ (1 / 2) * (l1 ^ (p / 2) - l2 ^ (p / 2)) := by
      have : offVal = (c * (1 + b) / zDisc b θ ε) * (l1 ^ (p / 2) - l2 ^ (p / 2)) := by
        simp only [offVal]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hratio hdiff_nonneg
    have hl2p : 0 ≤ l2 ^ (p / 2) := Real.rpow_nonneg hl2_nonneg _
    simp only [diagVal]; linarith
  unfold symModulusOpNorm symModulus
  rw [havg, l2_opNorm_psdRpow_symm2 hoff_le_diag (by positivity), abs_of_nonneg hoff_nonneg]
  rfl

/-- 最优一阶斜率平方 $S(p, b)^2$。 -/
noncomputable def slopeFun (p b θ : ℝ) : ℝ :=
  ((1 + b ^ p) / 2) ^ (1 / p - 1) *
    ((1 - b ^ (p - 1)) / 2 * Real.sin θ + (1 - b ^ p) / (p * (1 - b)) * Real.cos θ)

lemma hasDerivAt_zNorm_zero {p b θ : ℝ} (hp : 0 < p) (hb0 : 0 < b) (hb1 : b < 1) :
    zNorm p b θ 0 = ((1 + b ^ p) / 2) ^ (1 / p) ∧
    HasDerivAt (zNorm p b θ) (slopeFun p b θ) 0 := by
  have h1b : 0 < 1 - b := by linarith
  have h1pb : 0 < 1 + b := by linarith
  have h1b2 : 0 < 1 - b ^ 2 := by nlinarith
  have hdisc0 : zDisc b θ 0 = 1 - b ^ 2 := by
    simp only [zDisc, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero]
    rw [show ((1 + b) * (1 - b)) ^ 2 = (1 - b ^ 2) ^ 2 by ring, Real.sqrt_sq h1b2.le]
  have htr0 : zTr b θ 0 = 1 + b ^ 2 := by simp [zTr]
  have hs1_0 : zS1 b θ 0 = 1 := by simp [zS1, htr0, hdisc0]
  have hs2_0 : zS2 b θ 0 = b ^ 2 := by simp [zS2, htr0, hdisc0]
  have hbp : (b ^ 2) ^ (p / 2) = b ^ p := by
    rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb0.le]; congr 1; push_cast; ring
  have hnp0 : zNormPow p b θ 0 = (1 + b ^ p) / 2 := by
    simp [zNormPow, hs1_0, hs2_0, hbp]
  have hn0 : zNorm p b θ 0 = ((1 + b ^ p) / 2) ^ (1 / p) := by
    simp [zNorm, hnp0]
  refine ⟨hn0, ?_⟩
  -- 对 zTr、zDisc、zS1、zS2 在 0 处求导
  have hd_tr : HasDerivAt (zTr b θ) (2 * (1 - b) * Real.sin θ) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => 2 * (ε * Real.cos θ) ^ 2) 0 0 := by
      have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (Real.cos θ)).fun_pow 2).const_mul 2
      have hv : 2 * (((2 : ℕ) : ℝ) * (0 * Real.cos θ) ^ (2 - 1) * (1 * Real.cos θ)) = 0 := by
        norm_num
      rwa [hv] at h
    have h2 : HasDerivAt (fun ε : ℝ => (1 + ε * Real.sin θ) ^ 2) (2 * Real.sin θ) 0 := by
      have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (Real.sin θ)).const_add 1).fun_pow 2
      have hv : ((2 : ℕ) : ℝ) * (1 + 0 * Real.sin θ) ^ (2 - 1) * (1 * Real.sin θ) = 2 * Real.sin θ := by
        norm_num
      rwa [hv] at h
    have h3 : HasDerivAt (fun ε : ℝ => (b - ε * Real.sin θ) ^ 2) (-(2 * b * Real.sin θ)) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) b).fun_sub ((hasDerivAt_id' (0 : ℝ)).mul_const (Real.sin θ))).fun_pow 2
      have hv : ((2 : ℕ) : ℝ) * (b - 0 * Real.sin θ) ^ (2 - 1) * (0 - 1 * Real.sin θ) =
          -(2 * b * Real.sin θ) := by norm_num
      rwa [hv] at h
    have h := (h1.fun_add h2).fun_add h3
    have hv : 0 + 2 * Real.sin θ + -(2 * b * Real.sin θ) = 2 * (1 - b) * Real.sin θ := by ring
    rwa [hv] at h
  have hd_disc : HasDerivAt (zDisc b θ) (2 * (1 + b) * Real.sin θ) 0 := by
    have hlin : HasDerivAt (fun ε : ℝ => (1 + b) * (1 - b + 2 * ε * Real.sin θ))
        (2 * (1 + b) * Real.sin θ) 0 := by
      have h := ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (Real.sin θ)).const_add (1 - b)).const_mul (1 + b)
      have hv : (1 + b) * (2 * 1 * Real.sin θ) = 2 * (1 + b) * Real.sin θ := by ring
      rwa [hv] at h
    have hsq1 : HasDerivAt (fun ε : ℝ => ((1 + b) * (1 - b + 2 * ε * Real.sin θ)) ^ 2)
        (4 * (1 - b ^ 2) * (1 + b) * Real.sin θ) 0 := by
      have h := hlin.fun_pow 2
      have hv : ((2 : ℕ) : ℝ) * ((1 + b) * (1 - b + 2 * 0 * Real.sin θ)) ^ (2 - 1) *
          (2 * (1 + b) * Real.sin θ) = 4 * (1 - b ^ 2) * (1 + b) * Real.sin θ := by
        norm_num; ring
      rwa [hv] at h
    have hsq2 : HasDerivAt (fun ε : ℝ => 4 * (ε * Real.cos θ * (1 + b)) ^ 2) 0 0 := by
      have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const (Real.cos θ)).mul_const (1 + b)).fun_pow 2).const_mul 4
      have hv : 4 * (((2 : ℕ) : ℝ) * (0 * Real.cos θ * (1 + b)) ^ (2 - 1) *
          (1 * Real.cos θ * (1 + b))) = 0 := by norm_num
      rwa [hv] at h
    have hrad := hsq1.fun_add hsq2
    have hrad0 : ((1 + b) * (1 - b + 2 * 0 * Real.sin θ)) ^ 2 +
        4 * (0 * Real.cos θ * (1 + b)) ^ 2 = (1 - b ^ 2) ^ 2 := by ring
    have hsqrt := hrad.sqrt (by rw [hrad0]; positivity)
    have hv : (4 * (1 - b ^ 2) * (1 + b) * Real.sin θ + 0) /
        (2 * Real.sqrt (((1 + b) * (1 - b + 2 * 0 * Real.sin θ)) ^ 2 +
          4 * (0 * Real.cos θ * (1 + b)) ^ 2)) = 2 * (1 + b) * Real.sin θ := by
      rw [hrad0, Real.sqrt_sq h1b2.le]
      field_simp [h1b2.ne']; ring
    rwa [hv] at hsqrt
  have hd_s1 : HasDerivAt (zS1 b θ) (2 * Real.sin θ) 0 := by
    have h := (hd_tr.fun_add hd_disc).div_const 2
    have hv : (2 * (1 - b) * Real.sin θ + 2 * (1 + b) * Real.sin θ) / 2 = 2 * Real.sin θ := by ring
    rwa [hv] at h
  have hd_s2 : HasDerivAt (zS2 b θ) (-(2 * b * Real.sin θ)) 0 := by
    have h := (hd_tr.fun_sub hd_disc).div_const 2
    have hv : (2 * (1 - b) * Real.sin θ - 2 * (1 + b) * Real.sin θ) / 2 = -(2 * b * Real.sin θ) := by
      ring
    rwa [hv] at h
  have hd_s1p : HasDerivAt (fun ε => (zS1 b θ ε) ^ (p / 2)) (p * Real.sin θ) 0 := by
    have h := hd_s1.rpow_const (p := p / 2) (Or.inl (by rw [hs1_0]; norm_num))
    have hv : 2 * Real.sin θ * (p / 2) * zS1 b θ 0 ^ (p / 2 - 1) = p * Real.sin θ := by
      rw [hs1_0, Real.one_rpow]; ring
    rwa [hv] at h
  have hd_s2p : HasDerivAt (fun ε => (zS2 b θ ε) ^ (p / 2)) (-(p * b ^ (p - 1) * Real.sin θ)) 0 := by
    have h := hd_s2.rpow_const (p := p / 2) (Or.inl (by rw [hs2_0]; positivity))
    have hbp1 : (b ^ 2) ^ (p / 2 - 1) * b = b ^ (p - 1) := by
      rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb0.le, ← Real.rpow_add_one hb0.ne']
      congr 1; push_cast; ring
    have hv : -(2 * b * Real.sin θ) * (p / 2) * zS2 b θ 0 ^ (p / 2 - 1) =
        -(p * b ^ (p - 1) * Real.sin θ) := by
      rw [hs2_0]
      calc -(2 * b * Real.sin θ) * (p / 2) * (b ^ 2) ^ (p / 2 - 1)
          = -(p * ((b ^ 2) ^ (p / 2 - 1) * b) * Real.sin θ) := by ring
        _ = -(p * b ^ (p - 1) * Real.sin θ) := by rw [hbp1]
    rwa [hv] at h
  have hd_part1 : HasDerivAt (fun ε => ((zS1 b θ ε) ^ (p / 2) + (zS2 b θ ε) ^ (p / 2)) / 2)
      (p * (1 - b ^ (p - 1)) / 2 * Real.sin θ) 0 := by
    have h := (hd_s1p.fun_add hd_s2p).div_const 2
    have hv : (p * Real.sin θ + -(p * b ^ (p - 1) * Real.sin θ)) / 2 =
        p * (1 - b ^ (p - 1)) / 2 * Real.sin θ := by ring
    rwa [hv] at h
  have hd_part2 : HasDerivAt
      (fun ε => ε * Real.cos θ * (1 + b) * ((zS1 b θ ε) ^ (p / 2) - (zS2 b θ ε) ^ (p / 2)) / zDisc b θ ε)
      ((1 - b ^ p) / (1 - b) * Real.cos θ) 0 := by
    have hlin : HasDerivAt (fun ε : ℝ => ε * Real.cos θ * (1 + b)) (Real.cos θ * (1 + b)) 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (Real.cos θ)).mul_const (1 + b)
      have hv : 1 * Real.cos θ * (1 + b) = Real.cos θ * (1 + b) := by ring
      rwa [hv] at h
    have hnum := hlin.fun_mul (hd_s1p.fun_sub hd_s2p)
    have hq := hnum.fun_div hd_disc (by rw [hdisc0]; exact h1b2.ne')
    have hv :
        ((Real.cos θ * (1 + b) * (zS1 b θ 0 ^ (p / 2) - zS2 b θ 0 ^ (p / 2)) +
          0 * Real.cos θ * (1 + b) * (p * Real.sin θ - -(p * b ^ (p - 1) * Real.sin θ))) *
            zDisc b θ 0 -
          0 * Real.cos θ * (1 + b) * (zS1 b θ 0 ^ (p / 2) - zS2 b θ 0 ^ (p / 2)) *
            (2 * (1 + b) * Real.sin θ)) / zDisc b θ 0 ^ 2 =
        (1 - b ^ p) / (1 - b) * Real.cos θ := by
      rw [hdisc0, hs1_0, hs2_0, Real.one_rpow, hbp]
      field_simp [h1b.ne', h1b2.ne']; ring
    rwa [hv] at hq
  have hd_np : HasDerivAt (zNormPow p b θ)
      (p * (1 - b ^ (p - 1)) / 2 * Real.sin θ + (1 - b ^ p) / (1 - b) * Real.cos θ) 0 :=
    hd_part1.fun_add hd_part2
  have hd_n := hd_np.rpow_const (p := 1 / p) (Or.inl (by rw [hnp0]; positivity))
  have hv : (p * (1 - b ^ (p - 1)) / 2 * Real.sin θ + (1 - b ^ p) / (1 - b) * Real.cos θ) *
      (1 / p) * zNormPow p b θ 0 ^ (1 / p - 1) = slopeFun p b θ := by
    rw [hnp0]
    simp only [slopeFun]
    field_simp [hp.ne', h1b.ne']
  rwa [hv] at hd_n

/-- 当 $p > 2$ 时，存在 $b \in (0, 1)$ 与 $\theta \in (0, \pi/2)$ 使一阶斜率 $S(p, b, \theta) > 1$。
For every $p > 2$, there exist $b \in (0, 1)$ and $\theta \in (0, \pi/2)$ with `slopeFun p b θ > 1`. -/
lemma exists_b_theta_slope_gt_one {p : ℝ} (hp : 2 < p) :
    ∃ b θ : ℝ, 0 < b ∧ b < 1 ∧ 0 < Real.cos θ ∧ 0 < Real.sin θ ∧ 1 < slopeFun p b θ := by
  have hp0 : 0 < p := by linarith
  -- 考察 δ ↦ S(p, 1 - δ)^2，证明 (S(p, 1-δ)^2 - 1) / δ^2 → (p-1)(p-2)/12 > 0 (δ → 0+)
  let fQ : ℝ → ℝ := fun δ => ((1 + (1 - δ) ^ p) / 2) ^ (2 / p - 2)
  let fQ1 : ℝ → ℝ := fun δ =>
    (p - 1) * ((1 + (1 - δ) ^ p) / 2) ^ (2 / p - 3) * (1 - δ) ^ (p - 1)
  have hfQ0 : fQ 0 = 1 := by simp [fQ]
  have hfQ1_0 : fQ1 0 = p - 1 := by simp [fQ1]
  have hdfQ : ∀ δ ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt fQ (fQ1 δ) δ := by
    intro δ hδ
    have h1δ : 0 < 1 - δ := by linarith [hδ.2]
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) δ := by
      simpa using (hasDerivAt_const δ (1 : ℝ)).fun_sub (hasDerivAt_id' δ)
    have hpow := hsub.rpow_const (p := p) (Or.inl h1δ.ne')
    have havg : HasDerivAt (fun x : ℝ => (1 + (1 - x) ^ p) / 2)
        (-(p * (1 - δ) ^ (p - 1) / 2)) δ := by
      have h := (hpow.const_add 1).div_const 2
      have hv : (-1 * p * (1 - δ) ^ (p - 1)) / 2 = -(p * (1 - δ) ^ (p - 1) / 2) := by ring
      rwa [hv] at h
    have hpos : (1 + (1 - δ) ^ p) / 2 ≠ 0 := by positivity
    have h := havg.rpow_const (p := 2 / p - 2) (Or.inl hpos)
    have hv : -(p * (1 - δ) ^ (p - 1) / 2) * (2 / p - 2) *
        ((1 + (1 - δ) ^ p) / 2) ^ (2 / p - 2 - 1) = fQ1 δ := by
      have hexp : 2 / p - 2 - 1 = 2 / p - 3 := by ring
      rw [hexp]; simp only [fQ1]; field_simp [hp0.ne']; ring
    rwa [hv] at h
  have hdfQ1 : HasDerivAt fQ1 (2 * (p * (p - 1) / 4)) 0 := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))
    have h10 : (1 : ℝ) - 0 ≠ 0 := by norm_num
    have hpow1 := hsub.rpow_const (p := p) (Or.inl h10)
    have havg : HasDerivAt (fun x : ℝ => (1 + (1 - x) ^ p) / 2) (-(p / 2)) 0 := by
      have h := (hpow1.const_add 1).div_const 2
      have hv : (-1 * p * ((1 : ℝ) - 0) ^ (p - 1)) / 2 = -(p / 2) := by simp; ring
      rwa [hv] at h
    have hqpow := havg.rpow_const (p := 2 / p - 3) (Or.inl (by norm_num))
    have hpow2 := hsub.rpow_const (p := p - 1) (Or.inl h10)
    have h := (hqpow.const_mul (p - 1)).fun_mul hpow2
    have hv : (p - 1) * (-(p / 2) * (2 / p - 3) * ((1 + ((1 : ℝ) - 0) ^ p) / 2) ^ (2 / p - 3 - 1)) *
        ((1 : ℝ) - 0) ^ (p - 1) +
        (p - 1) * ((1 + ((1 : ℝ) - 0) ^ p) / 2) ^ (2 / p - 3) *
        (-1 * (p - 1) * ((1 : ℝ) - 0) ^ (p - 1 - 1)) = 2 * (p * (p - 1) / 4) := by
      simp only [sub_zero, Real.one_rpow, mul_one]
      rw [show (1 + (1 : ℝ)) / 2 = 1 by norm_num, Real.one_rpow, Real.one_rpow]
      field_simp [hp0.ne']; ring
    rwa [hv] at h
  have hQ_lim := tendsto_sub_quad_div_sq (by norm_num : (0 : ℝ) < 1 / 2) hfQ0 hfQ1_0 hdfQ hdfQ1
  -- 展开 fB(δ) = (1 - (1 - δ)^p) / (p * δ) = 1 - (p-1)/2 * δ + (p-1)(p-2)/6 * δ^2 + o(δ^2)
  let gB : ℝ → ℝ := fun δ => (1 - (1 - δ) ^ p) / p
  let gB1 : ℝ → ℝ := fun δ => (1 - δ) ^ (p - 1)
  let gB2 : ℝ → ℝ := fun δ => -(p - 1) * (1 - δ) ^ (p - 2)
  have hgB0 : gB 0 = 0 := by simp [gB]
  have hgB1_0 : gB1 0 = 1 := by simp [gB1]
  have hgB2_0 : gB2 0 = 2 * (-(p - 1) / 2) := by simp [gB2]; ring
  have hdgB : ∀ δ ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt gB (gB1 δ) δ := by
    intro δ hδ
    have h1δ : 0 < 1 - δ := by linarith [hδ.2]
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) δ := by
      simpa using (hasDerivAt_const δ (1 : ℝ)).fun_sub (hasDerivAt_id' δ)
    have h := ((hasDerivAt_const δ (1 : ℝ)).fun_sub (hsub.rpow_const (p := p) (Or.inl h1δ.ne'))).div_const p
    have hv : (0 - -1 * p * (1 - δ) ^ (p - 1)) / p = gB1 δ := by
      simp only [gB1]; field_simp [hp0.ne']; ring
    rwa [hv] at h
  have hdgB1 : ∀ δ ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt gB1 (gB2 δ) δ := by
    intro δ hδ
    have h1δ : 0 < 1 - δ := by linarith [hδ.2]
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) δ := by
      simpa using (hasDerivAt_const δ (1 : ℝ)).fun_sub (hasDerivAt_id' δ)
    have h := hsub.rpow_const (p := p - 1) (Or.inl h1δ.ne')
    have hv : -1 * (p - 1) * (1 - δ) ^ (p - 1 - 1) = gB2 δ := by
      have hexp : p - 1 - 1 = p - 2 := by ring
      rw [hexp]; simp only [gB2]; ring
    rwa [hv] at h
  have hdgB2 : HasDerivAt gB2 (6 * ((p - 1) * (p - 2) / 6)) 0 := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))
    have h := (hsub.rpow_const (p := p - 2) (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))).const_mul (-(p - 1))
    have hv : -(p - 1) * (-1 * (p - 2) * ((1 : ℝ) - 0) ^ (p - 2 - 1)) = 6 * ((p - 1) * (p - 2) / 6) := by
      simp only [sub_zero, Real.one_rpow]; ring
    rwa [hv] at h
  have hB_lim := tendsto_div_t_sub_quad_div_sq (by norm_num : (0 : ℝ) < 1 / 2)
    hgB0 hgB1_0 hgB2_0 hdgB hdgB1 hdgB2
  -- 展开 fA(δ) = (1 - (1 - δ)^(p-1)) / 2：fA(0) = 0, fA'(0) = (p-1)/2，故 fA(δ)/δ → (p-1)/2
  let fA : ℝ → ℝ := fun δ => (1 - (1 - δ) ^ (p - 1)) / 2
  have hfA_lim : Tendsto (fun δ : ℝ => fA δ / δ) (𝓝[>] 0) (𝓝 ((p - 1) / 2)) := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))
    have hdA : HasDerivAt fA ((p - 1) / 2) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
        (hsub.rpow_const (p := p - 1) (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0)))).div_const 2
      have hv : (0 - -1 * (p - 1) * ((1 : ℝ) - 0) ^ (p - 1 - 1)) / 2 = (p - 1) / 2 := by
        simp
      rwa [hv] at h
    have hfA0 : fA 0 = 0 := by simp [fA]
    have h := hdA.tendsto_slope_zero_right
    simpa [hfA0, smul_eq_mul, div_eq_inv_mul] using h
  -- 合并得到 (fQ δ * ((fA δ)^2 + (gB δ / δ)^2) - 1) / δ^2 → (p-1)(p-2)/12 > 0
  let rQ : ℝ → ℝ := fun δ => (fQ δ - (1 + (p - 1) * δ + p * (p - 1) / 4 * δ ^ 2)) / δ ^ 2
  let rB : ℝ → ℝ := fun δ => (gB δ / δ - (1 + (-(p - 1) / 2) * δ + (p - 1) * (p - 2) / 6 * δ ^ 2)) / δ ^ 2
  let u : ℝ := p - 1
  let tailPoly : ℝ → ℝ := fun δ =>
    δ * (((-5 / 12) * u ^ 2 + (1 / 6) * u ^ 3) +
         δ * (((-1 / 18) * u ^ 2 + (25 / 144) * u ^ 3 + (1 / 144) * u ^ 4) +
              δ * (((5 / 72) * u ^ 3 - (1 / 18) * u ^ 4 - (1 / 72) * u ^ 5) +
                   δ * ((1 / 144) * u ^ 3 - (1 / 144) * u ^ 4 - (1 / 144) * u ^ 5 + (1 / 144) * u ^ 6))))
  have hid : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (fQ δ * ((fA δ) ^ 2 + (gB δ / δ) ^ 2) - 1) / δ ^ 2 =
        fQ δ * (fA δ / δ) ^ 2 +
        rQ δ * (gB δ / δ) ^ 2 +
        (1 + (p - 1) * δ + p * (p - 1) / 4 * δ ^ 2) *
          (rB δ * (gB δ / δ + (1 - (p - 1) / 2 * δ + (p - 1) * (p - 2) / 6 * δ ^ 2))) +
        ((p - 1) * (p - 2) / 12 - (p - 1) ^ 2 / 4) +
        tailPoly δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδne : δ ≠ 0 := ne_of_gt hδ
    have hQeq : fQ δ = 1 + (p - 1) * δ + p * (p - 1) / 4 * δ ^ 2 + rQ δ * δ ^ 2 := by
      simp only [rQ]; field_simp [hδne]; ring
    have hBeq : gB δ / δ = 1 - (p - 1) / 2 * δ + (p - 1) * (p - 2) / 6 * δ ^ 2 + rB δ * δ ^ 2 := by
      simp only [rB]; field_simp [hδne]; ring
    have hBsq : (gB δ / δ) ^ 2 =
        (1 - (p - 1) / 2 * δ + (p - 1) * (p - 2) / 6 * δ ^ 2) ^ 2 +
        rB δ * (gB δ / δ + (1 - (p - 1) / 2 * δ + (p - 1) * (p - 2) / 6 * δ ^ 2)) * δ ^ 2 := by
      linear_combination (gB δ / δ + (1 - (p - 1) / 2 * δ + (p - 1) * (p - 2) / 6 * δ ^ 2)) * hBeq
    have hpoly : ((1 + (p - 1) * δ + p * (p - 1) / 4 * δ ^ 2) *
          (1 - (p - 1) / 2 * δ + (p - 1) * (p - 2) / 6 * δ ^ 2) ^ 2 - 1) / δ ^ 2 =
        ((p - 1) * (p - 2) / 12 - (p - 1) ^ 2 / 4) + tailPoly δ := by
      simp only [tailPoly, u]; field_simp [hδne]; ring
    have hmain : (fQ δ * (gB δ / δ) ^ 2 - 1) / δ ^ 2 =
        rQ δ * (gB δ / δ) ^ 2 +
        (1 + (p - 1) * δ + p * (p - 1) / 4 * δ ^ 2) *
          (rB δ * (gB δ / δ + (1 - (p - 1) / 2 * δ + (p - 1) * (p - 2) / 6 * δ ^ 2))) +
        ((1 + (p - 1) * δ + p * (p - 1) / 4 * δ ^ 2) *
          (1 - (p - 1) / 2 * δ + (p - 1) * (p - 2) / 6 * δ ^ 2) ^ 2 - 1) / δ ^ 2 := by
      rw [hQeq, hBsq]; field_simp [hδne]; ring
    have hsplit : (fQ δ * ((fA δ) ^ 2 + (gB δ / δ) ^ 2) - 1) / δ ^ 2 =
        fQ δ * (fA δ / δ) ^ 2 + (fQ δ * (gB δ / δ) ^ 2 - 1) / δ ^ 2 := by
      field_simp [hδne]; ring
    rw [hsplit, hmain, hpoly]
    ring
  have hQ_tend : Tendsto fQ (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt fQ 0 := (hdfQ 0 ⟨le_rfl, by norm_num⟩).continuousAt
    simpa [hfQ0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hB_tend : Tendsto (fun δ => gB δ / δ) (𝓝[>] 0) (𝓝 1) := by
    have h := (hdgB 0 ⟨le_rfl, by norm_num⟩).tendsto_slope_zero_right
    simpa [hgB0, hgB1_0, smul_eq_mul, div_eq_inv_mul] using h
  have hzero : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun δ : ℝ =>
      fQ δ * (fA δ / δ) ^ 2 +
      rQ δ * (gB δ / δ) ^ 2 +
      (1 + (p - 1) * δ + p * (p - 1) / 4 * δ ^ 2) *
        (rB δ * (gB δ / δ + (1 - (p - 1) / 2 * δ + (p - 1) * (p - 2) / 6 * δ ^ 2))) +
      ((p - 1) * (p - 2) / 12 - (p - 1) ^ 2 / 4) +
      tailPoly δ)
      (𝓝[>] 0) (𝓝 ((p - 1) * (p - 2) / 12)) := by
    have ht1 : Tendsto (fun δ => fQ δ * (fA δ / δ) ^ 2) (𝓝[>] 0) (𝓝 (1 * ((p - 1) / 2) ^ 2)) :=
      hQ_tend.mul (hfA_lim.pow 2)
    have ht2 : Tendsto (fun δ => rQ δ * (gB δ / δ) ^ 2) (𝓝[>] 0) (𝓝 (0 * 1 ^ 2)) :=
      hQ_lim.mul (hB_tend.pow 2)
    have ht3 : Tendsto (fun δ => (1 + (p - 1) * δ + p * (p - 1) / 4 * δ ^ 2) *
        (rB δ * (gB δ / δ + (1 - (p - 1) / 2 * δ + (p - 1) * (p - 2) / 6 * δ ^ 2))))
        (𝓝[>] 0) (𝓝 ((1 + (p - 1) * 0 + p * (p - 1) / 4 * 0 ^ 2) *
          (0 * (1 + (1 - (p - 1) / 2 * 0 + (p - 1) * (p - 2) / 6 * 0 ^ 2))))) := by
      refine ((tendsto_const_nhds.add (tendsto_const_nhds.mul hzero)).add
        (tendsto_const_nhds.mul (hzero.pow 2))).mul ?_
      refine hB_lim.mul (hB_tend.add ?_)
      exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul hzero)).add
        (tendsto_const_nhds.mul (hzero.pow 2))
    have ht4 : Tendsto tailPoly (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous tailPoly := by unfold tailPoly; fun_prop
      simpa [tailPoly] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hsum := (((ht1.add ht2).add ht3).add
      (tendsto_const_nhds (x := (p - 1) * (p - 2) / 12 - (p - 1) ^ 2 / 4))).add ht4
    convert hsum using 2; ring
  have hlim : Tendsto (fun δ : ℝ => (fQ δ * ((fA δ) ^ 2 + (gB δ / δ) ^ 2) - 1) / δ ^ 2)
      (𝓝[>] 0) (𝓝 ((p - 1) * (p - 2) / 12)) :=
    hlim_rhs.congr' (hid.mono fun _ h => h.symm)
  have hpos_lim : 0 < (p - 1) * (p - 2) / 12 := by nlinarith
  have hev1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < (fQ δ * ((fA δ) ^ 2 + (gB δ / δ) ^ 2) - 1) / δ ^ 2 :=
    hlim.eventually (Ioi_mem_nhds hpos_lim)
  have hev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ, hδ1, hδ2⟩ := (hev1.and hev2).exists
  have hS2_gt : 1 < fQ δ * ((fA δ) ^ 2 + (gB δ / δ) ^ 2) := by
    have := mul_pos hδ1 (sq_pos_of_pos hδ2.1)
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hδ2.1).ne'] at this
    linarith
  set b : ℝ := 1 - δ
  have hb0 : 0 < b := by linarith [hδ2.2]
  have hb1 : b < 1 := by linarith [hδ2.1]
  set A : ℝ := (1 - b ^ (p - 1)) / 2
  set B : ℝ := (1 - b ^ p) / (p * (1 - b))
  have hA_pos : 0 < A := by
    have : b ^ (p - 1) < 1 := Real.rpow_lt_one hb0.le hb1 (by linarith)
    simp only [A]; linarith
  have hB_pos : 0 < B := by
    have : b ^ p < 1 := Real.rpow_lt_one hb0.le hb1 hp0
    exact div_pos (by linarith) (mul_pos hp0 (by linarith))
  set θ : ℝ := Real.arctan (A / B)
  have hcos_pos : 0 < Real.cos θ := Real.cos_arctan_pos _
  have hsin_pos : 0 < Real.sin θ := by
    rw [Real.sin_arctan]
    exact div_pos (div_pos hA_pos hB_pos) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨b, θ, hb0, hb1, hcos_pos, hsin_pos, ?_⟩
  have hcomb : A * Real.sin θ + B * Real.cos θ = Real.sqrt (A ^ 2 + B ^ 2) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    have hsq : Real.sqrt (1 + (A / B) ^ 2) = Real.sqrt (A ^ 2 + B ^ 2) / B := by
      rw [eq_div_iff hB_pos.ne']
      have hB : B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB_pos.le).symm
      calc Real.sqrt (1 + (A / B) ^ 2) * B
          = Real.sqrt (1 + (A / B) ^ 2) * Real.sqrt (B ^ 2) := by rw [← hB]
        _ = Real.sqrt ((1 + (A / B) ^ 2) * B ^ 2) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (A ^ 2 + B ^ 2) := by congr 1; field_simp [hB_pos.ne']; ring
    rw [hsq]
    have hAB_pos : 0 < Real.sqrt (A ^ 2 + B ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hB_pos.ne', hAB_pos.ne']
    exact (Real.sq_sqrt (by positivity)).symm
  have hslope_eq : slopeFun p b θ = ((1 + b ^ p) / 2) ^ (1 / p - 1) * Real.sqrt (A ^ 2 + B ^ 2) := by
    simp only [slopeFun, A, B] at hcomb ⊢
    rw [hcomb]
  have hslope_sq : (slopeFun p b θ) ^ 2 = fQ δ * ((fA δ) ^ 2 + (gB δ / δ) ^ 2) := by
    rw [hslope_eq, mul_pow, Real.sq_sqrt (by positivity)]
    have hfQ_eq : (((1 + b ^ p) / 2) ^ (1 / p - 1)) ^ 2 = fQ δ := by
      simp only [fQ, b]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hA_eq : A = fA δ := rfl
    have hB_eq : B = gB δ / δ := by
      simp only [B, gB, b]
      have : 1 - (1 - δ) = δ := by ring
      rw [this]; field_simp [hp0.ne', hδ2.1.ne']
    rw [hfQ_eq, hA_eq, hB_eq]
  have hslope_nonneg : 0 ≤ slopeFun p b θ := by
    rw [hslope_eq]; positivity
  rw [← sq_lt_sq₀ zero_le_one hslope_nonneg, one_pow, hslope_sq]
  exact hS2_gt

/-- **定理 1（情形 B：$p > 2$）**：
对任意 $n \ge 2$ 与 $p > 2$，存在 $X, Y \in \mathbb{M}_n(\mathbb{C})$ 使算子范数三角不等式失效。
**Theorem 1 (Case B: $p > 2$)**: Operator-norm triangle inequality fails for all $p > 2$. -/
theorem opNorm_triangle_fails_of_gt_two {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 < p) :
    ¬ SatisfiesTriangleIneq (symModulusOpNorm (n := n) p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨b, θ, hb0, hb1, hcos, hsin, hslope⟩ := exists_b_theta_slope_gt_one hp
  obtain ⟨hz0, hdz⟩ := hasDerivAt_zNorm_zero (θ := θ) hp0 hb0 hb1
  let Ψ : ℝ → ℝ := fun ε => zNorm p b θ ε - ((1 + b ^ p) / 2) ^ (1 / p) - ε
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, hz0]
  have hdΨ : HasDerivAt Ψ (slopeFun p b θ - 1) 0 := by
    have h := (hdz.fun_sub (hasDerivAt_const (0 : ℝ) (((1 + b ^ p) / 2) ^ (1 / p)))).fun_sub
      (hasDerivAt_id' (0 : ℝ))
    have hv : slopeFun p b θ - 0 - 1 = slopeFun p b θ - 1 := by ring
    rwa [hv] at h
  obtain ⟨ε, hε, hΨε⟩ := exists_pos_of_zero_hasDerivAt_pos hΨ0 hdΨ (by linarith)
    (by linarith : 0 < b / 2)
  intro htri
  have hspec := htri (embed2 hn (matAnti b)) (embed2 hn ((ε : ℂ) • matRot θ))
  rw [← embed2_add,
    symModulusOpNorm_embed2 hn hp0,
    symModulusOpNorm_embed2 hn hp0,
    symModulusOpNorm_embed2 hn hp0,
    symModulusOpNorm_matAnti hp0 hb0.le,
    symModulusOpNorm_smul_matRot hp0 hε.1.le,
    symModulusOpNorm_add_matRot hp0 hb0 hb1 hcos hsin hε.1 hε.2] at hspec
  simp only [Ψ] at hΨε
  linarith

end MatrixFamilyAboveTwo

end BourinZhangConj87
