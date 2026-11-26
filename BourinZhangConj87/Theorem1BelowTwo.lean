import BourinZhangConj87.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# 定理 1（情形 A：$0 < p < 2$）：算子范数三角不等式失效
# Theorem 1 (Case A: $0 < p < 2$): Failure of the Operator-Norm Triangle Inequality

本文件证明：对任意维数 $n \ge 2$ 与任意 $0 < p < 2$，幂平均对称模的算子范数泛函
$X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$ 在 $\mathbb{M}_n(\mathbb{C})$ 上不满足三角不等式。

This file proves that for every $n \ge 2$ and every $0 < p < 2$, the operator-norm functional
$X \mapsto \bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$ fails the triangle inequality on $\mathbb{M}_n(\mathbb{C})$.

## 证明思路 / Proof Idea
考虑 $2 \times 2$ 矩阵族 $M(d, b) = \begin{pmatrix} 1 & b \\ -b & d \end{pmatrix}$（$d \in (0,1],\, b > 0$）。
由于 $M M^* = D (M^* M) D$（其中 $D = \operatorname{diag}(1,-1)$ 为酉对合矩阵），$|M|_{p,\mathrm{sym}}$ 恒为对角阵，
其算子范数可由二次 Lagrange 插值精确表出为 $g_p(d; b) = F_{p,d}(b^2)$。
在 $u = b^2 = 0$ 处求导得 $F_{p,d}(0) = 1$、$F_{p,d}'(0) = h_p(d) := \frac{1}{1+d} - \frac{1-d^p}{p(1+d)^2}$。
进一步计算得 $h_p(1) = \frac{1}{2}$、$h_p'(1) = 0$、$h_p''(1) = \frac{p-2}{4} < 0$，故对充分小的 $\varepsilon > 0$ 有
$2 h_p(1-\varepsilon) > h_p(1) + h_p(1-2\varepsilon)$，进而对充分小的 $b > 0$，取
$X = M(1, b) \oplus 0_{n-2}$、$Y = M(1-2\varepsilon, b) \oplus 0_{n-2}$ 即破坏三角不等式。

Consider the $2 \times 2$ family $M(d, b) = \begin{pmatrix} 1 & b \\ -b & d \end{pmatrix}$ for $d \in (0, 1]$ and $b > 0$.
Since $M M^* = D (M^* M) D$ with $D = \operatorname{diag}(1, -1)$, $|M|_{p,\mathrm{sym}}$ is diagonal and its
operator norm equals $F_{p,d}(b^2)$ via quadratic Lagrange interpolation. Differentiating at $u = b^2 = 0$ yields
$F_{p,d}(0) = 1$ and $F_{p,d}'(0) = h_p(d) := \frac{1}{1+d} - \frac{1-d^p}{p(1+d)^2}$, which satisfies
$h_p(1) = \frac{1}{2}$, $h_p'(1) = 0$, and $h_p''(1) = \frac{p-2}{4} < 0$. Hence for small $\varepsilon > 0$ and
small $b > 0$, $X = M(1, b) \oplus 0_{n-2}$ and $Y = M(1 - 2\varepsilon, b) \oplus 0_{n-2}$ violate subadditivity.
-/

open Matrix Complex Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace BourinZhangConj87

section CalculusHelpers

/-- 若 $f(0) = 0$ 且 $f'(0) > 0$，则对任意 $\delta > 0$ 存在 $u \in (0, \delta)$ 使 $f(u) > 0$。
If $f(0) = 0$ and $f'(0) > 0$, then $f(u) > 0$ for some arbitrarily small $u > 0$. -/
lemma exists_pos_of_zero_hasDerivAt_pos {f : ℝ → ℝ} {c δ : ℝ}
    (hf0 : f 0 = 0) (hd : HasDerivAt f c 0) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ u ∈ Set.Ioo (0 : ℝ) δ, 0 < f u := by
  have htend : Tendsto (fun u => (f u - f 0) / u) (𝓝[>] 0) (𝓝 c) := by
    have h := hd.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  have hev1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < (f u - f 0) / u :=
    htend.eventually (Ioi_mem_nhds hc)
  have hev2 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioo (0 : ℝ) δ :=
    Ioo_mem_nhdsGT hδ
  obtain ⟨u, hu1, hu2⟩ := (hev1.and hev2).exists
  refine ⟨u, hu2, ?_⟩
  rw [hf0, sub_zero] at hu1
  have := mul_pos hu1 hu2.1
  rwa [div_mul_cancel₀ _ hu2.1.ne'] at this

/-- 若 $g(0) = 0$、$g'(0) = 0$、$g$ 在 $[0, \delta]$ 上处处可导（导函数为 $g'$）且 $g''(0) > 0$，
则存在 $\varepsilon \in (0, \delta)$ 使 $g(\varepsilon) > 0$。
Second-derivative positivity test: if $g(0) = g'(0) = 0$ and $g''(0) > 0$, then $g(\varepsilon) > 0$ for small $\varepsilon > 0$. -/
lemma exists_pos_of_zero_deriv_pos_second_deriv {g g' : ℝ → ℝ} {c δ : ℝ}
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0) (hδ : 0 < δ)
    (hdg : ∀ t ∈ Set.Icc (0 : ℝ) δ, HasDerivAt g (g' t) t)
    (hdg' : HasDerivAt g' c 0) (hc : 0 < c) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) δ, 0 < g ε := by
  have htend : Tendsto (fun t => (g' t - g' 0) / t) (𝓝[>] 0) (𝓝 c) := by
    have h := hdg'.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (g' t - g' 0) / t :=
    htend.eventually (Ioi_mem_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hrpos, hr⟩ := hev
  set ε : ℝ := min (δ / 2) (r / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hcont : ContinuousOn g (Set.Icc 0 ε) := fun t ht =>
    (hdg t ⟨ht.1, ht.2.trans hε_lt_δ.le⟩).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo 0 ε, HasDerivAt g (g' t) t := fun t ht =>
    hdg t ⟨ht.1.le, ht.2.le.trans hε_lt_δ.le⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hε_pos hcont hderiv
  have hξ_dist : dist ξ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
    exact hξ.2.trans hε_lt_r
  have hg'_pos : 0 < g' ξ := by
    have hq := hr hξ_dist hξ.1
    rw [hg'0, sub_zero] at hq
    have := mul_pos hq hξ.1
    rwa [div_mul_cancel₀ _ hξ.1.ne'] at this
  refine ⟨ε, ⟨hε_pos, hε_lt_δ⟩, ?_⟩
  rw [hg0, sub_zero, sub_zero] at hslope
  have := mul_pos (hslope ▸ hg'_pos) hε_pos
  rwa [div_mul_cancel₀ _ hε_pos.ne'] at this

end CalculusHelpers

section MatrixFamilyBelowTwo

/-- 测试矩阵族 $M(d, b) = \begin{pmatrix} 1 & b \\ -b & d \end{pmatrix}$。 -/
def matM (d b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), (b : ℂ); -(b : ℂ), (d : ℂ)]

/-- 对角反射酉矩阵 $D = \operatorname{diag}(1, -1)$。 -/
def diagFlip2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨diagonal ![(1 : ℂ), (-1 : ℂ)], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

noncomputable def deltaFun (d u : ℝ) : ℝ :=
  Real.sqrt ((1 - d ^ 2) ^ 2 + 4 * (1 - d) ^ 2 * u)

noncomputable def lam1Fun (d u : ℝ) : ℝ :=
  (1 + d ^ 2 + 2 * u + deltaFun d u) / 2

noncomputable def lam2Fun (d u : ℝ) : ℝ :=
  (1 + d ^ 2 + 2 * u - deltaFun d u) / 2

noncomputable def qFun (p d u : ℝ) : ℝ :=
  ((1 + u - lam2Fun d u) * (lam1Fun d u) ^ (p / 2) +
   (lam1Fun d u - (1 + u)) * (lam2Fun d u) ^ (p / 2)) / deltaFun d u

noncomputable def gFun (p d u : ℝ) : ℝ :=
  (qFun p d u) ^ (1 / p)

noncomputable def hFun (p d : ℝ) : ℝ :=
  1 / (1 + d) - (1 - d ^ p) / (p * (1 + d) ^ 2)

noncomputable def hDeriv (p d : ℝ) : ℝ :=
  -(1 / (1 + d) ^ 2) + (p * d ^ (p - 1) * (1 + d) + 2 * (1 - d ^ p)) / (p * (1 + d) ^ 3)

lemma symModulusOpNorm_matM_one {p b : ℝ} (hp : 0 < p) :
    symModulusOpNorm p (matM 1 b) = Real.sqrt (1 + b ^ 2) := by
  have hMM1 : (matM 1 b)ᴴ * matM 1 b = ((1 + b ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matM, Matrix.mul_apply, Fin.sum_univ_two, sq] <;> ring
  have hMM2 : matM 1 b * (matM 1 b)ᴴ = ((1 + b ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matM, Matrix.mul_apply, Fin.sum_univ_two, sq] <;> ring
  unfold symModulusOpNorm symModulus
  rw [hMM1, hMM2, psdRpow_smul_one]
  have havg : (1 / 2 : ℝ) •
      ((((1 + b ^ 2) ^ (p / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
       (((1 + b ^ 2) ^ (p / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (((1 + b ^ 2) ^ (p / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring
  rw [havg, psdRpow_smul_one]
  have h1b : (0 : ℝ) ≤ 1 + b ^ 2 := by positivity
  have hpow : ((1 + b ^ 2) ^ (p / 2)) ^ (1 / p) = Real.sqrt (1 + b ^ 2) := by
    rw [← Real.rpow_mul h1b, Real.sqrt_eq_rpow]
    congr 1; field_simp [hp.ne']
  rw [hpow]
  have hdiag : ((Real.sqrt (1 + b ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal ![(Real.sqrt (1 + b ^ 2) : ℂ), (Real.sqrt (1 + b ^ 2) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, l2_opNorm_diagonal_fin2, abs_of_nonneg (Real.sqrt_nonneg _), max_self]

lemma symModulusOpNorm_matM_eq {p d b : ℝ} (hp : 0 < p) (hd0 : 0 < d) (hd1 : d < 1) :
    symModulusOpNorm p (matM d b) = gFun p d (b ^ 2) := by
  set u : ℝ := b ^ 2
  have hu : 0 ≤ u := sq_nonneg b
  have h1d2_pos : 0 < 1 - d ^ 2 := by nlinarith
  have hrad_pos : 0 < (1 - d ^ 2) ^ 2 + 4 * (1 - d) ^ 2 * u := by positivity
  have hdel_pos : 0 < deltaFun d u := Real.sqrt_pos.mpr hrad_pos
  have hdel_sq : (deltaFun d u) ^ 2 = (1 - d ^ 2) ^ 2 + 4 * (1 - d) ^ 2 * u :=
    Real.sq_sqrt hrad_pos.le
  set l1 := lam1Fun d u
  set l2 := lam2Fun d u
  have hl_sub : l1 - l2 = deltaFun d u := by simp only [l1, l2, lam1Fun, lam2Fun]; ring
  have hl_ne : l1 ≠ l2 := by intro h; linarith [hl_sub]
  have hl_sum : l1 + l2 = 1 + d ^ 2 + 2 * u := by simp only [l1, l2, lam1Fun, lam2Fun]; ring
  have hl_prod : l1 * l2 = (1 + u) * (d ^ 2 + u) - b ^ 2 * (1 - d) ^ 2 := by
    have : l1 * l2 = ((1 + d ^ 2 + 2 * u) ^ 2 - (deltaFun d u) ^ 2) / 4 := by
      simp only [l1, l2, lam1Fun, lam2Fun]; ring
    rw [this, hdel_sq]; simp only [u]; ring
  have hl2_nonneg : 0 ≤ l2 := by
    have hprod_nonneg : 0 ≤ l1 * l2 := by
      rw [hl_prod]; simp only [u]
      have : (1 + b ^ 2) * (d ^ 2 + b ^ 2) - b ^ 2 * (1 - d) ^ 2 = (d + b ^ 2) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have hl1_pos : 0 < l1 := by simp only [l1, lam1Fun]; positivity
    exact nonneg_of_mul_nonneg_right hprod_nonneg hl1_pos
  have hl1_gt_l2 : l2 < l1 := by linarith [hl_sub]
  have hA_eq : (matM d b)ᴴ * matM d b =
      !![((1 + u : ℝ) : ℂ), ((b * (1 - d) : ℝ) : ℂ);
         ((b * (1 - d) : ℝ) : ℂ), ((d ^ 2 + u : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matM, u, Matrix.mul_apply, Fin.sum_univ_two, sq] <;> ring
  have hconj : matM d b * (matM d b)ᴴ =
      (diagFlip2 : Matrix (Fin 2) (Fin 2) ℂ) * ((matM d b)ᴴ * matM d b) *
      (diagFlip2 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    rw [hA_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matM, diagFlip2, u, Matrix.mul_apply, Fin.sum_univ_two, sq] <;> ring
  have hpoly : ((matM d b)ᴴ * matM d b - (l1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      ((matM d b)ᴴ * matM d b - (l2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    rw [hA_eq]
    have hsumC : (l1 : ℂ) + (l2 : ℂ) = 1 + (d : ℂ) ^ 2 + 2 * (u : ℂ) := by
      exact_mod_cast hl_sum
    have hprodC : (l1 : ℂ) * (l2 : ℂ) =
        (1 + (u : ℂ)) * ((d : ℂ) ^ 2 + (u : ℂ)) - (b : ℂ) ^ 2 * (1 - (d : ℂ)) ^ 2 := by
      exact_mod_cast hl_prod
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -((1 + (u : ℂ)) * hsumC) + hprodC
    · linear_combination -((b : ℂ) * (1 - (d : ℂ)) * hsumC)
    · linear_combination -((b : ℂ) * (1 - (d : ℂ)) * hsumC)
    · linear_combination -(((d : ℂ) ^ 2 + (u : ℂ)) * hsumC) + hprodC
  have hpow1 := psdRpow_eq_lagrange (isHermitian_conjTranspose_mul_self (matM d b)) hl_ne hpoly (p / 2)
  have hpow2 : psdRpow (p / 2) (matM d b * (matM d b)ᴴ) =
      (diagFlip2 : Matrix (Fin 2) (Fin 2) ℂ) * psdRpow (p / 2) ((matM d b)ᴴ * matM d b) *
      (diagFlip2 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    rw [hconj]
    exact psdRpow_conj_unitary (p / 2) diagFlip2 (isHermitian_conjTranspose_mul_self (matM d b))
  set α : ℝ := (l1 ^ (p / 2) - l2 ^ (p / 2)) / (l1 - l2)
  set β : ℝ := (l1 * l2 ^ (p / 2) - l2 * l1 ^ (p / 2)) / (l1 - l2)
  set d0 : ℝ := α * (1 + u) + β
  set d1 : ℝ := α * (d ^ 2 + u) + β
  have havg : (1 / 2 : ℝ) •
      (psdRpow (p / 2) ((matM d b)ᴴ * matM d b) + psdRpow (p / 2) (matM d b * (matM d b)ᴴ)) =
      diagonal ![(d0 : ℂ), (d1 : ℂ)] := by
    rw [hpow2, hpow1, hA_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagFlip2, d0, d1, α, β, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul] <;> ring
  have hd0_eq : d0 = qFun p d u := by
    simp only [d0, α, β, qFun, l1, l2]
    rw [hl_sub]
    field_simp [hdel_pos.ne']
    ring
  have hα_pos : 0 < α :=
    div_pos (sub_pos.mpr (Real.rpow_lt_rpow hl2_nonneg hl1_gt_l2 (by positivity))) (by linarith)
  have hd1_le_d0 : d1 ≤ d0 := by
    simp only [d0, d1]; nlinarith
  have hd1_nonneg : 0 ≤ d1 := by
    have hle1 : d ^ 2 + u ≤ l1 := by
      simp only [l1, lam1Fun]
      have : 1 - d ^ 2 ≤ deltaFun d u := by
        rw [← sq_le_sq₀ h1d2_pos.le hdel_pos.le, hdel_sq]; nlinarith
      linarith
    have hge2 : l2 ≤ d ^ 2 + u := by
      simp only [l2, lam2Fun]
      have : 1 - d ^ 2 ≤ deltaFun d u := by
        rw [← sq_le_sq₀ h1d2_pos.le hdel_pos.le, hdel_sq]; nlinarith
      linarith
    have hrew : d1 = ((d ^ 2 + u - l2) * l1 ^ (p / 2) + (l1 - (d ^ 2 + u)) * l2 ^ (p / 2)) / (l1 - l2) := by
      simp only [d1, α, β]; field_simp [sub_ne_zero.mpr hl_ne]; ring
    rw [hrew]
    refine div_nonneg (add_nonneg ?_ ?_) (by linarith)
    · exact mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
    · exact mul_nonneg (by linarith) (Real.rpow_nonneg hl2_nonneg _)
  have hd0_nonneg : 0 ≤ d0 := hd1_nonneg.trans hd1_le_d0
  unfold symModulusOpNorm symModulus
  rw [havg]
  have hD_eq : diagonal ![(d0 : ℂ), (d1 : ℂ)] = diagonal (fun i : Fin 2 => ((![d0, d1] i : ℝ) : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hD_eq, psdRpow_diagonal]
  have hD2 : diagonal (fun i : Fin 2 => (((![d0, d1] i) ^ (1 / p) : ℝ) : ℂ)) =
      diagonal ![((d0 ^ (1 / p) : ℝ) : ℂ), ((d1 ^ (1 / p) : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hD2, l2_opNorm_diagonal_fin2,
    abs_of_nonneg (Real.rpow_nonneg hd0_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hd1_nonneg _),
    max_eq_left (Real.rpow_le_rpow hd1_nonneg hd1_le_d0 (by positivity)),
    hd0_eq]
  rfl

lemma hasDerivAt_gFun_zero {p d : ℝ} (hp : 0 < p) (hd0 : 0 < d) (hd1 : d < 1) :
    gFun p d 0 = 1 ∧ HasDerivAt (gFun p d) (hFun p d) 0 := by
  have h1d : 0 < 1 - d := by linarith
  have h1pd : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd0
  have hdel0 : deltaFun d 0 = 1 - d ^ 2 := by
    simp [deltaFun, Real.sqrt_sq h1d2.le]
  have hl1_0 : lam1Fun d 0 = 1 := by simp [lam1Fun, hdel0]
  have hl2_0 : lam2Fun d 0 = d ^ 2 := by simp [lam2Fun, hdel0]
  have hq0 : qFun p d 0 = 1 := by
    simp [qFun, hdel0, hl1_0, hl2_0, h1d2.ne']
  have hg0 : gFun p d 0 = 1 := by simp [gFun, hq0]
  refine ⟨hg0, ?_⟩
  -- 逐层应用 HasDerivAt
  have hrad : HasDerivAt (fun u => (1 - d ^ 2) ^ 2 + 4 * (1 - d) ^ 2 * u) (4 * (1 - d) ^ 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 * (1 - d) ^ 2) |>.const_add ((1 - d ^ 2) ^ 2)
  have hdel : HasDerivAt (deltaFun d) (2 * (1 - d) / (1 + d)) 0 := by
    have h := hrad.sqrt (by positivity : (1 - d ^ 2) ^ 2 + 4 * (1 - d) ^ 2 * 0 ≠ 0)
    have hval : 4 * (1 - d) ^ 2 / (2 * Real.sqrt ((1 - d ^ 2) ^ 2 + 4 * (1 - d) ^ 2 * 0)) =
        2 * (1 - d) / (1 + d) := by
      simp only [mul_zero, add_zero, Real.sqrt_sq h1d2.le]
      field_simp [h1d2.ne', h1pd.ne']
      ring
    rwa [hval] at h
  have hl1 : HasDerivAt (lam1Fun d) (2 / (1 + d)) 0 := by
    have hlin : HasDerivAt (fun u => 1 + d ^ 2 + 2 * u) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (1 + d ^ 2)
    have h := (hlin.add hdel).div_const 2
    have hval : (2 + 2 * (1 - d) / (1 + d)) / 2 = 2 / (1 + d) := by
      field_simp [h1pd.ne']; ring
    rwa [hval] at h
  have hl2 : HasDerivAt (lam2Fun d) (2 * d / (1 + d)) 0 := by
    have hlin : HasDerivAt (fun u => 1 + d ^ 2 + 2 * u) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (1 + d ^ 2)
    have h := (hlin.sub hdel).div_const 2
    have hval : (2 - 2 * (1 - d) / (1 + d)) / 2 = 2 * d / (1 + d) := by
      field_simp [h1pd.ne']; ring
    rwa [hval] at h
  have hl1_pow : HasDerivAt (fun u => (lam1Fun d u) ^ (p / 2)) (p / (1 + d)) 0 := by
    have h := hl1.rpow_const (p := p / 2) (Or.inl (by rw [hl1_0]; norm_num))
    convert h using 1
    rw [hl1_0, Real.one_rpow, mul_one]; field_simp [h1pd.ne']
  have hl2_pow : HasDerivAt (fun u => (lam2Fun d u) ^ (p / 2))
      (2 * d / (1 + d) * (p / 2 * (d ^ 2) ^ (p / 2 - 1))) 0 := by
    have h := hl2.rpow_const (p := p / 2) (Or.inl (by rw [hl2_0]; exact hd2_pos.ne'))
    convert h using 1
    rw [hl2_0]; ring
  have h1u : HasDerivAt (fun u : ℝ => 1 + u) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hA : HasDerivAt (fun u => 1 + u - lam2Fun d u) (1 - 2 * d / (1 + d)) 0 := h1u.fun_sub hl2
  have hB : HasDerivAt (fun u => lam1Fun d u - (1 + u)) (2 / (1 + d) - 1) 0 := hl1.fun_sub h1u
  have hterm1 := hA.fun_mul hl1_pow
  have hterm2 := hB.fun_mul hl2_pow
  have hnum := hterm1.fun_add hterm2
  have hquot := hnum.fun_div hdel (by rw [hdel0]; exact h1d2.ne')
  have hq : HasDerivAt (qFun p d) (p / (1 + d) - (1 - d ^ p) / (1 + d) ^ 2) 0 := by
    have hdp : (d ^ 2) ^ (p / 2) = d ^ p := by
      rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd0.le]; congr 1; ring
    have hval :
        (((1 - 2 * d / (1 + d)) * lam1Fun d 0 ^ (p / 2) + (1 + 0 - lam2Fun d 0) * (p / (1 + d)) +
          ((2 / (1 + d) - 1) * lam2Fun d 0 ^ (p / 2) +
            (lam1Fun d 0 - (1 + 0)) * (2 * d / (1 + d) * (p / 2 * (d ^ 2) ^ (p / 2 - 1))))) *
          deltaFun d 0 -
         ((1 + 0 - lam2Fun d 0) * lam1Fun d 0 ^ (p / 2) +
          (lam1Fun d 0 - (1 + 0)) * lam2Fun d 0 ^ (p / 2)) * (2 * (1 - d) / (1 + d))) /
        deltaFun d 0 ^ 2 = p / (1 + d) - (1 - d ^ p) / (1 + d) ^ 2 := by
      rw [hdel0, hl1_0, hl2_0, Real.one_rpow, hdp]
      field_simp [h1d2.ne', h1pd.ne']; ring
    rw [← hval]
    exact hquot
  have hg := hq.rpow_const (p := 1 / p) (Or.inl (by rw [hq0]; norm_num))
  have hval2 : (p / (1 + d) - (1 - d ^ p) / (1 + d) ^ 2) * (1 / p) * qFun p d 0 ^ (1 / p - 1) =
      hFun p d := by
    rw [hq0, Real.one_rpow, mul_one]
    simp only [hFun]; field_simp [hp.ne', h1pd.ne']
  rw [← hval2]
  exact hg

lemma hasDerivAt_hFun {p d : ℝ} (hp : 0 < p) (hd : 0 < d) :
    HasDerivAt (hFun p) (hDeriv p d) d := by
  have h1pd : 1 + d ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => 1 / (1 + x)) (-(1 / (1 + d) ^ 2)) d := by
    have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 d := by
      simpa using (hasDerivAt_id d).const_add 1
    have h := (hasDerivAt_const d (1 : ℝ)).fun_div ha h1pd
    have hval : (0 * (1 + d) - 1 * 1) / (1 + d) ^ 2 = -(1 / (1 + d) ^ 2) := by
      field_simp [h1pd]; ring
    rw [← hval]; exact h
  have h2 : HasDerivAt (fun x : ℝ => (1 - x ^ p) / (p * (1 + x) ^ 2))
      (-(p * d ^ (p - 1) * (1 + d) + 2 * (1 - d ^ p)) / (p * (1 + d) ^ 3)) d := by
    have hnum : HasDerivAt (fun x : ℝ => 1 - x ^ p) (-(p * d ^ (p - 1))) d := by
      have hx : HasDerivAt (fun x : ℝ => x ^ p) (p * d ^ (p - 1)) d := by
        simpa using (hasDerivAt_id d).rpow_const (p := p) (Or.inl hd.ne')
      have h := (hasDerivAt_const d (1 : ℝ)).fun_sub hx
      simpa using h
    have hden : HasDerivAt (fun x : ℝ => p * (1 + x) ^ 2) (2 * p * (1 + d)) d := by
      have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 d := by
        simpa using (hasDerivAt_id d).const_add 1
      have hsq : HasDerivAt (fun x : ℝ => (1 + x) ^ 2) (2 * (1 + d)) d := by
        have h := ha.fun_pow 2
        have hv : (2 : ℝ) * (1 + d) ^ (2 - 1) * 1 = 2 * (1 + d) := by ring
        simpa [hv] using h
      have hm := hsq.const_mul p
      have hv : p * (2 * (1 + d)) = 2 * p * (1 + d) := by ring
      rwa [hv] at hm
    have hq := hnum.fun_div hden (mul_ne_zero hp.ne' (pow_ne_zero 2 h1pd))
    have hval : (-(p * d ^ (p - 1)) * (p * (1 + d) ^ 2) - (1 - d ^ p) * (2 * p * (1 + d))) /
        (p * (1 + d) ^ 2) ^ 2 =
        -(p * d ^ (p - 1) * (1 + d) + 2 * (1 - d ^ p)) / (p * (1 + d) ^ 3) := by
      field_simp [hp.ne', h1pd]; ring
    rw [← hval]; exact hq
  have h := h1.fun_sub h2
  have hval : -(1 / (1 + d) ^ 2) -
      -(p * d ^ (p - 1) * (1 + d) + 2 * (1 - d ^ p)) / (p * (1 + d) ^ 3) = hDeriv p d := by
    simp only [hDeriv]; ring
  rw [← hval]; exact h

lemma hasDerivAt_hDeriv_one {p : ℝ} (hp : 0 < p) :
    hDeriv p 1 = 0 ∧ HasDerivAt (hDeriv p) ((p - 2) / 4) 1 := by
  have h0 : hDeriv p 1 = 0 := by
    simp only [hDeriv, Real.one_rpow]
    field_simp [hp.ne']; ring
  refine ⟨h0, ?_⟩
  have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_add 1
  have h1 : HasDerivAt (fun x : ℝ => -(1 / (1 + x) ^ 2)) (1 / 4) 1 := by
    have ha : HasDerivAt (fun x : ℝ => (1 + x) ^ 2) 4 1 := by
      have h := hlin.fun_pow 2
      have hv : ((2 : ℕ) : ℝ) * (1 + 1) ^ (2 - 1) * 1 = 4 := by norm_num
      rwa [hv] at h
    have h := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_div ha (by norm_num)).fun_neg
    have hv : -((0 * (1 + 1) ^ 2 - 1 * 4) / ((1 + 1) ^ 2) ^ 2) = (1 / 4 : ℝ) := by norm_num
    rwa [hv] at h
  have h2 : HasDerivAt (fun x : ℝ => (p * x ^ (p - 1) * (1 + x) + 2 * (1 - x ^ p)) / (p * (1 + x) ^ 3))
      ((p - 3) / 4) 1 := by
    have hxp1 : HasDerivAt (fun x : ℝ => x ^ (p - 1)) (p - 1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).rpow_const (p := p - 1) (Or.inl one_ne_zero)
    have hxp : HasDerivAt (fun x : ℝ => x ^ p) p 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).rpow_const (p := p) (Or.inl one_ne_zero)
    have hterm1 : HasDerivAt (fun x : ℝ => p * x ^ (p - 1) * (1 + x))
        (p * (p - 1) * 2 + p) 1 := by
      have h := (hxp1.const_mul p).fun_mul hlin
      have hv : p * (p - 1) * (1 + 1) + p * (1 : ℝ) ^ (p - 1) * 1 = p * (p - 1) * 2 + p := by
        rw [Real.one_rpow]; ring
      rwa [hv] at h
    have hterm2 : HasDerivAt (fun x : ℝ => 2 * (1 - x ^ p)) (-(2 * p)) 1 := by
      have h := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub hxp).const_mul 2
      have hv : 2 * (0 - p) = -(2 * p) := by ring
      rwa [hv] at h
    have hnum := hterm1.fun_add hterm2
    have hden : HasDerivAt (fun x : ℝ => p * (1 + x) ^ 3) (12 * p) 1 := by
      have h := (hlin.fun_pow 3).const_mul p
      have hv : p * (((3 : ℕ) : ℝ) * (1 + 1) ^ (3 - 1) * 1) = 12 * p := by norm_num; ring
      rwa [hv] at h
    have hq := hnum.fun_div hden (by positivity)
    have hv : ((p * (p - 1) * 2 + p + -(2 * p)) * (p * (1 + 1) ^ 3) -
        (p * (1 : ℝ) ^ (p - 1) * (1 + 1) + 2 * (1 - (1 : ℝ) ^ p)) * (12 * p)) /
        (p * (1 + 1) ^ 3) ^ 2 = (p - 3) / 4 := by
      simp only [Real.one_rpow]; field_simp [hp.ne']; ring
    rwa [hv] at hq
  have h := h1.fun_add h2
  have hv : 1 / 4 + (p - 3) / 4 = (p - 2) / 4 := by ring
  rwa [hv] at h

private lemma hasDerivAt_comp_one_sub {F : ℝ → ℝ} {F' x : ℝ} (hF : HasDerivAt F F' (1 - x)) :
    HasDerivAt (fun t : ℝ => F (1 - t)) (-F') x := by
  have hd : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
  simpa [Function.comp_def, mul_neg_one] using hF.comp x hd

private lemma hasDerivAt_comp_one_sub_two {F : ℝ → ℝ} {F' x : ℝ} (hF : HasDerivAt F F' (1 - 2 * x)) :
    HasDerivAt (fun t : ℝ => F (1 - 2 * t)) (-2 * F') x := by
  have hd : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul 2)
    have hv : (0 : ℝ) - 2 * 1 = -2 := by norm_num
    simpa [hv] using h
  simpa [Function.comp_def, mul_comm] using hF.comp x hd

private lemma exists_eps_G_pos {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 4),
      0 < 2 * hFun p (1 - ε) - 1 / 2 - hFun p (1 - 2 * ε) := by
  let G : ℝ → ℝ := fun t => 2 * hFun p (1 - t) - 1 / 2 - hFun p (1 - 2 * t)
  let G' : ℝ → ℝ := fun t => -2 * hDeriv p (1 - t) + 2 * hDeriv p (1 - 2 * t)
  have hG0 : G 0 = 0 := by
    simp only [G, sub_zero, mul_zero, hFun, Real.one_rpow]; norm_num
  obtain ⟨hhd0, hhd⟩ := hasDerivAt_hDeriv_one hp0
  have hG'0 : G' 0 = 0 := by simp [G', hhd0]
  have hdG : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), HasDerivAt G (G' t) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h12t : 0 < 1 - 2 * t := by linarith [ht.2]
    have hc1 := (hasDerivAt_comp_one_sub (hasDerivAt_hFun hp0 h1t)).const_mul 2
    have hc2 := hasDerivAt_comp_one_sub_two (hasDerivAt_hFun hp0 h12t)
    have h := (hc1.fun_sub (hasDerivAt_const t (1 / 2 : ℝ))).fun_sub hc2
    have hv : 2 * -hDeriv p (1 - t) - 0 - -2 * hDeriv p (1 - 2 * t) = G' t := by
      simp only [G']; ring
    rw [← hv]; exact h
  have hdG' : HasDerivAt G' ((2 - p) / 2) 0 := by
    have hhd1 : HasDerivAt (hDeriv p) ((p - 2) / 4) (1 - (0 : ℝ)) := by simpa using hhd
    have hhd2 : HasDerivAt (hDeriv p) ((p - 2) / 4) (1 - 2 * (0 : ℝ)) := by simpa using hhd
    have hc1 := (hasDerivAt_comp_one_sub hhd1).const_mul (-2 : ℝ)
    have hc2 := (hasDerivAt_comp_one_sub_two hhd2).const_mul (2 : ℝ)
    have h := hc1.fun_add hc2
    have hv : -2 * -((p - 2) / 4) + 2 * (-2 * ((p - 2) / 4)) = (2 - p) / 2 := by ring
    rw [← hv]; exact h
  exact exists_pos_of_zero_deriv_pos_second_deriv hG0 hG'0
    (by norm_num : (0 : ℝ) < 1 / 4) hdG hdG' (by linarith)

private lemma symModulusOpNorm_two_smul_matM {p d b : ℝ} (hp0 : 0 < p) :
    symModulusOpNorm p (((2 : ℝ) : ℂ) • matM d b) = 2 * symModulusOpNorm p (matM d b) := by
  unfold symModulusOpNorm symModulus
  have h1 : (((2 : ℝ) : ℂ) • matM d b)ᴴ * (((2 : ℝ) : ℂ) • matM d b) =
      ((4 : ℝ) : ℂ) • ((matM d b)ᴴ * matM d b) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h2 : (((2 : ℝ) : ℂ) • matM d b) * (((2 : ℝ) : ℂ) • matM d b)ᴴ =
      ((4 : ℝ) : ℂ) • (matM d b * (matM d b)ᴴ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hscale : ∀ (r c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ), 0 < c → A.PosSemidef →
      psdRpow r ((c : ℂ) • A) = ((c ^ r : ℝ) : ℂ) • psdRpow r A := by
    intro r c A hc hA
    let U := hA.isHermitian.eigenvectorUnitary
    have hspecA : A = (U : Matrix (Fin 2) (Fin 2) ℂ) *
        diagonal (fun i : Fin 2 => (hA.isHermitian.eigenvalues i : ℂ)) *
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hA.isHermitian.spectral_theorem
    have hD_herm : (diagonal (fun i : Fin 2 => (hA.isHermitian.eigenvalues i : ℂ))).IsHermitian := by
      rw [isHermitian_diagonal_iff]; intro i; show star _ = _; simp
    have hcD_herm : (diagonal (fun i : Fin 2 => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ))).IsHermitian := by
      rw [isHermitian_diagonal_iff]; intro i; show star _ = _; simp
    have hcA : (c : ℂ) • A = (U : Matrix (Fin 2) (Fin 2) ℂ) *
        diagonal (fun i : Fin 2 => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) *
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      conv_lhs => rw [hspecA]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hcA, psdRpow_conj_unitary r U hcD_herm, psdRpow_diagonal]
    conv_rhs => rw [hspecA, psdRpow_conj_unitary r U hD_herm, psdRpow_diagonal]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j; by_cases h : i = j
    · subst h
      simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      norm_cast
      exact Real.mul_rpow hc.le (hA.eigenvalues_nonneg i)
    · simp [h]
  rw [h1, h2,
    hscale (p / 2) 4 _ (by norm_num) (posSemidef_conjTranspose_mul_self _),
    hscale (p / 2) 4 _ (by norm_num) (posSemidef_self_mul_conjTranspose _),
    ← smul_add, smul_comm,
    hscale (1 / p) ((4 : ℝ) ^ (p / 2)) _ (by positivity) (symModulus_inner_posSemidef p _),
    norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have h4 : (4 : ℝ) ^ (p / 2 * (1 / p)) = 2 := by
    have hexp : p / 2 * (1 / p) = 1 / 2 := by field_simp [hp0.ne']
    rw [hexp, ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h4]

/-- **定理 1（情形 A：$0 < p < 2$）**：
对任意 $n \ge 2$ 与 $0 < p < 2$，存在 $X, Y \in \mathbb{M}_n(\mathbb{C})$ 使算子范数三角不等式失效。
**Theorem 1 (Case A: $0 < p < 2$)**: Operator-norm triangle inequality fails for all $0 < p < 2$. -/
theorem opNorm_triangle_fails_of_lt_two {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    ¬ SatisfiesTriangleIneq (symModulusOpNorm (n := n) p) := by
  obtain ⟨ε, hε, hGε⟩ := exists_eps_G_pos hp0 hp2
  have hd1_0 : 0 < 1 - ε := by linarith [hε.2]
  have hd1_1 : 1 - ε < 1 := by linarith [hε.1]
  have hd2_0 : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hd2_1 : 1 - 2 * ε < 1 := by linarith [hε.1]
  let Ψ : ℝ → ℝ := fun u => 2 * gFun p (1 - ε) u - Real.sqrt (1 + u) - gFun p (1 - 2 * ε) u
  obtain ⟨hg1_0, hdg1⟩ := hasDerivAt_gFun_zero hp0 hd1_0 hd1_1
  obtain ⟨hg2_0, hdg2⟩ := hasDerivAt_gFun_zero hp0 hd2_0 hd2_1
  have hdsqrt : HasDerivAt (fun u : ℝ => Real.sqrt (1 + u)) (1 / 2) 0 := by
    have h1u : HasDerivAt (fun u : ℝ => 1 + u) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have h := h1u.sqrt (by norm_num : (1 : ℝ) + 0 ≠ 0)
    have hv : (1 : ℝ) / (2 * Real.sqrt (1 + 0)) = 1 / 2 := by norm_num
    rwa [hv] at h
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, hg1_0, hg2_0]; ring
  have hdΨ : HasDerivAt Ψ (2 * hFun p (1 - ε) - 1 / 2 - hFun p (1 - 2 * ε)) 0 :=
    ((hdg1.const_mul 2).fun_sub hdsqrt).fun_sub hdg2
  obtain ⟨u, hu, hΨu⟩ := exists_pos_of_zero_hasDerivAt_pos hΨ0 hdΨ hGε zero_lt_one
  set b : ℝ := Real.sqrt u
  have hb2 : b ^ 2 = u := Real.sq_sqrt hu.1.le
  intro htri
  have hspec := htri (embed2 hn (matM 1 b)) (embed2 hn (matM (1 - 2 * ε) b))
  have hsum_mat : matM 1 b + matM (1 - 2 * ε) b = ((2 : ℝ) : ℂ) • matM (1 - ε) b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matM] <;> ring
  rw [← embed2_add, hsum_mat,
    symModulusOpNorm_embed2 hn hp0, symModulusOpNorm_embed2 hn hp0, symModulusOpNorm_embed2 hn hp0,
    symModulusOpNorm_two_smul_matM hp0, symModulusOpNorm_matM_one hp0,
    symModulusOpNorm_matM_eq hp0 hd1_0 hd1_1,
    symModulusOpNorm_matM_eq hp0 hd2_0 hd2_1, hb2] at hspec
  simp only [Ψ] at hΨu
  linarith

end MatrixFamilyBelowTwo

end BourinZhangConj87
