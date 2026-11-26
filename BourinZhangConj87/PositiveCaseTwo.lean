import BourinZhangConj87.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# 定理 1（正面方向：$p = 2$）：二次对称模对一切对称范数均构成弱酉不变范数
# Theorem 1 (Positive Direction: $p = 2$): $|X|_{2,\mathrm{sym}}$ Induces a Weakly Unitarily Invariant Norm for Every Symmetric Norm

本文件对任意维数 $n$ 与 $\mathbb{M}_n(\mathbb{C})$ 上**任意对称（双边酉不变）范数** $N$，
给出自包含的严格证明：泛函 $X \mapsto N(|X|_{2,\mathrm{sym}})$ 是 $\mathbb{M}_n(\mathbb{C})$ 上的弱酉不变范数。

This file provides a self-contained proof that for any dimension $n$ and **every** symmetric
(unitarily invariant) norm $N$ on $\mathbb{M}_n(\mathbb{C})$, the functional
$X \mapsto N(|X|_{2,\mathrm{sym}})$ is a weakly unitarily invariant norm.

## 证明核心 / Proof Outline (Polar Factorization + Russo–Dye Decomposition)
1. 构造实线性堆叠映射 / Define the $\mathbb{R}$-linear stacking map
   $\Phi(X) := \frac{1}{\sqrt{2}}\binom{X}{X^*} \in \mathbb{M}_{(n+n) \times n}(\mathbb{C})$,
   satisfying $\Phi(X)^* \Phi(X) = \frac{X^* X + X X^*}{2} = |X|_{2,\mathrm{sym}}^2$.
2. 对 $\Phi(X+Y)$ 作等距极分解 / Take an isometric polar factorization
   $\Phi(X+Y) = W |X+Y|_{2,\mathrm{sym}}$ with $W^* W = I_n$, giving
   $|X+Y|_{2,\mathrm{sym}} = W^* \Phi(X) + W^* \Phi(Y)$.
3. 对任意 $Z \in \mathbb{M}_n(\mathbb{C})$ 构造压缩矩阵 $K$（$\|K\|_\infty \le 1$）/ Construct a contraction $K$
   with $\|K\|_\infty \le 1$ such that $W^* \Phi(Z) = K |Z|_{2,\mathrm{sym}}$.
4. （Russo–Dye / Fan–Hoffman 分解）任意压缩矩阵 $K$ 可表为两个酉矩阵的中点
   / Every contraction $K$ is the midpoint of two unitaries $K = \frac{1}{2}(U_1 + U_2)$
   via $K = U P$ and $U_{1,2} = U(P \pm i\sqrt{I - P^2})$.
5. 结合 $N$ 的三角不等式与左酉不变性即得
   / By subadditivity and left unitary invariance of $N$,
   $N(W^* \Phi(Z)) = N(\frac{1}{2}U_1|Z|_{2,\mathrm{sym}} + \frac{1}{2}U_2|Z|_{2,\mathrm{sym}}) \le N(|Z|_{2,\mathrm{sym}})$,
   yielding $N(|X+Y|_{2,\mathrm{sym}}) \le N(|X|_{2,\mathrm{sym}}) + N(|Y|_{2,\mathrm{sym}})$.
-/

open Matrix Complex
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace BourinZhangConj87

section PositiveCaseTwo

variable {n : ℕ}

lemma psdRpow_one_of_posSemidef {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    psdRpow 1 A = A := by
  unfold psdRpow
  rw [hA.isHermitian.cfc_eq, IsHermitian.cfc]
  conv_rhs => rw [hA.isHermitian.spectral_theorem]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp [Real.rpow_one]
  · simp [h]

lemma psdRpow_half_mul_self {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    psdRpow (1 / 2) A * psdRpow (1 / 2) A = A := by
  unfold psdRpow
  rw [hA.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  conv_rhs => rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
  let U : Matrix (Fin n) (Fin n) ℂ := hA.isHermitian.eigenvectorUnitary
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hmul : (U * diagonal (RCLike.ofReal ∘ (fun t : ℝ => t ^ (1 / 2 : ℝ)) ∘ hA.isHermitian.eigenvalues) * star U) *
      (U * diagonal (RCLike.ofReal ∘ (fun t : ℝ => t ^ (1 / 2 : ℝ)) ∘ hA.isHermitian.eigenvalues) * star U) =
      U * (diagonal (RCLike.ofReal ∘ (fun t : ℝ => t ^ (1 / 2 : ℝ)) ∘ hA.isHermitian.eigenvalues) *
        diagonal (RCLike.ofReal ∘ (fun t : ℝ => t ^ (1 / 2 : ℝ)) ∘ hA.isHermitian.eigenvalues)) * star U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU, Matrix.one_mul]
  change (U * diagonal (RCLike.ofReal ∘ (fun t : ℝ => t ^ (1 / 2 : ℝ)) ∘ hA.isHermitian.eigenvalues) * star U) *
      (U * diagonal (RCLike.ofReal ∘ (fun t : ℝ => t ^ (1 / 2 : ℝ)) ∘ hA.isHermitian.eigenvalues) * star U) =
      U * diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * star U
  rw [hmul, diagonal_mul_diagonal]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h
    simp only [diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_real_eq_id]
    norm_cast
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  · simp [h]

lemma symModulus_two_eq (X : Matrix (Fin n) (Fin n) ℂ) :
    symModulus 2 X = psdRpow (1 / 2) ((1 / 2 : ℝ) • (Xᴴ * X + X * Xᴴ)) := by
  unfold symModulus
  have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
  rw [hdiv, psdRpow_one_of_posSemidef (posSemidef_conjTranspose_mul_self X),
    psdRpow_one_of_posSemidef (posSemidef_self_mul_conjTranspose X)]

lemma symModulus_two_sq (X : Matrix (Fin n) (Fin n) ℂ) :
    symModulus 2 X * symModulus 2 X = (1 / 2 : ℝ) • (Xᴴ * X + X * Xᴴ) := by
  rw [symModulus_two_eq]
  have hpos : ((1 / 2 : ℝ) • (Xᴴ * X + X * Xᴴ)).PosSemidef :=
    ((posSemidef_conjTranspose_mul_self X).add (posSemidef_self_mul_conjTranspose X)).smul
      (by norm_num)
  exact psdRpow_half_mul_self hpos

lemma psdRpow_smul_nonneg {r c : ℝ} (hc : 0 ≤ c)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    psdRpow r (c • A) = (c ^ r) • psdRpow r A := by
  let U := hA.isHermitian.eigenvectorUnitary
  have hspecA : A = (U : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i : Fin n => (hA.isHermitian.eigenvalues i : ℂ)) *
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hA.isHermitian.spectral_theorem
  have hD_herm : (diagonal (fun i : Fin n => (hA.isHermitian.eigenvalues i : ℂ))).IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro i; show star _ = _; simp
  have hcD_herm : (diagonal (fun i : Fin n => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ))).IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro i; show star _ = _; simp
  have hcA : c • A = (U : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i : Fin n => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) *
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    conv_lhs => rw [hspecA]
    rw [← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]
  rw [hcA, psdRpow_conj_unitary r U hcD_herm, psdRpow_diagonal]
  conv_rhs => rw [hspecA, psdRpow_conj_unitary r U hD_herm, psdRpow_diagonal]
  rw [← smul_mul_assoc, ← mul_smul_comm]
  congr 2
  ext i j; by_cases h : i = j
  · subst h
    simp only [diagonal_apply_eq, Matrix.smul_apply, Complex.real_smul]
    norm_cast
    exact Real.mul_rpow hc (hA.eigenvalues_nonneg i)
  · simp [h]

lemma symModulus_two_smul (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    symModulus 2 (c • X) = ‖c‖ • symModulus 2 X := by
  rw [symModulus_two_eq, symModulus_two_eq]
  have h1 : (c • X)ᴴ * (c • X) = (‖c‖ ^ 2) • (Xᴴ * X) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    linear_combination (star (X k i) * X k j) * hcc
  have h2 : (c • X) * (c • X)ᴴ = (‖c‖ ^ 2) • (X * Xᴴ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    linear_combination (X i k * star (X j k)) * hcc
  have hpos : ((1 / 2 : ℝ) • (Xᴴ * X + X * Xᴴ)).PosSemidef :=
    ((posSemidef_conjTranspose_mul_self X).add (posSemidef_self_mul_conjTranspose X)).smul
      (by norm_num)
  rw [h1, h2, ← smul_add, smul_comm, psdRpow_smul_nonneg (sq_nonneg ‖c‖) hpos]
  have hnorm : (‖c‖ ^ 2) ^ (1 / 2 : ℝ) = ‖c‖ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg c)]
  rw [hnorm]

lemma symModulus_two_eq_zero_iff (X : Matrix (Fin n) (Fin n) ℂ) :
    symModulus 2 X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have hsq := symModulus_two_sq X
    rw [h, Matrix.zero_mul] at hsq
    have hsum : Xᴴ * X + X * Xᴴ = 0 := by
      have h2 := congr_arg ((2 : ℝ) • ·) hsq.symm
      simpa [smul_smul] using h2
    have hle1 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ Xᴴ * X :=
      (posSemidef_conjTranspose_mul_self X).nonneg
    have hle2 : Xᴴ * X ≤ 0 := by
      rw [Matrix.le_iff, zero_sub]
      have hneg : -(Xᴴ * X) = X * Xᴴ := by
        calc -(Xᴴ * X) = -(Xᴴ * X) + (Xᴴ * X + X * Xᴴ) := by rw [hsum, add_zero]
          _ = X * Xᴴ := by abel
      rw [hneg]
      exact posSemidef_self_mul_conjTranspose X
    have hXX : Xᴴ * X = 0 := le_antisymm hle2 hle1
    have hnorm : ‖X‖ * ‖X‖ = 0 := by rw [← l2_opNorm_conjTranspose_mul_self, hXX, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)
  · rintro rfl
    have h0 := symModulus_two_smul (0 : ℂ) (0 : Matrix (Fin n) (Fin n) ℂ)
    simpa using h0

lemma symModulus_two_unitary_conj (U : Matrix.unitaryGroup (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    symModulus 2 ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * X * (U : Matrix (Fin n) (Fin n) ℂ)) =
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * symModulus 2 X * (U : Matrix (Fin n) (Fin n) ℂ) := by
  have hU1 : (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self U
  have h1 : ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * X * (U : Matrix (Fin n) (Fin n) ℂ))ᴴ *
      ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * X * (U : Matrix (Fin n) (Fin n) ℂ)) =
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Xᴴ * X) * (U : Matrix (Fin n) (Fin n) ℂ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ), hU1, Matrix.one_mul]
  have h2 : ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * X * (U : Matrix (Fin n) (Fin n) ℂ)) *
      ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * X * (U : Matrix (Fin n) (Fin n) ℂ))ᴴ =
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (X * Xᴴ) * (U : Matrix (Fin n) (Fin n) ℂ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ), hU1, Matrix.one_mul]
  have hinner : ((1 / 2 : ℝ) • (Xᴴ * X + X * Xᴴ)).IsHermitian :=
    (((posSemidef_conjTranspose_mul_self X).add (posSemidef_self_mul_conjTranspose X)).smul
      (by norm_num)).isHermitian
  rw [symModulus_two_eq, symModulus_two_eq, h1, h2]
  let V : Matrix.unitaryGroup (Fin n) ℂ := star U
  have hV : (V : Matrix (Fin n) (Fin n) ℂ) = (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := rfl
  have hV_conj : (V : Matrix (Fin n) (Fin n) ℂ)ᴴ = (U : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hV, Matrix.conjTranspose_conjTranspose]
  have hcomb : (1 / 2 : ℝ) •
      ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Xᴴ * X) * (U : Matrix (Fin n) (Fin n) ℂ) +
       (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (X * Xᴴ) * (U : Matrix (Fin n) (Fin n) ℂ)) =
      (V : Matrix (Fin n) (Fin n) ℂ) * ((1 / 2 : ℝ) • (Xᴴ * X + X * Xᴴ)) *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [hV_conj, hV, mul_smul_comm, smul_mul_assoc, Matrix.mul_add, Matrix.add_mul]
  rw [hcomb, psdRpow_conj_unitary (1 / 2) V hinner, hV_conj, hV]

private lemma toEuclideanLin_ofLp {m : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    (Matrix.toEuclideanLin M x).ofLp = M *ᵥ x.ofLp := rfl

private lemma toEuclideanLin_mul {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  rw [toEuclideanLin_ofLp, toEuclideanLin_ofLp, toEuclideanLin_ofLp, Matrix.mulVec_mulVec]

/-- 欧氏空间中矩形矩阵伴随内积恒等式：$\langle M x, y \rangle = \langle x, M^* y \rangle$。 -/
lemma inner_toEuclideanLin_conjTranspose {m : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (y : EuclideanSpace ℂ (Fin m)) :
    inner ℂ (Matrix.toEuclideanLin M x) y = inner ℂ x (Matrix.toEuclideanLin Mᴴ y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    toEuclideanLin_ofLp, toEuclideanLin_ofLp]
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **等距极分解**：若 $A \in \mathbb{M}_{m \times n}(\mathbb{C})$（$m \ge n$）与 $P \succeq 0$
满足 $A^* A = P^2$，则存在等距矩阵 $W \in \mathbb{M}_{m \times n}(\mathbb{C})$（$W^* W = I_n$）使 $W P = A$。
Isometric polar factorization: if $A^* A = P^2$ ($P \succeq 0, m \ge n$), then $A = W P$ with $W^* W = I_n$. -/
lemma exists_isometry_mul_eq {m : ℕ} (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℂ) {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosSemidef) (hAA : Aᴴ * A = P * P) :
    ∃ W : Matrix (Fin m) (Fin n) ℂ, Wᴴ * W = 1 ∧ W * P = A := by
  let bP := hP.isHermitian.eigenvectorBasis
  let lam := hP.isHermitian.eigenvalues
  let posIdx := {i : Fin n // 0 < lam i}
  let zeroIdx := {i : Fin n // ¬ 0 < lam i}
  let f : posIdx → EuclideanSpace ℂ (Fin m) := fun i =>
    ((lam i.1)⁻¹ : ℂ) • Matrix.toEuclideanLin A (bP i.1)
  have hinner_A : ∀ i j : Fin n,
      inner ℂ (Matrix.toEuclideanLin A (bP i)) (Matrix.toEuclideanLin A (bP j)) =
        (lam i : ℂ) * (lam j : ℂ) * (if i = j then 1 else 0) := by
    intro i j
    rw [inner_toEuclideanLin_conjTranspose, ← toEuclideanLin_mul, hAA]
    have hP2 : Matrix.toEuclideanLin (P * P) (bP j) = ((lam j : ℂ) * (lam j : ℂ)) • bP j := by
      ext k
      rw [toEuclideanLin_ofLp, ← Matrix.mulVec_mulVec,
        hP.isHermitian.mulVec_eigenvectorBasis j, Matrix.mulVec_smul,
        hP.isHermitian.mulVec_eigenvectorBasis j]
      simp [bP, lam, Complex.real_smul, mul_assoc]
    rw [hP2, inner_smul_right, orthonormal_iff_ite.mp bP.orthonormal i j]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hf_ortho : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [f, inner_smul_left, inner_smul_right, hinner_A i.1 j.1]
    have hi : (lam i.1 : ℂ) ≠ 0 := by exact_mod_cast i.2.ne'
    have hj : (lam j.1 : ℂ) ≠ 0 := by exact_mod_cast j.2.ne'
    have hstar : starRingEnd ℂ (lam i.1 : ℂ)⁻¹ = (lam i.1 : ℂ)⁻¹ := by simp
    rw [hstar]
    by_cases hij : i = j
    · subst hij; simp [hi]
    · have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, hij']
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := Submodule.span ℂ (Set.range f)
  have hfinS : Module.finrank ℂ S = Fintype.card posIdx :=
    finrank_span_eq_card hf_ortho.linearIndependent
  have hfinOrth : Fintype.card zeroIdx ≤ Module.finrank ℂ Sᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin, hfinS] at hsum
    have hcard : Fintype.card posIdx + Fintype.card zeroIdx = n := by
      rw [← Fintype.card_sum]
      exact (Fintype.card_congr (Equiv.sumCompl (fun i : Fin n => 0 < lam i))).trans
        (Fintype.card_fin n)
    omega
  let bOrth := stdOrthonormalBasis ℂ Sᗮ
  let emb : zeroIdx ↪ Fin (Module.finrank ℂ Sᗮ) :=
    (Fintype.equivFin zeroIdx).toEmbedding.trans (Fin.castLEOrderEmb hfinOrth).toEmbedding
  let g : Fin n → EuclideanSpace ℂ (Fin m) := fun i =>
    if h : 0 < lam i then f ⟨i, h⟩ else (bOrth (emb ⟨i, h⟩) : EuclideanSpace ℂ (Fin m))
  have hg_ortho : Orthonormal ℂ g := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : 0 < lam i <;> by_cases hj : 0 < lam j
    · simp only [g, hi, hj, dite_true]
      have h := orthonormal_iff_ite.mp hf_ortho ⟨i, hi⟩ ⟨j, hj⟩
      have hiff : (⟨i, hi⟩ : posIdx) = ⟨j, hj⟩ ↔ i = j := by simp [Subtype.ext_iff]
      simpa [hiff] using h
    · simp only [g, hi, hj, dite_true, dite_false]
      have hmem1 : f ⟨i, hi⟩ ∈ S := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have hmem2 : (bOrth (emb ⟨j, hj⟩) : EuclideanSpace ℂ (Fin m)) ∈ Sᗮ :=
        (bOrth (emb ⟨j, hj⟩)).2
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [ite_eq_right (fun h => (hne h).elim)]
      exact (Submodule.mem_orthogonal S _).mp hmem2 _ hmem1
    · simp only [g, hi, hj, dite_true, dite_false]
      have hmem1 : (bOrth (emb ⟨i, hi⟩) : EuclideanSpace ℂ (Fin m)) ∈ Sᗮ :=
        (bOrth (emb ⟨i, hi⟩)).2
      have hmem2 : f ⟨j, hj⟩ ∈ S := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      rw [ite_eq_right (fun h => (hne h).elim), ← inner_conj_symm,
        (Submodule.mem_orthogonal S _).mp hmem1 _ hmem2, map_zero]
    · simp only [g, hi, hj, dite_false]
      have h := orthonormal_iff_ite.mp bOrth.orthonormal (emb ⟨i, hi⟩) (emb ⟨j, hj⟩)
      have hiff : emb ⟨i, hi⟩ = emb ⟨j, hj⟩ ↔ i = j := by
        rw [emb.injective.eq_iff, Subtype.ext_iff]
      simpa [hiff, Submodule.coe_inner] using h
  let L : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) := bP.toBasis.constr ℂ g
  let W : Matrix (Fin m) (Fin n) ℂ := Matrix.toEuclideanLin.symm L
  have hW_lin : Matrix.toEuclideanLin W = L := Matrix.toEuclideanLin.apply_symm_apply L
  have hW_bP : ∀ i : Fin n, Matrix.toEuclideanLin W (bP i) = g i := fun i => by
    rw [hW_lin, ← bP.coe_toBasis]
    exact bP.toBasis.constr_basis ℂ g i
  have hW_iso : Wᴴ * W = 1 := by
    apply Matrix.toEuclideanLin.injective
    apply bP.toBasis.ext
    intro i
    change Matrix.toEuclideanLin (Wᴴ * W) (bP i) =
      Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℂ) (bP i)
    apply ext_inner_left ℂ
    intro v
    have hbasis : ∀ j : Fin n,
        inner ℂ (bP j) (Matrix.toEuclideanLin (Wᴴ * W) (bP i)) =
          inner ℂ (bP j) (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℂ) (bP i)) := by
      intro j
      rw [toEuclideanLin_mul, ← inner_toEuclideanLin_conjTranspose, hW_bP j, hW_bP i,
        orthonormal_iff_ite.mp hg_ortho j i]
      have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℂ) (bP i) = bP i := by
        ext k; rw [toEuclideanLin_ofLp, Matrix.one_mulVec]
      rw [h1, orthonormal_iff_ite.mp bP.orthonormal j i]
    rw [← bP.sum_repr' v]
    simp only [sum_inner, inner_smul_left, hbasis]
  have hWP : W * P = A := by
    apply Matrix.toEuclideanLin.injective
    apply bP.toBasis.ext
    intro i
    change Matrix.toEuclideanLin (W * P) (bP i) = Matrix.toEuclideanLin A (bP i)
    have hPi : Matrix.toEuclideanLin P (bP i) = (lam i : ℂ) • bP i := by
      ext k
      rw [toEuclideanLin_ofLp, hP.isHermitian.mulVec_eigenvectorBasis i]
      simp [bP, lam, Complex.real_smul]
    rw [toEuclideanLin_mul, hPi, map_smul, hW_bP i]
    by_cases hi : 0 < lam i
    · simp only [g, hi, dite_true, f, smul_smul]
      have hne : (lam i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
      rw [mul_inv_cancel₀ hne, one_smul]
    · have hzero : lam i = 0 := le_antisymm (not_lt.mp hi) (hP.eigenvalues_nonneg i)
      rw [hzero, Complex.ofReal_zero, zero_smul]
      have hnorm0 : inner ℂ (Matrix.toEuclideanLin A (bP i)) (Matrix.toEuclideanLin A (bP i)) = 0 := by
        rw [hinner_A i i, hzero]; simp
      exact (inner_self_eq_zero.mp hnorm0).symm
  exact ⟨W, hW_iso, hWP⟩

/-- **Russo–Dye / Fan–Hoffman 压缩分解**：任意压缩矩阵 $K \in \mathbb{M}_n(\mathbb{C})$（$\|K\|_\infty \le 1$）
均可表为两个酉矩阵的中点 $K = \frac{1}{2}(U_1 + U_2)$。
Every contraction $K$ ($\|K\|_\infty \le 1$) is the midpoint of two unitary matrices. -/
lemma contraction_eq_avg_unitaries {K : Matrix (Fin n) (Fin n) ℂ} (hK : ‖K‖ ≤ 1) :
    ∃ U1 U2 : Matrix.unitaryGroup (Fin n) ℂ,
      K = ((1 / 2 : ℝ) : ℂ) • ((U1 : Matrix (Fin n) (Fin n) ℂ) + (U2 : Matrix (Fin n) (Fin n) ℂ)) := by
  let P : Matrix (Fin n) (Fin n) ℂ := psdRpow (1 / 2) (Kᴴ * K)
  have hP : P.PosSemidef := posSemidef_psdRpow (posSemidef_conjTranspose_mul_self K)
  have hPP : Kᴴ * K = P * P := (psdRpow_half_mul_self (posSemidef_conjTranspose_mul_self K)).symm
  obtain ⟨Umat, hUiso, hUP⟩ := exists_isometry_mul_eq le_rfl K hP hPP
  -- 证明 P 的所有特征值均落在 [0, 1]
  have hP_norm : ‖P‖ ≤ 1 := by
    have hsq : ‖P‖ * ‖P‖ ≤ 1 * 1 := by
      have h1 : ‖P‖ * ‖P‖ = ‖Pᴴ * P‖ := (l2_opNorm_conjTranspose_mul_self P).symm
      rw [h1, hP.isHermitian.eq, ← hPP, l2_opNorm_conjTranspose_mul_self]
      exact mul_le_mul hK hK (norm_nonneg K) zero_le_one
    nlinarith [norm_nonneg P]
  have hspec_le : ∀ i : Fin n, 0 ≤ hP.isHermitian.eigenvalues i ∧ hP.isHermitian.eigenvalues i ≤ 1 := by
    intro i
    refine ⟨hP.eigenvalues_nonneg i, ?_⟩
    have hvec := hP.isHermitian.mulVec_eigenvectorBasis i
    have hnorm_e : ‖hP.isHermitian.eigenvectorBasis i‖ = 1 :=
      hP.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hle := ContinuousLinearMap.le_opNorm (toEuclideanCLM (𝕜 := ℂ) P)
      (hP.isHermitian.eigenvectorBasis i)
    have hval : ‖toEuclideanCLM (𝕜 := ℂ) P (hP.isHermitian.eigenvectorBasis i)‖ =
        |hP.isHermitian.eigenvalues i| := by
      have heq : toEuclideanCLM (𝕜 := ℂ) P (hP.isHermitian.eigenvectorBasis i) =
          (hP.isHermitian.eigenvalues i : ℂ) • (hP.isHermitian.eigenvectorBasis i) := by
        ext k; simp [ofLp_toEuclideanCLM, hvec, Complex.real_smul]
      rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs, hnorm_e, mul_one]
    rw [hval, ← cstar_norm_def, hnorm_e, mul_one,
      abs_of_nonneg (hP.eigenvalues_nonneg i)] at hle
    exact hle.trans hP_norm
  let Up : Matrix (Fin n) (Fin n) ℂ := hP.isHermitian.eigenvectorUnitary
  have hUp_star : star Up * Up = 1 := Unitary.coe_star_mul_self hP.isHermitian.eigenvectorUnitary
  have hUp_mul_star : Up * star Up = 1 := Unitary.coe_mul_star_self hP.isHermitian.eigenvectorUnitary
  let dP : Fin n → ℂ := fun i => (hP.isHermitian.eigenvalues i : ℂ)
  let dQ : Fin n → ℂ := fun i => (Real.sqrt (1 - (hP.isHermitian.eigenvalues i) ^ 2) : ℂ)
  have hP_diag : P = Up * diagonal dP * star Up := by
    simpa [Up, dP, Unitary.conjStarAlgAut_apply, Function.comp_def]
      using hP.isHermitian.spectral_theorem
  let Q : Matrix (Fin n) (Fin n) ℂ := Up * diagonal dQ * star Up
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian]
    have hdiagQ : (diagonal dQ)ᴴ = diagonal dQ := by
      ext i j; by_cases h : i = j <;> simp [h, Ne.symm, dQ]
    simp only [Q, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hdiagQ, Matrix.mul_assoc]
  have hPQ : P * Q = Q * P := by
    rw [hP_diag]
    have h1 : (Up * diagonal dP * star Up) * (Up * diagonal dQ * star Up) =
        Up * (diagonal dP * diagonal dQ) * star Up := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star Up) Up, hUp_star, Matrix.one_mul]
    have h2 : (Up * diagonal dQ * star Up) * (Up * diagonal dP * star Up) =
        Up * (diagonal dQ * diagonal dP) * star Up := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star Up) Up, hUp_star, Matrix.one_mul]
    change (Up * diagonal dP * star Up) * (Up * diagonal dQ * star Up) =
      (Up * diagonal dQ * star Up) * (Up * diagonal dP * star Up)
    rw [h1, h2, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2; ext i j; by_cases h : i = j <;> simp [h, mul_comm]
  have hP2Q2 : P * P + Q * Q = 1 := by
    rw [hP_diag]
    have h1 : (Up * diagonal dP * star Up) * (Up * diagonal dP * star Up) =
        Up * diagonal (fun i => dP i * dP i) * star Up := by
      calc (Up * diagonal dP * star Up) * (Up * diagonal dP * star Up)
          = Up * (diagonal dP * ((star Up * Up) * (diagonal dP * star Up))) := by
            simp only [Matrix.mul_assoc]
        _ = Up * ((diagonal dP * diagonal dP) * star Up) := by
            rw [hUp_star, Matrix.one_mul, Matrix.mul_assoc]
        _ = Up * diagonal (fun i => dP i * dP i) * star Up := by
            rw [diagonal_mul_diagonal, Matrix.mul_assoc]
    have h2 : (Up * diagonal dQ * star Up) * (Up * diagonal dQ * star Up) =
        Up * diagonal (fun i => dQ i * dQ i) * star Up := by
      calc (Up * diagonal dQ * star Up) * (Up * diagonal dQ * star Up)
          = Up * (diagonal dQ * ((star Up * Up) * (diagonal dQ * star Up))) := by
            simp only [Matrix.mul_assoc]
        _ = Up * ((diagonal dQ * diagonal dQ) * star Up) := by
            rw [hUp_star, Matrix.one_mul, Matrix.mul_assoc]
        _ = Up * diagonal (fun i => dQ i * dQ i) * star Up := by
            rw [diagonal_mul_diagonal, Matrix.mul_assoc]
    change (Up * diagonal dP * star Up) * (Up * diagonal dP * star Up) +
        (Up * diagonal dQ * star Up) * (Up * diagonal dQ * star Up) = 1
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
    have hdiag1 : diagonal (fun i => dP i * dP i) + diagonal (fun i => dQ i * dQ i) = 1 := by
      ext i j
      by_cases h : i = j
      · subst h
        simp only [Matrix.add_apply, diagonal_apply_eq, Matrix.one_apply_eq, dP, dQ]
        norm_cast
        obtain ⟨h0, h1⟩ := hspec_le i
        have h1x : 0 ≤ 1 - hP.isHermitian.eigenvalues i ^ 2 := by nlinarith
        rw [Real.mul_self_sqrt h1x]; ring
      · simp [h]
    rw [hdiag1, Matrix.mul_one, hUp_mul_star]
  let U1mat : Matrix (Fin n) (Fin n) ℂ := Umat * (P + Complex.I • Q)
  let U2mat : Matrix (Fin n) (Fin n) ℂ := Umat * (P - Complex.I • Q)
  have hU1_mem : U1mat ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    calc U1matᴴ * U1mat
        = (P - Complex.I • Q) * ((Umatᴴ * Umat) * (P + Complex.I • Q)) := by
          simp [U1mat, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_smul, hP.isHermitian.eq, hQ_herm.eq, Matrix.mul_assoc,
            sub_eq_add_neg]
      _ = (P - Complex.I • Q) * (P + Complex.I • Q) := by rw [hUiso, Matrix.one_mul]
      _ = (P * P + Q * Q) + Complex.I • (P * Q - Q * P) := by
          rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Complex.I_mul_I, neg_one_smul, smul_sub]
          abel
      _ = 1 := by rw [hP2Q2, hPQ, sub_self, smul_zero, add_zero]
  have hU2_mem : U2mat ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    calc U2matᴴ * U2mat
        = (P + Complex.I • Q) * ((Umatᴴ * Umat) * (P - Complex.I • Q)) := by
          simp [U2mat, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
            Matrix.conjTranspose_smul, hP.isHermitian.eq, hQ_herm.eq, Matrix.mul_assoc]
      _ = (P + Complex.I • Q) * (P - Complex.I • Q) := by rw [hUiso, Matrix.one_mul]
      _ = (P * P + Q * Q) - Complex.I • (P * Q - Q * P) := by
          rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Complex.I_mul_I, neg_one_smul, smul_sub]
          abel
      _ = 1 := by rw [hP2Q2, hPQ, sub_self, smul_zero, sub_zero]
  refine ⟨⟨U1mat, hU1_mem⟩, ⟨U2mat, hU2_mem⟩, ?_⟩
  change K = ((1 / 2 : ℝ) : ℂ) • (U1mat + U2mat)
  have hsum : U1mat + U2mat = (2 : ℂ) • (Umat * P) := by
    simp only [U1mat, U2mat, ← Matrix.mul_add, two_smul]
    congr 1; abel
  rw [hsum, smul_smul, hUP]
  norm_num

/-- 若 $W^* W = I_n$ 且 $A^* A = P^2$（$P \succeq 0$），则存在压缩矩阵 $K$（$\|K\|_\infty \le 1$）
使 $W^* A = K P$。
Contraction factorization: if $W^* W = I_n$ and $A^* A = P^2$ ($P \succeq 0$), then
$W^* A = K P$ for some contraction $K$ with $\|K\|_\infty \le 1$. -/
lemma exists_contraction_factor {m : ℕ}
    (W A : Matrix (Fin m) (Fin n) ℂ) (hW : Wᴴ * W = 1)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) (hAA : Aᴴ * A = P * P) :
    ∃ K : Matrix (Fin n) (Fin n) ℂ, ‖K‖ ≤ 1 ∧ K * P = Wᴴ * A := by
  let bP := hP.isHermitian.eigenvectorBasis
  let lam := hP.isHermitian.eigenvalues
  let L : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    bP.toBasis.constr ℂ fun i =>
      if 0 < lam i then ((lam i)⁻¹ : ℂ) • Matrix.toEuclideanLin (Wᴴ * A) (bP i) else 0
  let K : Matrix (Fin n) (Fin n) ℂ := Matrix.toEuclideanLin.symm L
  have hK_lin : Matrix.toEuclideanLin K = L := Matrix.toEuclideanLin.apply_symm_apply L
  have hK_bP : ∀ i : Fin n, Matrix.toEuclideanLin K (bP i) =
      if 0 < lam i then ((lam i)⁻¹ : ℂ) • Matrix.toEuclideanLin (Wᴴ * A) (bP i) else 0 := fun i => by
    rw [hK_lin, ← bP.coe_toBasis]
    exact bP.toBasis.constr_basis ℂ _ i
  have hKP : K * P = Wᴴ * A := by
    apply Matrix.toEuclideanLin.injective
    apply bP.toBasis.ext
    intro i
    change Matrix.toEuclideanLin (K * P) (bP i) = Matrix.toEuclideanLin (Wᴴ * A) (bP i)
    have hPi : Matrix.toEuclideanLin P (bP i) = (lam i : ℂ) • bP i := by
      ext k
      rw [toEuclideanLin_ofLp, hP.isHermitian.mulVec_eigenvectorBasis i]
      simp [bP, lam, Complex.real_smul]
    rw [toEuclideanLin_mul, hPi, map_smul, hK_bP i]
    by_cases hi : 0 < lam i
    · simp only [hi, ite_true, smul_smul]
      have hne : (lam i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
      rw [mul_inv_cancel₀ hne, one_smul]
    · have hzero : lam i = 0 := le_antisymm (not_lt.mp hi) (hP.eigenvalues_nonneg i)
      rw [ite_eq_right (fun h => (hi h).elim), smul_zero]
      have hAi0 : Matrix.toEuclideanLin A (bP i) = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℂ)).mp
        rw [inner_toEuclideanLin_conjTranspose, ← toEuclideanLin_mul, hAA]
        have hP2 : Matrix.toEuclideanLin (P * P) (bP i) = 0 := by
          ext k
          rw [toEuclideanLin_ofLp, ← Matrix.mulVec_mulVec,
            hP.isHermitian.mulVec_eigenvectorBasis i]
          change (P *ᵥ lam i • (bP i).ofLp) k = 0
          rw [hzero, zero_smul, Matrix.mulVec_zero]; rfl
        rw [hP2, inner_zero_right]
      rw [toEuclideanLin_mul, hAi0, map_zero]
  have hK_norm : ‖K‖ ≤ 1 := by
    rw [cstar_norm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    let w : EuclideanSpace ℂ (Fin n) :=
      ∑ i : Fin n, (if 0 < lam i then (bP.repr v i) * ((lam i)⁻¹ : ℂ) else 0) • bP i
    have hKv : toEuclideanCLM (𝕜 := ℂ) K v = Matrix.toEuclideanLin (Wᴴ * A) w := by
      change Matrix.toEuclideanLin K v = _
      conv_lhs => rw [← bP.sum_repr' v]
      simp only [map_sum, map_smul, hK_bP, w]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < lam i
      · simp [hi, smul_smul, bP.repr_apply_apply]
      · simp [hi]
    have hW_le : ‖Wᴴ‖ ≤ 1 := by
      by_cases hn : n = 0
      · subst hn
        have hW0 : Wᴴ = 0 := by ext i j; exact Fin.elim0 i
        rw [hW0, norm_zero]; exact zero_le_one
      · haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
        have hsq : ‖Wᴴ‖ * ‖Wᴴ‖ = 1 := by
          rw [l2_opNorm_conjTranspose, ← l2_opNorm_conjTranspose_mul_self, hW, norm_one]
        nlinarith [norm_nonneg Wᴴ]
    have hAw_eq : ‖Matrix.toEuclideanLin A w‖ = ‖Matrix.toEuclideanLin P w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have h1 : (‖Matrix.toEuclideanLin A w‖ ^ 2 : ℂ) =
          inner ℂ (Matrix.toEuclideanLin A w) (Matrix.toEuclideanLin A w) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have h2 : (‖Matrix.toEuclideanLin P w‖ ^ 2 : ℂ) =
          inner ℂ (Matrix.toEuclideanLin P w) (Matrix.toEuclideanLin P w) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have heq : inner ℂ (Matrix.toEuclideanLin A w) (Matrix.toEuclideanLin A w) =
          inner ℂ (Matrix.toEuclideanLin P w) (Matrix.toEuclideanLin P w) := by
        rw [inner_toEuclideanLin_conjTranspose, inner_toEuclideanLin_conjTranspose, hP.isHermitian.eq,
          ← toEuclideanLin_mul, ← toEuclideanLin_mul, hAA]
      exact_mod_cast (h1.trans heq).trans h2.symm
    have hPw_le : ‖Matrix.toEuclideanLin P w‖ ≤ ‖v‖ := by
      have hPw : Matrix.toEuclideanLin P w =
          ∑ i : Fin n, (if 0 < lam i then bP.repr v i else 0) • bP i := by
        simp only [w, map_sum, map_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hPi : Matrix.toEuclideanLin P (bP i) = (lam i : ℂ) • bP i := by
          ext k
          rw [toEuclideanLin_ofLp, hP.isHermitian.mulVec_eigenvectorBasis i]
          simp [bP, lam, Complex.real_smul]
        rw [hPi, smul_smul]
        by_cases hi : 0 < lam i
        · have hne : (lam i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
          simp [hi, mul_assoc, inv_mul_cancel₀ hne]
        · simp [hi]
      rw [hPw, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← bP.repr.norm_map, ← bP.repr.norm_map v,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcoef : bP.repr (∑ j : Fin n, (if 0 < lam j then bP.repr v j else 0) • bP j) i =
          if 0 < lam i then bP.repr v i else 0 := by
        rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
        · rw [map_smul, bP.repr_self]
          by_cases hi : 0 < lam i <;> simp [hi, EuclideanSpace.single, Pi.single_apply]
        · intro j _ hji
          rw [map_smul, bP.repr_self]
          by_cases hj : 0 < lam j <;> simp [hj, EuclideanSpace.single, Pi.single_apply, hji.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hcoef]
      split_ifs
      · exact le_rfl
      · simp
    have hWA_le : ‖Matrix.toEuclideanLin (Wᴴ * A) w‖ ≤ ‖Matrix.toEuclideanLin A w‖ := by
      have hm : Matrix.toEuclideanLin (Wᴴ * A) w =
          (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Wᴴ
            (Matrix.toEuclideanLin A w) := toEuclideanLin_mul Wᴴ A w
      rw [hm]
      calc ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Wᴴ
              (Matrix.toEuclideanLin A w)‖
          ≤ ‖Wᴴ‖ * ‖Matrix.toEuclideanLin A w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖Matrix.toEuclideanLin A w‖ :=
            mul_le_mul_of_nonneg_right hW_le (norm_nonneg _)
        _ = ‖Matrix.toEuclideanLin A w‖ := one_mul _
    rw [hKv]
    exact hWA_le.trans (hAw_eq ▸ hPw_le)
  exact ⟨K, hK_norm, hKP⟩

/-- 实线性堆叠映射 $\Phi(X) := \frac{1}{\sqrt{2}} \binom{X}{X^*} \in \mathbb{M}_{(n+n) \times n}(\mathbb{C})$。 -/
noncomputable def stackPhi (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n + n)) (Fin n) ℂ :=
  Matrix.of fun i j =>
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (if hi : i.val < n then X ⟨i.val, hi⟩ j else Xᴴ ⟨i.val - n, by omega⟩ j)

lemma stackPhi_add (X Y : Matrix (Fin n) (Fin n) ℂ) :
    stackPhi (X + Y) = stackPhi X + stackPhi Y := by
  ext i j
  simp only [stackPhi, Matrix.of_apply, Matrix.add_apply, Matrix.conjTranspose_add]
  split_ifs <;> ring

lemma stackPhi_conjTranspose_mul_self (X : Matrix (Fin n) (Fin n) ℂ) :
    (stackPhi X)ᴴ * stackPhi X = symModulus 2 X * symModulus 2 X := by
  rw [symModulus_two_sq]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.add_apply, Complex.real_smul]
  rw [Fin.sum_univ_add]
  have hinv : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    norm_cast
    rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have h1 : ∑ k : Fin n, star (stackPhi X (Fin.castAdd n k) i) * stackPhi X (Fin.castAdd n k) j =
      ((1 / 2 : ℝ) : ℂ) * ∑ k : Fin n, star (X k i) * X k j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.val < n := k.isLt
    simp only [stackPhi, Matrix.of_apply, Fin.val_castAdd, hk, dite_true, Fin.eta, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    linear_combination (starRingEnd ℂ (X k i) * X k j) * hinv
  have h2 : ∑ k : Fin n, star (stackPhi X (Fin.natAdd n k) i) * stackPhi X (Fin.natAdd n k) j =
      ((1 / 2 : ℝ) : ℂ) * ∑ k : Fin n, X i k * star (X j k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : ¬ (Fin.natAdd n k).val < n := by simp
    have hsub : (⟨(Fin.natAdd n k).val - n, by omega⟩ : Fin n) = k := by
      ext; simp
    simp only [stackPhi, Matrix.of_apply, hk, dite_false, hsub, Matrix.conjTranspose_apply,
      star_mul', Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    linear_combination (X i k * starRingEnd ℂ (X j k)) * hinv
  rw [h1, h2]
  simp only [Complex.star_def]
  ring

/-- **定理 1 正面方向（$p = 2$）**：
对任意 $n$ 及任意对称范数 $N \in \mathrm{SymmetricNorm}(n)$，泛函 $X \mapsto N(|X|_{2,\mathrm{sym}})$
都是 $\mathbb{M}_n(\mathbb{C})$ 上的弱酉不变范数。
**Theorem 1 (Positive Direction, $p = 2$)**: For every symmetric norm `N`,
`X ↦ N (symModulus 2 X)` is a weakly unitarily invariant norm on $\mathbb{M}_n(\mathbb{C})$. -/
theorem symModulus_two_isWeaklyUnitarilyInvariantNorm (N : SymmetricNorm n) :
    IsWeaklyUnitarilyInvariantNorm (fun X => N (symModulus 2 X)) := by
  refine ⟨fun X => N.nonneg' _, fun X => ?_, fun X Y => ?_, fun c X => ?_, fun U X => ?_⟩
  · dsimp only
    rw [N.eq_zero_iff', symModulus_two_eq_zero_iff]
  · -- 三角不等式
    dsimp only
    obtain ⟨W, hW_iso, hW_eq⟩ := exists_isometry_mul_eq (Nat.le_add_right n n)
      (stackPhi (X + Y)) (symModulus_posSemidef 2 (X + Y))
      (stackPhi_conjTranspose_mul_self (X + Y))
    have hdecomp : symModulus 2 (X + Y) = Wᴴ * stackPhi X + Wᴴ * stackPhi Y := by
      calc symModulus 2 (X + Y)
          = (Wᴴ * W) * symModulus 2 (X + Y) := by rw [hW_iso, Matrix.one_mul]
        _ = Wᴴ * (W * symModulus 2 (X + Y)) := by rw [Matrix.mul_assoc]
        _ = Wᴴ * stackPhi (X + Y) := by rw [hW_eq]
        _ = Wᴴ * stackPhi X + Wᴴ * stackPhi Y := by rw [stackPhi_add, Matrix.mul_add]
    have hbound : ∀ Z : Matrix (Fin n) (Fin n) ℂ, N (Wᴴ * stackPhi Z) ≤ N (symModulus 2 Z) := by
      intro Z
      obtain ⟨K, hK_norm, hK_eq⟩ := exists_contraction_factor W (stackPhi Z) hW_iso
        (symModulus_posSemidef 2 Z) (stackPhi_conjTranspose_mul_self Z)
      obtain ⟨U1, U2, hU_eq⟩ := contraction_eq_avg_unitaries hK_norm
      rw [← hK_eq, hU_eq, Matrix.smul_mul, Matrix.add_mul, N.smul']
      have hhalf : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
      rw [hhalf]
      have hU1 : N ((U1 : Matrix (Fin n) (Fin n) ℂ) * symModulus 2 Z) = N (symModulus 2 Z) := by
        simpa using N.unitary_invariant' U1 1 (symModulus 2 Z)
      have hU2 : N ((U2 : Matrix (Fin n) (Fin n) ℂ) * symModulus 2 Z) = N (symModulus 2 Z) := by
        simpa using N.unitary_invariant' U2 1 (symModulus 2 Z)
      calc (1 / 2 : ℝ) * N ((U1 : Matrix (Fin n) (Fin n) ℂ) * symModulus 2 Z +
              (U2 : Matrix (Fin n) (Fin n) ℂ) * symModulus 2 Z)
          ≤ (1 / 2 : ℝ) * (N ((U1 : Matrix (Fin n) (Fin n) ℂ) * symModulus 2 Z) +
              N ((U2 : Matrix (Fin n) (Fin n) ℂ) * symModulus 2 Z)) :=
            mul_le_mul_of_nonneg_left (N.add_le' _ _) (by norm_num)
        _ = N (symModulus 2 Z) := by rw [hU1, hU2]; ring
    rw [hdecomp]
    exact (N.add_le' _ _).trans (add_le_add (hbound X) (hbound Y))
  · -- 复齐次性
    dsimp only
    rw [symModulus_two_smul]
    have hsm : ‖c‖ • symModulus 2 X = ((‖c‖ : ℝ) : ℂ) • symModulus 2 X := by
      simp [Complex.real_smul]
    rw [hsm, N.smul', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c)]
  · -- 弱酉不变性
    dsimp only
    rw [symModulus_two_unitary_conj, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star]
    exact N.unitary_invariant' (star U) U (symModulus 2 X)

end PositiveCaseTwo

end BourinZhangConj87
