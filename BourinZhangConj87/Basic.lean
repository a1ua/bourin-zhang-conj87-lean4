import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# 基础定义与核心引理 / Basic Definitions and Core Lemmas

本文件定义了复矩阵空间 $\mathbb{M}_n(\mathbb{C})$ 上的**幂平均对称模**（power-mean symmetric modulus）：
$$|X|_{p,\mathrm{sym}} := \left(\frac{|X|^p + |X^*|^p}{2}\right)^{1/p}, \qquad p > 0,$$
其中 $|X| = (X^* X)^{1/2}$，$|X^*| = (X X^*)^{1/2}$。

This file defines the **power-mean symmetric modulus** on `Matrix (Fin n) (Fin n) ℂ`,
its operator norm, Schatten $q$-norm, symmetric (unitarily invariant) norms, weakly unitarily
invariant norms, the $2 \times 2$ Lagrange interpolation formula for matrix powers via `cfc`,
Hadamard norm evaluation for equal-diagonal $2 \times 2$ symmetric matrices,
and the block embedding $\mathbb{M}_2(\mathbb{C}) \hookrightarrow \mathbb{M}_n(\mathbb{C})$.

## 参考 / Reference
- J.-C. Bourin and T. Zhang, *Matrix Triangle Inequalities: Past, Present, and Future*,
  Reviews in Mathematical Physics / arXiv:2610.30538v1 (October 2026), Conjecture 8.7 & Problem 8.6.
-/

open Matrix Complex
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace BourinZhangConj87

section Definitions

variable {n : ℕ}

/-- 正半定矩阵的实数幂 $A^r$（通过连续泛函演算 `cfc` 定义）。
Real power $A^r$ of a Hermitian/positive semidefinite matrix via continuous functional calculus `cfc`. -/
noncomputable def psdRpow (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  cfc (fun t : ℝ => t ^ r) A

/-- 幂平均对称模 / Power-mean symmetric modulus:
$|X|_{p,\mathrm{sym}} := \left(\frac{|X|^p + |X^*|^p}{2}\right)^{1/p}
  = \left(\frac{(X^* X)^{p/2} + (X X^*)^{p/2}}{2}\right)^{1/p}$. -/
noncomputable def symModulus (p : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  psdRpow (1 / p) ((1 / 2 : ℝ) • (psdRpow (p / 2) (Xᴴ * X) + psdRpow (p / 2) (X * Xᴴ)))

/-- 幂平均对称模的算子范数 / Operator norm $\bigl\||X|_{p,\mathrm{sym}}\bigr\|_\infty$. -/
noncomputable def symModulusOpNorm (p : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖symModulus p X‖

/-- 矩阵的对称（双边酉不变）范数 / Symmetric (unitarily invariant) norm on $\mathbb{M}_n(\mathbb{C})$. -/
structure SymmetricNorm (n : ℕ) where
  toFun : Matrix (Fin n) (Fin n) ℂ → ℝ
  nonneg' : ∀ A, 0 ≤ toFun A
  eq_zero_iff' : ∀ A, toFun A = 0 ↔ A = 0
  add_le' : ∀ A B, toFun (A + B) ≤ toFun A + toFun B
  smul' : ∀ (c : ℂ) (A), toFun (c • A) = ‖c‖ * toFun A
  unitary_invariant' :
    ∀ (U V : Matrix.unitaryGroup (Fin n) ℂ) (A),
      toFun ((U : Matrix (Fin n) (Fin n) ℂ) * A * (V : Matrix (Fin n) (Fin n) ℂ)) = toFun A

instance : CoeFun (SymmetricNorm n) (fun _ => Matrix (Fin n) (Fin n) ℂ → ℝ) :=
  ⟨SymmetricNorm.toFun⟩

/-- 弱酉不变范数（仅要求酉相似不变 $f(U^* X U) = f(X)$）。
Weakly unitarily invariant norm on $\mathbb{M}_n(\mathbb{C})$. -/
def IsWeaklyUnitarilyInvariantNorm (f : Matrix (Fin n) (Fin n) ℂ → ℝ) : Prop :=
  (∀ X, 0 ≤ f X) ∧
  (∀ X, f X = 0 ↔ X = 0) ∧
  (∀ X Y, f (X + Y) ≤ f X + f Y) ∧
  (∀ (c : ℂ) (X), f (c • X) = ‖c‖ * f X) ∧
  (∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (X),
    f ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * X * (U : Matrix (Fin n) (Fin n) ℂ)) = f X)

/-- 三角不等式谓词 / Triangle inequality predicate on $\mathbb{M}_n(\mathbb{C})$. -/
def SatisfiesTriangleIneq (f : Matrix (Fin n) (Fin n) ℂ → ℝ) : Prop :=
  ∀ X Y : Matrix (Fin n) (Fin n) ℂ, f (X + Y) ≤ f X + f Y

end Definitions

section BasicProperties

variable {n : ℕ}

lemma isHermitian_psdRpow {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ} :
    (psdRpow r A).IsHermitian := by
  unfold psdRpow
  exact cfc_predicate (fun t : ℝ => t ^ r) A

lemma posSemidef_psdRpow {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    (psdRpow r A).PosSemidef := by
  unfold psdRpow
  rw [hA.isHermitian.cfc_eq]
  rw [IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hdiag :
      (diagonal (fun i : Fin n => (((hA.isHermitian.eigenvalues i) ^ r : ℝ) : ℂ))).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    exact RCLike.ofReal_nonneg.mpr (Real.rpow_nonneg (hA.eigenvalues_nonneg i) r)
  have h := hdiag.mul_mul_conjTranspose_same
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  simpa [Matrix.mul_assoc, Function.comp_def, Matrix.star_eq_conjTranspose] using h

lemma symModulus_inner_posSemidef (p : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ((1 / 2 : ℝ) • (psdRpow (p / 2) (Xᴴ * X) + psdRpow (p / 2) (X * Xᴴ))).PosSemidef := by
  have h1 : (psdRpow (p / 2) (Xᴴ * X)).PosSemidef :=
    posSemidef_psdRpow (posSemidef_conjTranspose_mul_self X)
  have h2 : (psdRpow (p / 2) (X * Xᴴ)).PosSemidef :=
    posSemidef_psdRpow (posSemidef_self_mul_conjTranspose X)
  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  exact (h1.add h2).smul hhalf

lemma symModulus_posSemidef (p : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    (symModulus p X).PosSemidef :=
  posSemidef_psdRpow (symModulus_inner_posSemidef p X)

lemma symModulus_isHermitian (p : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    (symModulus p X).IsHermitian :=
  (symModulus_posSemidef p X).isHermitian

/-- 幂平均对称模的 Schatten $q$-范数 / Schatten $q$-norm $\bigl\||X|_{p,\mathrm{sym}}\bigr\|_q$. -/
noncomputable def symModulusSchattenNorm (p q : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (∑ i : Fin n, ((symModulus_isHermitian p X).eigenvalues i) ^ q) ^ (1 / q)

/-- 幂平均对称模的迹范数 / Trace norm $\bigl\||X|_{p,\mathrm{sym}}\bigr\|_1 = \operatorname{Tr}(|X|_{p,\mathrm{sym}})$. -/
noncomputable def symModulusTraceNorm (p : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  symModulusSchattenNorm p 1 X

lemma l2_opNorm_unitary_mul (U : Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖(U : Matrix (Fin n) (Fin n) ℂ) * A‖ = ‖A‖ := by
  have h1 : ‖(U : Matrix (Fin n) (Fin n) ℂ) * A‖ ^ 2 = ‖A‖ ^ 2 := by
    calc ‖(U : Matrix (Fin n) (Fin n) ℂ) * A‖ ^ 2
        = ‖(U : Matrix (Fin n) (Fin n) ℂ) * A‖ * ‖(U : Matrix (Fin n) (Fin n) ℂ) * A‖ := sq _
      _ = ‖((U : Matrix (Fin n) (Fin n) ℂ) * A)ᴴ * ((U : Matrix (Fin n) (Fin n) ℂ) * A)‖ :=
          (l2_opNorm_conjTranspose_mul_self _).symm
      _ = ‖Aᴴ * (((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)) * A)‖ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ‖Aᴴ * A‖ := by
          have hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
            Unitary.coe_star_mul_self U
          rw [hU, Matrix.one_mul]
      _ = ‖A‖ * ‖A‖ := l2_opNorm_conjTranspose_mul_self A
      _ = ‖A‖ ^ 2 := (sq _).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

lemma l2_opNorm_mul_unitary (A : Matrix (Fin n) (Fin n) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    ‖A * (V : Matrix (Fin n) (Fin n) ℂ)‖ = ‖A‖ := by
  rw [← l2_opNorm_conjTranspose, Matrix.conjTranspose_mul]
  have h := l2_opNorm_unitary_mul (star V) Aᴴ
  simpa [l2_opNorm_conjTranspose, Matrix.star_eq_conjTranspose] using h

/-- 算子范数是标准的对称（双边酉不变）范数。
The $\ell^2$ operator norm is a symmetric (unitarily invariant) norm. -/
noncomputable def opSymmetricNorm (n : ℕ) : SymmetricNorm n where
  toFun A := ‖A‖
  nonneg' A := norm_nonneg A
  eq_zero_iff' A := norm_eq_zero
  add_le' A B := norm_add_le A B
  smul' c A := norm_smul c A
  unitary_invariant' U V A := by
    rw [l2_opNorm_mul_unitary, l2_opNorm_unitary_mul]

/-- 任意实函数在有限谱上的连续性（自动满足）。
Every real function is continuous on the finite real spectrum of a matrix. -/
lemma continuousOn_spectrum_real (f : ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ContinuousOn f (spectrum ℝ A) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_of_discreteTopology

/-- 酉共轭与实数幂可交换：$U A^r U^* = (U A U^*)^r$。
Unitary conjugation commutes with `psdRpow`. -/
lemma psdRpow_conj_unitary (r : ℝ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    psdRpow r ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * psdRpow r A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  let φ : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U).toStarAlgHom.restrictScalars ℝ
  have hφ_cont : Continuous φ := by
    change Continuous fun M : Matrix (Fin n) (Fin n) ℂ =>
      (U : Matrix (Fin n) (Fin n) ℂ) * M * (star (U : Matrix (Fin n) (Fin n) ℂ))
    fun_prop
  have hφA : IsSelfAdjoint (φ A) := by
    show ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ)ᴴ =
      (U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ
    simp [Matrix.conjTranspose_mul, hA.eq, Matrix.mul_assoc]
  have hmap := StarAlgHom.map_cfc φ (fun t : ℝ => t ^ r) A
    (hf := continuousOn_spectrum_real _ A) (hφ := hφ_cont) (ha := hA) (hφa := hφA)
  simpa [psdRpow, φ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hmap.symm

/-- 对角阵的实数幂 / `psdRpow` of a real diagonal matrix. -/
lemma psdRpow_diagonal (r : ℝ) (d : Fin n → ℝ) :
    psdRpow r (diagonal (fun i => (d i : ℂ))) = diagonal (fun i => (((d i) ^ r : ℝ) : ℂ)) := by
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => (d i : ℂ))
  have hD : D.IsHermitian := by
    rw [isHermitian_diagonal_iff]
    intro i
    show star (d i : ℂ) = (d i : ℂ)
    simp
  have hmem : ∀ i : Fin n, d i ∈ spectrum ℝ D := by
    intro i
    rw [← spectrum.algebraMap_mem_iff ℂ]
    simp only [D, spectrum_diagonal, Set.mem_range]
    exact ⟨i, rfl⟩
  let ψ : C(spectrum ℝ D, ℝ) →⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun g => diagonal (fun i => (g ⟨d i, hmem i⟩ : ℂ))
      map_one' := by
        ext i j; by_cases h : i = j
        · subst h; simp
        · simp [h]
      map_mul' := fun f g => by ext i j; by_cases h : i = j <;> simp [h]
      map_zero' := by ext i j; simp
      map_add' := fun f g => by ext i j; by_cases h : i = j <;> simp [h]
      commutes' := fun c => by
        ext i j; by_cases h : i = j
        · subst h; simp [Algebra.algebraMap_eq_smul_one]
        · simp [h, Algebra.algebraMap_eq_smul_one]
      map_star' := fun f => by
        ext i j; by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h] }
  have hψ_cont : Continuous ψ := by
    change Continuous fun g : C(spectrum ℝ D, ℝ) => diagonal (fun i => (g ⟨d i, hmem i⟩ : ℂ))
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    by_cases hij : i = j
    · subst hij
      simpa [diagonal_apply_eq] using
        (by fun_prop : Continuous fun g : C(spectrum ℝ D, ℝ) => (g ⟨d i, hmem i⟩ : ℂ))
    · simpa [diagonal_apply_ne _ hij] using continuous_const
  have hψ_id : ψ (.restrict (spectrum ℝ D) (.id ℝ)) = D := by
    ext i j; by_cases h : i = j <;> simp [ψ, D, h]
  have hhom : cfcHom (R := ℝ) (p := IsSelfAdjoint) (a := D) hD = ψ :=
    cfcHom_eq_of_continuous_of_map_id hD ψ hψ_cont hψ_id
  unfold psdRpow
  have happly : cfc (fun t : ℝ => t ^ r) D =
      cfcHom (R := ℝ) (p := IsSelfAdjoint) (a := D) hD
        ⟨Set.restrict (spectrum ℝ D) (fun t : ℝ => t ^ r),
          (continuousOn_iff_continuous_restrict.mp (continuousOn_spectrum_real _ D))⟩ :=
    cfc_apply (fun t : ℝ => t ^ r) D hD (continuousOn_spectrum_real _ D)
  rw [happly, hhom]
  rfl

/-- 标量阵的实数幂 / `psdRpow` of a real scalar multiple of the identity. -/
lemma psdRpow_smul_one (r c : ℝ) :
    psdRpow r (((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) =
      (((c ^ r : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have h1 : ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = diagonal (fun _ : Fin n => (c : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have h2 : (((c ^ r : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      diagonal (fun _ : Fin n => (((c ^ r : ℝ) : ℂ))) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [h1, h2]
  exact psdRpow_diagonal r (fun _ => c)

/-- 若埃尔米特矩阵满足二次零化多项式 $(A - \lambda_1 I)(A - \lambda_2 I) = 0$，则其实谱包含于 $\{\lambda_1, \lambda_2\}$。
If a Hermitian matrix satisfies $(A - \lambda_1 I)(A - \lambda_2 I) = 0$, its real spectrum is contained in $\{\lambda_1, \lambda_2\}$. -/
lemma spectrum_subset_pair_of_mul_eq_zero {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {l1 l2 : ℝ}
    (hpoly : (A - (l1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
             (A - (l2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0) :
    ∀ x ∈ spectrum ℝ A, x = l1 ∨ x = l2 := by
  intro x hx
  have hid : cfc (fun t : ℝ => t) A = A := cfc_id' ℝ A (ha := hA)
  have hone : cfc (fun _ : ℝ => (1 : ℝ)) A = (1 : Matrix (Fin n) (Fin n) ℂ) :=
    cfc_const_one ℝ A (ha := hA)
  have hsub_cfc : ∀ c : ℝ, cfc (fun t : ℝ => t - c) A = A - (c : ℂ) • 1 := fun c => by
    have : (fun t : ℝ => t - c) = (fun t : ℝ => t + (-c)) := by ext t; ring
    rw [this, cfc_add (f := fun t : ℝ => t) (g := fun _ : ℝ => -c) (a := A)
      (hf := continuousOn_spectrum_real _ A) (hg := continuousOn_spectrum_real _ A), hid]
    have hc : cfc (fun _ : ℝ => -c) A = ((-c : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      have : (fun _ : ℝ => -c) = (fun _ : ℝ => (-c) * (1 : ℝ)) := by ext; ring
      rw [this, cfc_const_mul (-c) (fun _ : ℝ => (1 : ℝ)) A
        (hf := continuousOn_spectrum_real _ A), hone]
      simp [Complex.real_smul]
    rw [hc]
    simp [sub_eq_add_neg]
  have hcfc : cfc (fun t : ℝ => (t - l1) * (t - l2)) A = 0 := by
    rw [cfc_mul (f := fun t => t - l1) (g := fun t => t - l2) (a := A)
      (hf := continuousOn_spectrum_real _ A) (hg := continuousOn_spectrum_real _ A),
      hsub_cfc l1, hsub_cfc l2, hpoly]
  have hspec := cfc_map_spectrum (R := ℝ) (f := fun t : ℝ => (t - l1) * (t - l2)) (a := A)
    (ha := hA) (hf := continuousOn_spectrum_real _ A)
  have hmem : (x - l1) * (x - l2) ∈ spectrum ℝ (cfc (fun t : ℝ => (t - l1) * (t - l2)) A) := by
    rw [hspec]
    exact ⟨x, hx, rfl⟩
  rw [hcfc] at hmem
  have hzero : (x - l1) * (x - l2) = 0 := by
    by_contra hne
    rw [spectrum.mem_iff] at hmem
    apply hmem
    have hunit : IsUnit (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) ((x - l1) * (x - l2))) :=
      (isUnit_iff_ne_zero.mpr hne).map (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ))
    simpa using hunit
  rcases mul_eq_zero.mp hzero with h | h
  · left; linarith
  · right; linarith

/-- **核心工具：埃尔米特矩阵的二次 Lagrange 插值幂公式**。
若 $A = A^*$ 满足 $(A - \lambda_1 I)(A - \lambda_2 I) = 0$ 且 $\lambda_1 \neq \lambda_2$，则对任意实数 $r$：
$$A^r = \frac{\lambda_1^r - \lambda_2^r}{\lambda_1 - \lambda_2} A + \frac{\lambda_1 \lambda_2^r - \lambda_2 \lambda_1^r}{\lambda_1 - \lambda_2} I.$$
Quadratic Lagrange interpolation formula for `psdRpow r A`. -/
lemma psdRpow_eq_lagrange {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {l1 l2 : ℝ} (hne : l1 ≠ l2)
    (hpoly : (A - (l1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
             (A - (l2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0)
    (r : ℝ) :
    psdRpow r A =
      (((l1 ^ r - l2 ^ r) / (l1 - l2) : ℝ) : ℂ) • A +
      (((l1 * l2 ^ r - l2 * l1 ^ r) / (l1 - l2) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  set α : ℝ := (l1 ^ r - l2 ^ r) / (l1 - l2)
  set β : ℝ := (l1 * l2 ^ r - l2 * l1 ^ r) / (l1 - l2)
  have hsub : l1 - l2 ≠ 0 := sub_ne_zero.mpr hne
  have hcongr : (spectrum ℝ A).EqOn (fun t : ℝ => t ^ r) (fun t : ℝ => α * t + β) := by
    intro x hx
    rcases spectrum_subset_pair_of_mul_eq_zero hA hpoly x hx with rfl | rfl
    · simp only [α, β]; field_simp [hsub]; ring
    · simp only [α, β]; field_simp [hsub]; ring
  have hid : cfc (fun t : ℝ => t) A = A := cfc_id' ℝ A (ha := hA)
  have hone : cfc (fun _ : ℝ => (1 : ℝ)) A = (1 : Matrix (Fin n) (Fin n) ℂ) :=
    cfc_const_one ℝ A (ha := hA)
  unfold psdRpow
  rw [cfc_congr hcongr, cfc_add (f := fun t : ℝ => α * t) (g := fun _ : ℝ => β) (a := A)
    (hf := continuousOn_spectrum_real _ A) (hg := continuousOn_spectrum_real _ A)]
  have h1 : cfc (fun t : ℝ => α * t) A = (α : ℂ) • A := by
    rw [cfc_const_mul α (fun t : ℝ => t) A (hf := continuousOn_spectrum_real _ A), hid]
    simp [Complex.real_smul]
  have h2 : cfc (fun _ : ℝ => β) A = (β : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have : (fun _ : ℝ => β) = (fun _ : ℝ => β * (1 : ℝ)) := by ext; ring
    rw [this, cfc_const_mul β (fun _ : ℝ => (1 : ℝ)) A (hf := continuousOn_spectrum_real _ A), hone]
    simp [Complex.real_smul]
  rw [h1, h2]

/-- $2 \times 2$ 实对角阵的算子范数等于两对角元绝对值的最大值。
Operator norm of a real $2 \times 2$ diagonal matrix. -/
lemma l2_opNorm_diagonal_fin2 (a b : ℝ) :
    ‖(diagonal ![(a : ℂ), (b : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)‖ = max |a| |b| := by
  rw [l2_opNorm_diagonal]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · simpa [Complex.norm_real] using le_max_left |a| |b|
    · simpa [Complex.norm_real] using le_max_right |a| |b|
  · refine max_le ?_ ?_
    · simpa [Complex.norm_real] using norm_le_pi_norm ![(a : ℂ), (b : ℂ)] 0
    · simpa [Complex.norm_real] using norm_le_pi_norm ![(a : ℂ), (b : ℂ)] 1

/-- $2 \times 2$ Hadamard 酉矩阵 $H = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$。
The $2 \times 2$ unitary Hadamard matrix. -/
noncomputable def hadamard2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨((1 / Real.sqrt 2 : ℝ) : ℂ) • !![(1 : ℂ), 1; 1, -1], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
      norm_cast
      exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
      (ring_nf; rw [inv_pow, hsq]; norm_num)⟩

/-- 对任意等对角元 $2 \times 2$ 实对称阵 $M = \begin{pmatrix} a & b \\ b & a \end{pmatrix}$，
当 $a \ge |b|$ 且 $r > 0$ 时，有 $\|M^r\|_\infty = (a + |b|)^r$。
For $M = \begin{pmatrix} a & b \\ b & a \end{pmatrix}$ with $a \ge |b|$ and $r > 0$,
$\|\mathrm{psdRpow}\ r\ M\|_\infty = (a + |b|)^r$. -/
lemma l2_opNorm_psdRpow_symm2 {a b r : ℝ} (hab : |b| ≤ a) (hr : 0 < r) :
    ‖psdRpow r !![(a : ℂ), (b : ℂ); (b : ℂ), (a : ℂ)]‖ = (a + |b|) ^ r := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), (b : ℂ); (b : ℂ), (a : ℂ)]
  let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![((a + b : ℝ) : ℂ), ((a - b : ℝ) : ℂ)]
  have hD_herm : D.IsHermitian := by
    rw [isHermitian_diagonal_iff]
    intro i; fin_cases i
    · show star ((a + b : ℝ) : ℂ) = ((a + b : ℝ) : ℂ); simp
    · show star ((a - b : ℝ) : ℂ) = ((a - b : ℝ) : ℂ); simp
  have hM_eq : M = (hadamard2 : Matrix (Fin 2) (Fin 2) ℂ) * D *
      (hadamard2 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    ext i j
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
      norm_cast
      exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    fin_cases i <;> fin_cases j <;>
      simp [M, D, hadamard2, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two,
        Complex.conj_ofReal] <;>
      (ring_nf; rw [inv_pow, hsq]; ring)
  change ‖psdRpow r M‖ = (a + |b|) ^ r
  rw [hM_eq, psdRpow_conj_unitary r hadamard2 hD_herm,
    ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star,
    l2_opNorm_mul_unitary, l2_opNorm_unitary_mul]
  have hD_eq : D = diagonal (fun i : Fin 2 => ((![a + b, a - b] i : ℝ) : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hdiag : psdRpow r D =
      diagonal ![(((a + b) ^ r : ℝ) : ℂ), (((a - b) ^ r : ℝ) : ℂ)] := by
    rw [hD_eq, psdRpow_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, l2_opNorm_diagonal_fin2]
  have hab1 : 0 ≤ a + b := by linarith [neg_abs_le b]
  have hab2 : 0 ≤ a - b := by linarith [le_abs_self b]
  rw [abs_of_nonneg (Real.rpow_nonneg hab1 r), abs_of_nonneg (Real.rpow_nonneg hab2 r)]
  rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg hb]
    exact max_eq_left (Real.rpow_le_rpow hab2 (by linarith) hr.le)
  · rw [abs_of_neg hb]
    have hle : a + b ≤ a - b := by linarith
    have hmax : max ((a + b) ^ r) ((a - b) ^ r) = (a - b) ^ r :=
      max_eq_right (Real.rpow_le_rpow hab1 hle hr.le)
    rw [hmax, sub_eq_add_neg]

end BasicProperties

section Embed2

/-- 分块嵌入 $\mathbb{M}_2(\mathbb{C}) \hookrightarrow \mathbb{M}_n(\mathbb{C})$（$A \mapsto A \oplus 0_{n-2}$）。
Block direct-sum embedding $A \mapsto A \oplus 0_{n-2}$ for $n \ge 2$. -/
def embed2 {n : ℕ} (_hn : 2 ≤ n) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

lemma embed2_add {n : ℕ} (hn : 2 ≤ n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embed2 hn (A + B) = embed2 hn A + embed2 hn B := by
  ext i j
  simp only [embed2, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

lemma embed2_smul {n : ℕ} (hn : 2 ≤ n) (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    embed2 hn (c • A) = c • embed2 hn A := by
  ext i j
  simp only [embed2, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

lemma embed2_conjTranspose {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (embed2 hn A)ᴴ = embed2 hn Aᴴ := by
  ext i j
  simp only [embed2, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma embed2_mul {n : ℕ} (hn : 2 ≤ n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embed2 hn (A * B) = embed2 hn A * embed2 hn B := by
  ext i j
  simp only [embed2, Matrix.of_apply, Matrix.mul_apply]
  split_ifs with hi hj
  · rw [Fin.sum_univ_two]
    rw [← Finset.sum_subset (s₁ := {⟨0, by omega⟩, ⟨1, by omega⟩}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
      simp
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk2 : ¬ k.val < 2 := by
        intro hlt
        rcases (by omega : k.val = 0 ∨ k.val = 1) with h0' | h1'
        · exact hk.1 (Fin.ext h0')
        · exact hk.2 (Fin.ext h1')
      simp [hk2]
  · exact (Finset.sum_eq_zero fun k _ => by simp [hj]).symm
  · exact (Finset.sum_eq_zero fun k _ => by simp [hi]).symm
  · exact (Finset.sum_eq_zero fun k _ => by simp [hi]).symm

lemma psdRpow_embed2 {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    psdRpow r (embed2 hn A) = embed2 hn (psdRpow r A) := by
  let φ : Matrix (Fin 2) (Fin 2) ℂ →⋆ₙₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := embed2 hn
      map_mul' := embed2_mul hn
      map_zero' := by ext i j; simp [embed2]
      map_add' := embed2_add hn
      map_smul' := embed2_smul hn
      map_star' := fun M => by
        simpa [Matrix.star_eq_conjTranspose] using (embed2_conjTranspose hn M).symm }
  have hφ_cont : Continuous φ := by
    change Continuous (embed2 hn)
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · simp only [embed2, Matrix.of_apply, hi, hj, dite_true]
        exact (continuous_apply (⟨j.val, hj⟩ : Fin 2)).comp
          (continuous_apply (⟨i.val, hi⟩ : Fin 2))
      · simp only [embed2, Matrix.of_apply, hi, hj, dite_true, dite_false]
        exact continuous_const
    · simp only [embed2, Matrix.of_apply, hi, dite_false]
      exact continuous_const
  have hφA : IsSelfAdjoint (φ A) := by
    show (embed2 hn A).IsHermitian
    rw [Matrix.IsHermitian, embed2_conjTranspose, hA.eq]
  have hf0 : (0 : ℝ) ^ r = 0 := Real.zero_rpow hr.ne'
  have hfin : (quasispectrum ℝ A).Finite := by
    rw [quasispectrum_eq_spectrum_union_zero]
    exact A.finite_real_spectrum.union (Set.finite_singleton 0)
  haveI : Finite (quasispectrum ℝ A) := hfin.to_subtype
  haveI : DiscreteTopology (quasispectrum ℝ A) := Finite.instDiscreteTopology
  have hmap := NonUnitalStarAlgHom.map_cfcₙ φ (fun t : ℝ => t ^ r) A
    (hf := by rw [continuousOn_iff_continuous_domRestrict]; exact continuous_of_discreteTopology)
    (hf₀ := hf0) (hφ := hφ_cont) (ha := hA) (hφa := hφA)
  have heq1 : cfcₙ (fun t : ℝ => t ^ r) A = cfc (fun t : ℝ => t ^ r) A :=
    cfcₙ_eq_cfc (f := fun t : ℝ => t ^ r) (a := A)
  have heq2 : cfcₙ (fun t : ℝ => t ^ r) (φ A) = cfc (fun t : ℝ => t ^ r) (φ A) :=
    cfcₙ_eq_cfc (f := fun t : ℝ => t ^ r) (a := φ A)
  rw [heq1, heq2] at hmap
  exact hmap.symm

lemma symModulus_embed2 {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    symModulus p (embed2 hn X) = embed2 hn (symModulus p X) := by
  unfold symModulus
  rw [embed2_conjTranspose, ← embed2_mul, ← embed2_mul,
    psdRpow_embed2 hn (by positivity) (isHermitian_conjTranspose_mul_self X),
    psdRpow_embed2 hn (by positivity) (isHermitian_mul_conjTranspose_self X),
    ← embed2_add, ← embed2_smul,
    psdRpow_embed2 hn (by positivity) (symModulus_inner_posSemidef p X).isHermitian]

lemma l2_opNorm_embed2 {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖embed2 hn A‖ = ‖A‖ := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := by intro h; simp [idx0, idx1, Fin.ext_iff] at h
  have hnotlt : ∀ k : Fin n, k ∉ ({idx0, idx1} : Finset (Fin n)) → ¬ k.val < 2 := by
    intro k hk hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases (by omega : k.val = 0 ∨ k.val = 1) with h0 | h1
    · exact hk.1 (Fin.ext h0)
    · exact hk.2 (Fin.ext h1)
  apply le_antisymm
  · rw [cstar_norm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro x
    let x2 : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 => x.ofLp ⟨i.val, by omega⟩)
    have hx2 : ‖x2‖ ≤ ‖x‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      calc ‖x2.ofLp 0‖ ^ 2 + ‖x2.ofLp 1‖ ^ 2
          = ∑ k ∈ ({idx0, idx1} : Finset (Fin n)), ‖x.ofLp k‖ ^ 2 := by
            rw [Finset.sum_pair h01]; rfl
        _ ≤ ∑ k : Fin n, ‖x.ofLp k‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hmul : ‖toEuclideanCLM (𝕜 := ℂ) (embed2 hn A) x‖ = ‖toEuclideanCLM (𝕜 := ℂ) A x2‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Finset.sum_subset (s₁ := {idx0, idx1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair h01, Fin.sum_univ_two]
        have hcomp : ∀ (i : Fin 2),
            (toEuclideanCLM (𝕜 := ℂ) (embed2 hn A) x).ofLp ⟨i.val, by omega⟩ =
              (toEuclideanCLM (𝕜 := ℂ) A x2).ofLp i := fun i => by
          rw [ofLp_toEuclideanCLM, ofLp_toEuclideanCLM]
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_subset (s₁ := {idx0, idx1}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair h01, Fin.sum_univ_two]
            have hi : i.val < 2 := i.isLt
            simp [embed2, idx0, idx1, x2, show i.val ≤ 1 by omega]
          · intro k _ hk
            have hk2 : ¬ k.val ≤ 1 := by have := hnotlt k hk; omega
            simp [embed2, hk2]
        have h0 := hcomp 0
        have h1 := hcomp 1
        simp only [Fin.val_zero, Fin.val_one] at h0 h1
        change ‖(toEuclideanCLM (𝕜 := ℂ) (embed2 hn A) x).ofLp ⟨0, by omega⟩‖ ^ 2 +
               ‖(toEuclideanCLM (𝕜 := ℂ) (embed2 hn A) x).ofLp ⟨1, by omega⟩‖ ^ 2 =
               ‖(toEuclideanCLM (𝕜 := ℂ) A x2).ofLp 0‖ ^ 2 + ‖(toEuclideanCLM (𝕜 := ℂ) A x2).ofLp 1‖ ^ 2
        rw [h0, h1]
      · intro k _ hk
        rw [ofLp_toEuclideanCLM]
        have hk2 : ¬ k.val ≤ 1 := by have := hnotlt k hk; omega
        have hz : ((embed2 hn A) *ᵥ x.ofLp) k = 0 := by
          simp [Matrix.mulVec, dotProduct, embed2, hk2]
        simp [hz]
    rw [hmul, cstar_norm_def]
    exact (ContinuousLinearMap.le_opNorm _ x2).trans
      (mul_le_mul_of_nonneg_left hx2 (norm_nonneg _))
  · rw [cstar_norm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (embed2 hn A))
    intro y
    let yn : EuclideanSpace ℂ (Fin n) :=
      WithLp.toLp 2 (fun i : Fin n => if hi : i.val < 2 then y.ofLp ⟨i.val, hi⟩ else 0)
    have hyn : ‖yn‖ = ‖y‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Finset.sum_subset (s₁ := {idx0, idx1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair h01, Fin.sum_univ_two]; simp [yn, idx0, idx1]
      · intro k _ hk; simp [yn, hnotlt k hk]
    have hmul : ‖toEuclideanCLM (𝕜 := ℂ) A y‖ = ‖toEuclideanCLM (𝕜 := ℂ) (embed2 hn A) yn‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      symm
      rw [← Finset.sum_subset (s₁ := {idx0, idx1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair h01, Fin.sum_univ_two]
        have hcomp : ∀ (i : Fin 2),
            (toEuclideanCLM (𝕜 := ℂ) (embed2 hn A) yn).ofLp ⟨i.val, by omega⟩ =
              (toEuclideanCLM (𝕜 := ℂ) A y).ofLp i := fun i => by
          rw [ofLp_toEuclideanCLM, ofLp_toEuclideanCLM]
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_subset (s₁ := {idx0, idx1}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair h01, Fin.sum_univ_two]
            have hi : i.val < 2 := i.isLt
            simp [embed2, idx0, idx1, yn, show i.val ≤ 1 by omega]
          · intro k _ hk
            have hk2 : ¬ k.val ≤ 1 := by have := hnotlt k hk; omega
            simp [embed2, hk2]
        have h0 := hcomp 0
        have h1 := hcomp 1
        simp only [Fin.val_zero, Fin.val_one] at h0 h1
        change ‖(toEuclideanCLM (𝕜 := ℂ) (embed2 hn A) yn).ofLp ⟨0, by omega⟩‖ ^ 2 +
               ‖(toEuclideanCLM (𝕜 := ℂ) (embed2 hn A) yn).ofLp ⟨1, by omega⟩‖ ^ 2 =
               ‖(toEuclideanCLM (𝕜 := ℂ) A y).ofLp 0‖ ^ 2 + ‖(toEuclideanCLM (𝕜 := ℂ) A y).ofLp 1‖ ^ 2
        rw [h0, h1]
      · intro k _ hk
        rw [ofLp_toEuclideanCLM]
        have hk2 : ¬ k.val ≤ 1 := by have := hnotlt k hk; omega
        have hz : ((embed2 hn A) *ᵥ yn.ofLp) k = 0 := by
          simp [Matrix.mulVec, dotProduct, embed2, hk2]
        simp [hz]
    rw [hmul, ← hyn, cstar_norm_def]
    exact ContinuousLinearMap.le_opNorm _ yn

lemma symModulusOpNorm_embed2 {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    symModulusOpNorm p (embed2 hn X) = symModulusOpNorm p X := by
  unfold symModulusOpNorm
  rw [symModulus_embed2 hn hp, l2_opNorm_embed2]

end Embed2

end BourinZhangConj87
