import SecondQuantization.Molecular.Hamiltonian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The two-electron expectation value and its match with the Fock-space Hamiltonian

This file connects the second-quantized Hamiltonian of `Molecular.Hamiltonian` to the
first-quantized two-electron energy. For an orthonormal pair of orbitals `φ`, `ψ` we form the
(antisymmetric, normalized) Slater determinant

`slater2 φ ψ (x, y) = (φ x * ψ y - ψ x * φ y) / √2`

and compute both sides:

* the Fock-space matrix element `⟨0 1|H|0 1⟩`, which by `hamiltonianMatrix_pairFinTwo_symm` is
  `h_{00} + h_{11} + ½(g_{0011} + g_{1100}) - g_{0110}`, and
* the first-quantized energy `∫∫ Ψ (ĥ₁ + ĥ₂ + 1/‖x-y‖) Ψ`, whose kinetic, potential and Coulomb
  parts are `twoElectronKinetic`, `twoElectronPotential` and `twoElectronCoulomb`.

The main result `twoElectronEnergy_slater2` shows

`twoElectronEnergy (slater2 φ ψ) = h_{00} + h_{11} + J - K`

with `h` the core-Hamiltonian integrals and `J = (φφ|ψψ)`, `K = (φψ|ψφ)` the Coulomb and
exchange integrals, so that the second-quantized Hamiltonian reproduces the first-quantized
integral. -/

namespace Molecular

open Fermion GTO MeasureTheory

variable {κ : Type} [Fintype κ]

/-! ## The first-quantized two-electron energy -/

/-- The normalized antisymmetric two-electron function (Slater determinant) of two orbitals. -/
noncomputable def slater2 (φ ψ : ℝ³ → ℝ) : ℝ³ × ℝ³ → ℝ :=
  fun z => (Real.sqrt 2)⁻¹ * (φ z.1 * ψ z.2 - ψ z.1 * φ z.2)

/-- The squared Euclidean norm of the gradient of `φ` at `x`, as a function of `x`. -/
noncomputable def gradSq (φ : ℝ³ → ℝ) : ℝ³ → ℝ :=
  fun x => ∑ i, (fderiv ℝ φ x (Pi.single i 1)) ^ 2

/-- The inner product of the gradients of `φ` and `ψ`. -/
noncomputable def gradDot (φ ψ : ℝ³ → ℝ) : ℝ³ → ℝ :=
  fun x => ∑ i, fderiv ℝ φ x (Pi.single i 1) * fderiv ℝ ψ x (Pi.single i 1)

/-- The one-electron potential of the nuclei `(Z, C)` at a point. -/
noncomputable def nuclearPotential (Z : κ → ℝ) (C : κ → ℝ³) (x : ℝ³) : ℝ :=
  ∑ k, (-Z k) * coulomb x (C k)

/-- The kinetic part `½ ∫ (‖∇₁Ψ‖² + ‖∇₂Ψ‖²)` of the first-quantized expectation value of a
two-electron wavefunction. -/
noncomputable def twoElectronKinetic (Ψ : ℝ³ × ℝ³ → ℝ) : ℝ :=
  (1 / 2) * ∫ z, (∑ i, (fderiv ℝ (fun x' => Ψ (x', z.2)) z.1 (Pi.single i 1)) ^ 2
      + ∑ i, (fderiv ℝ (fun y' => Ψ (z.1, y')) z.2 (Pi.single i 1)) ^ 2)
    ∂(volume.prod volume)

/-- The nuclear-attraction part `∫ (V(x) + V(y)) Ψ²` of the first-quantized expectation value. -/
noncomputable def twoElectronPotential (Z : κ → ℝ) (C : κ → ℝ³) (Ψ : ℝ³ × ℝ³ → ℝ) : ℝ :=
  ∫ z, (nuclearPotential Z C z.1 + nuclearPotential Z C z.2) * Ψ z ^ 2
    ∂(volume.prod volume)

/-- The electron-repulsion part `∫ Ψ² / ‖x - y‖` of the first-quantized expectation value. -/
noncomputable def twoElectronCoulomb (Ψ : ℝ³ × ℝ³ → ℝ) : ℝ :=
  ∫ z, Ψ z ^ 2 * coulomb z.1 z.2 ∂(volume.prod volume)

/-- The first-quantized expectation value of `ĥ₁ + ĥ₂ + 1/‖x - y‖` on a two-electron
wavefunction `Ψ`. -/
noncomputable def twoElectronEnergy (Z : κ → ℝ) (C : κ → ℝ³) (Ψ : ℝ³ × ℝ³ → ℝ) : ℝ :=
  twoElectronKinetic Ψ + twoElectronPotential Z C Ψ + twoElectronCoulomb Ψ

/-! ## The kinetic part -/

private lemma sqrt2_inv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
  rw [pow_two, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Derivative of `slater2 φ ψ` in its first coordinate. -/
private lemma slater2_fderiv_fst (φ ψ : ℝ³ → ℝ) (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (hψ : ∀ x, DifferentiableAt ℝ ψ x) (x y : ℝ³) (i : Fin 3) :
    fderiv ℝ (fun x' => slater2 φ ψ (x', y)) x (Pi.single i 1) =
      (Real.sqrt 2)⁻¹ * (fderiv ℝ φ x (Pi.single i 1) * ψ y
        - fderiv ℝ ψ x (Pi.single i 1) * φ y) := by
  have hF : HasFDerivAt (fun x' : ℝ³ => φ x' * ψ y) (ψ y • fderiv ℝ φ x) x :=
    (hφ x).hasFDerivAt.mul_const (ψ y)
  have hG : HasFDerivAt (fun x' : ℝ³ => ψ x' * φ y) (φ y • fderiv ℝ ψ x) x :=
    (hψ x).hasFDerivAt.mul_const (φ y)
  have h3 : HasFDerivAt (fun x' : ℝ³ => φ x' * ψ y - ψ x' * φ y)
      (ψ y • fderiv ℝ φ x - φ y • fderiv ℝ ψ x) x := hF.sub hG
  have h4 : HasFDerivAt (fun x' : ℝ³ => (Real.sqrt 2)⁻¹ * (φ x' * ψ y - ψ x' * φ y))
      ((Real.sqrt 2)⁻¹ • (ψ y • fderiv ℝ φ x - φ y • fderiv ℝ ψ x)) x :=
    h3.const_mul (Real.sqrt 2)⁻¹
  change fderiv ℝ (fun x' : ℝ³ => (Real.sqrt 2)⁻¹ * (φ x' * ψ y - ψ x' * φ y)) x
    (Pi.single i 1) = _
  rw [h4.fderiv]
  simp only [smul_apply, sub_apply, smul_eq_mul]
  ring

/-- Derivative of `slater2 φ ψ` in its second coordinate. -/
private lemma slater2_fderiv_snd (φ ψ : ℝ³ → ℝ) (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (hψ : ∀ x, DifferentiableAt ℝ ψ x) (x y : ℝ³) (i : Fin 3) :
    fderiv ℝ (fun y' => slater2 φ ψ (x, y')) y (Pi.single i 1) =
      (Real.sqrt 2)⁻¹ * (fderiv ℝ ψ y (Pi.single i 1) * φ x
        - fderiv ℝ φ y (Pi.single i 1) * ψ x) := by
  have hF : HasFDerivAt (fun y' : ℝ³ => φ x * ψ y') (φ x • fderiv ℝ ψ y) y :=
    (hψ y).hasFDerivAt.const_mul (φ x)
  have hG : HasFDerivAt (fun y' : ℝ³ => ψ x * φ y') (ψ x • fderiv ℝ φ y) y :=
    (hφ y).hasFDerivAt.const_mul (ψ x)
  have h3 : HasFDerivAt (fun y' : ℝ³ => φ x * ψ y' - ψ x * φ y')
      (φ x • fderiv ℝ ψ y - ψ x • fderiv ℝ φ y) y := hF.sub hG
  have h4 : HasFDerivAt (fun y' : ℝ³ => (Real.sqrt 2)⁻¹ * (φ x * ψ y' - ψ x * φ y'))
      ((Real.sqrt 2)⁻¹ • (φ x • fderiv ℝ ψ y - ψ x • fderiv ℝ φ y)) y :=
    h3.const_mul (Real.sqrt 2)⁻¹
  change fderiv ℝ (fun y' : ℝ³ => (Real.sqrt 2)⁻¹ * (φ x * ψ y' - ψ x * φ y')) y
    (Pi.single i 1) = _
  rw [h4.fderiv]
  simp only [smul_apply, sub_apply, smul_eq_mul]
  ring

/-- Pointwise expansion of the squared gradient of `slater2 φ ψ` in the first coordinate. -/
private lemma sum_sq_slater2_fst (φ ψ : ℝ³ → ℝ) (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (hψ : ∀ x, DifferentiableAt ℝ ψ x) (x y : ℝ³) :
    ∑ i, (fderiv ℝ (fun x' => slater2 φ ψ (x', y)) x (Pi.single i 1)) ^ 2 =
      (1 / 2) * (gradSq φ x * (ψ y * ψ y) - 2 * gradDot φ ψ x * (φ y * ψ y)
        + gradSq ψ x * (φ y * φ y)) := by
  have hder (i : Fin 3) : fderiv ℝ (fun x' => slater2 φ ψ (x', y)) x (Pi.single i 1) =
      (Real.sqrt 2)⁻¹ * (fderiv ℝ φ x (Pi.single i 1) * ψ y
        - fderiv ℝ ψ x (Pi.single i 1) * φ y) := slater2_fderiv_fst φ ψ hφ hψ x y i
  simp only [hder]
  rw [show (∑ i, ((Real.sqrt 2)⁻¹ * (fderiv ℝ φ x (Pi.single i 1) * ψ y
        - fderiv ℝ ψ x (Pi.single i 1) * φ y)) ^ 2)
      = (1 / 2) * ∑ i, (fderiv ℝ φ x (Pi.single i 1) * ψ y
        - fderiv ℝ ψ x (Pi.single i 1) * φ y) ^ 2 from by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, sqrt2_inv_sq]]
  congr 1
  have hexp (i : Fin 3) :
      (fderiv ℝ φ x (Pi.single i 1) * ψ y - fderiv ℝ ψ x (Pi.single i 1) * φ y) ^ 2 =
      (fderiv ℝ φ x (Pi.single i 1)) ^ 2 * ψ y ^ 2
        - 2 * ((fderiv ℝ φ x (Pi.single i 1)) * (fderiv ℝ ψ x (Pi.single i 1))) * (ψ y * φ y)
        + (fderiv ℝ ψ x (Pi.single i 1)) ^ 2 * φ y ^ 2 := by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hS1 : (∑ i, (fderiv ℝ φ x (Pi.single i 1)) ^ 2 * ψ y ^ 2)
      = (∑ i, (fderiv ℝ φ x (Pi.single i 1)) ^ 2) * ψ y ^ 2 := by
    rw [← Finset.sum_mul]
  have hS2 : (∑ i, 2 * ((fderiv ℝ φ x (Pi.single i 1)) * (fderiv ℝ ψ x (Pi.single i 1)))
        * (ψ y * φ y))
      = (2 * ∑ i, (fderiv ℝ φ x (Pi.single i 1)) * (fderiv ℝ ψ x (Pi.single i 1)))
        * (ψ y * φ y) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hS3 : (∑ i, (fderiv ℝ ψ x (Pi.single i 1)) ^ 2 * φ y ^ 2)
      = (∑ i, (fderiv ℝ ψ x (Pi.single i 1)) ^ 2) * φ y ^ 2 := by
    rw [← Finset.sum_mul]
  rw [hS1, hS2, hS3]
  simp only [gradSq, gradDot]
  ring

/-- Pointwise expansion of the squared gradient of `slater2 φ ψ` in the second coordinate. -/
private lemma sum_sq_slater2_snd (φ ψ : ℝ³ → ℝ) (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (hψ : ∀ x, DifferentiableAt ℝ ψ x) (x y : ℝ³) :
    ∑ i, (fderiv ℝ (fun y' => slater2 φ ψ (x, y')) y (Pi.single i 1)) ^ 2 =
      (1 / 2) * ((φ x * φ x) * gradSq ψ y - 2 * (φ x * ψ x) * gradDot ψ φ y
        + (ψ x * ψ x) * gradSq φ y) := by
  have hder (i : Fin 3) : fderiv ℝ (fun y' => slater2 φ ψ (x, y')) y (Pi.single i 1) =
      (Real.sqrt 2)⁻¹ * (fderiv ℝ ψ y (Pi.single i 1) * φ x
        - fderiv ℝ φ y (Pi.single i 1) * ψ x) := slater2_fderiv_snd φ ψ hφ hψ x y i
  simp only [hder]
  rw [show (∑ i, ((Real.sqrt 2)⁻¹ * (fderiv ℝ ψ y (Pi.single i 1) * φ x
        - fderiv ℝ φ y (Pi.single i 1) * ψ x)) ^ 2)
      = (1 / 2) * ∑ i, (fderiv ℝ ψ y (Pi.single i 1) * φ x
        - fderiv ℝ φ y (Pi.single i 1) * ψ x) ^ 2 from by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, sqrt2_inv_sq]]
  congr 1
  have hexp (i : Fin 3) :
      (fderiv ℝ ψ y (Pi.single i 1) * φ x - fderiv ℝ φ y (Pi.single i 1) * ψ x) ^ 2 =
      (fderiv ℝ ψ y (Pi.single i 1)) ^ 2 * φ x ^ 2
        - 2 * ((fderiv ℝ ψ y (Pi.single i 1)) * (fderiv ℝ φ y (Pi.single i 1))) * (φ x * ψ x)
        + (fderiv ℝ φ y (Pi.single i 1)) ^ 2 * ψ x ^ 2 := by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hS1 : (∑ i, (fderiv ℝ ψ y (Pi.single i 1)) ^ 2 * φ x ^ 2)
      = (∑ i, (fderiv ℝ ψ y (Pi.single i 1)) ^ 2) * φ x ^ 2 := by
    rw [← Finset.sum_mul]
  have hS2 : (∑ i, 2 * ((fderiv ℝ ψ y (Pi.single i 1)) * (fderiv ℝ φ y (Pi.single i 1)))
        * (φ x * ψ x))
      = (2 * ∑ i, (fderiv ℝ ψ y (Pi.single i 1)) * (fderiv ℝ φ y (Pi.single i 1)))
        * (φ x * ψ x) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hS3 : (∑ i, (fderiv ℝ φ y (Pi.single i 1)) ^ 2 * ψ x ^ 2)
      = (∑ i, (fderiv ℝ φ y (Pi.single i 1)) ^ 2) * ψ x ^ 2 := by
    rw [← Finset.sum_mul]
  rw [hS1, hS2, hS3]
  simp only [gradSq, gradDot]
  ring

/-- Integrability of a quadratic combination of a function of `z.1` and a function of `z.2`. -/
private lemma integrable_quadratic (P Q R S T U : ℝ³ → ℝ)
    (hP : Integrable P) (hQ : Integrable Q) (hR : Integrable R) (hS : Integrable S)
    (hT : Integrable T) (hU : Integrable U) :
    Integrable (fun z : ℝ³ × ℝ³ =>
      (1 / 2) * (P z.1 * Q z.2 - 2 * R z.1 * S z.2 + T z.1 * U z.2))
      (volume.prod volume) := by
  have h1 : Integrable (fun z : ℝ³ × ℝ³ => P z.1 * Q z.2) (volume.prod volume) :=
    hP.mul_prod hQ
  have h2 : Integrable (fun z : ℝ³ × ℝ³ => 2 * R z.1 * S z.2) (volume.prod volume) :=
    (hR.const_mul 2).mul_prod hS
  have h3 : Integrable (fun z : ℝ³ × ℝ³ => T z.1 * U z.2) (volume.prod volume) :=
    hT.mul_prod hU
  refine ((h1.sub h2).add h3).const_mul (1 / 2) |>.congr ?_
  filter_upwards with z
  simp only [Pi.sub_apply, Pi.add_apply]

/-- The integral of a quadratic combination of a function of `z.1` and a function of `z.2`. -/
private lemma integral_quadratic (P Q R S T U : ℝ³ → ℝ)
    (hP : Integrable P) (hQ : Integrable Q) (hR : Integrable R) (hS : Integrable S)
    (hT : Integrable T) (hU : Integrable U) :
    ∫ z, (1 / 2) * (P z.1 * Q z.2 - 2 * R z.1 * S z.2 + T z.1 * U z.2)
        ∂(volume.prod volume)
      = (1 / 2) * ((∫ x, P x) * (∫ y, Q y) - 2 * (∫ x, R x) * (∫ y, S y)
          + (∫ x, T x) * (∫ y, U y)) := by
  have hInt := integrable_quadratic P Q R S T U hP hQ hR hS hT hU
  have hinner (x : ℝ³) :
      (∫ y, (1 / 2) * (P x * Q y - 2 * R x * S y + T x * U y)) =
        (1 / 2) * (P x * (∫ y, Q y) - 2 * R x * (∫ y, S y) + T x * (∫ y, U y)) := by
    have h1 : Integrable (fun y => P x * Q y) volume := hQ.const_mul (P x)
    have h2 : Integrable (fun y => 2 * R x * S y) volume := hS.const_mul (2 * R x)
    have h3 : Integrable (fun y => T x * U y) volume := hU.const_mul (T x)
    calc ∫ y, (1 / 2) * (P x * Q y - 2 * R x * S y + T x * U y)
        = (1 / 2) * ∫ y, P x * Q y - 2 * R x * S y + T x * U y := integral_const_mul _ _
      _ = (1 / 2) * ((∫ y, P x * Q y - 2 * R x * S y) + ∫ y, T x * U y) := by
          congr 1
          exact integral_add (h1.sub h2) h3
      _ = (1 / 2) * (((∫ y, P x * Q y) - ∫ y, 2 * R x * S y) + ∫ y, T x * U y) := by
          congr 2
          exact integral_sub h1 h2
      _ = (1 / 2) * ((P x * (∫ y, Q y) - (2 * R x) * (∫ y, S y)) + T x * (∫ y, U y)) := by
          congr 1
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
      _ = (1 / 2) * (P x * (∫ y, Q y) - 2 * R x * (∫ y, S y) + T x * (∫ y, U y)) := by ring
  have houter :
      (∫ x, (1 / 2) * (P x * (∫ y, Q y) - 2 * R x * (∫ y, S y) + T x * (∫ y, U y))) =
        (1 / 2) * ((∫ x, P x) * (∫ y, Q y) - 2 * (∫ x, R x) * (∫ y, S y)
          + (∫ x, T x) * (∫ y, U y)) := by
    have h1 : Integrable (fun x => P x * (∫ y, Q y)) volume := hP.mul_const _
    have h2 : Integrable (fun x => 2 * R x * (∫ y, S y)) volume :=
      (hR.const_mul (2 * (∫ y, S y))).congr
        (Filter.Eventually.of_forall fun x => by ring)
    have h3 : Integrable (fun x => T x * (∫ y, U y)) volume := hT.mul_const _
    calc ∫ x, (1 / 2) * (P x * (∫ y, Q y) - 2 * R x * (∫ y, S y) + T x * (∫ y, U y))
        = (1 / 2) * ∫ x, P x * (∫ y, Q y) - 2 * R x * (∫ y, S y) + T x * (∫ y, U y) :=
          integral_const_mul _ _
      _ = (1 / 2) * ((∫ x, P x * (∫ y, Q y) - 2 * R x * (∫ y, S y))
            + ∫ x, T x * (∫ y, U y)) := by
          congr 1
          exact integral_add (h1.sub h2) h3
      _ = (1 / 2) * (((∫ x, P x * (∫ y, Q y)) - ∫ x, 2 * R x * (∫ y, S y))
            + ∫ x, T x * (∫ y, U y)) := by
          congr 2
          exact integral_sub h1 h2
      _ = (1 / 2) * (((∫ x, P x) * (∫ y, Q y) - (∫ x, 2 * R x) * (∫ y, S y))
            + (∫ x, T x) * (∫ y, U y)) := by
          congr 1
          rw [integral_mul_const, integral_mul_const, integral_mul_const]
      _ = (1 / 2) * (((∫ x, P x) * (∫ y, Q y) - 2 * (∫ x, R x) * (∫ y, S y))
            + (∫ x, T x) * (∫ y, U y)) := by
          congr 2
          rw [integral_const_mul]
      _ = (1 / 2) * ((∫ x, P x) * (∫ y, Q y) - 2 * (∫ x, R x) * (∫ y, S y)
            + (∫ x, T x) * (∫ y, U y)) := by ring
  rw [integral_prod _ hInt]
  simp only [hinner]
  exact houter

/-- The gradient-squared integral is twice the kinetic integral. -/
private lemma integral_gradSq (φ : ℝ³ → ℝ) : ∫ x, gradSq φ x = 2 * kinetic φ φ := by
  have h : gradSq φ = fun x =>
      ∑ i, fderiv ℝ φ x (Pi.single i 1) * fderiv ℝ φ x (Pi.single i 1) := by
    funext x
    simp only [gradSq]
    exact Finset.sum_congr rfl fun _ _ => pow_two _
  rw [h]
  unfold kinetic
  ring

/-- The gradient-dot integral is twice the kinetic integral of the pair. -/
private lemma integral_gradDot (φ ψ : ℝ³ → ℝ) : ∫ x, gradDot φ ψ x = 2 * kinetic φ ψ := by
  unfold gradDot kinetic
  ring


/-- Integrability of the first-coordinate kinetic integrand. -/
private lemma integrable_sum_sq_fst (φ ψ : ℝ³ → ℝ) (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (hψ : ∀ x, DifferentiableAt ℝ ψ x)
    (hgradφ : Integrable (gradSq φ)) (hgradψ : Integrable (gradSq ψ))
    (hgradφψ : Integrable (gradDot φ ψ))
    (hφφ : Integrable (fun x => φ x * φ x)) (hψψ : Integrable (fun x => ψ x * ψ x))
    (hφψ : Integrable (fun x => φ x * ψ x)) :
    Integrable (fun z : ℝ³ × ℝ³ =>
      ∑ i, (fderiv ℝ (fun x' => slater2 φ ψ (x', z.2)) z.1 (Pi.single i 1)) ^ 2)
      (volume.prod volume) := by
  refine (integrable_quadratic (gradSq φ) (fun y => ψ y * ψ y) (gradDot φ ψ)
    (fun y => φ y * ψ y) (gradSq ψ) (fun y => φ y * φ y)
    hgradφ hψψ hgradφψ hφψ hgradψ hφφ).congr ?_
  filter_upwards with z
  simp only [sum_sq_slater2_fst φ ψ hφ hψ]

/-- Integrability of the second-coordinate kinetic integrand. -/
private lemma integrable_sum_sq_snd (φ ψ : ℝ³ → ℝ) (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (hψ : ∀ x, DifferentiableAt ℝ ψ x)
    (hgradφ : Integrable (gradSq φ)) (hgradψ : Integrable (gradSq ψ))
    (hgradφψ : Integrable (gradDot φ ψ))
    (hφφ : Integrable (fun x => φ x * φ x)) (hψψ : Integrable (fun x => ψ x * ψ x))
    (hφψ : Integrable (fun x => φ x * ψ x)) :
    Integrable (fun z : ℝ³ × ℝ³ =>
      ∑ i, (fderiv ℝ (fun y' => slater2 φ ψ (z.1, y')) z.2 (Pi.single i 1)) ^ 2)
      (volume.prod volume) := by
  have hgradψφ : Integrable (gradDot ψ φ) := by
    refine hgradφψ.congr ?_
    filter_upwards with x
    simp only [gradDot]
    exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).symm
  refine (integrable_quadratic (fun x => φ x * φ x) (gradSq ψ) (fun x => φ x * ψ x)
    (gradDot ψ φ) (fun x => ψ x * ψ x) (gradSq φ)
    hφφ hgradψ hφψ hgradψφ hψψ hgradφ).congr ?_
  filter_upwards with z
  simp only [sum_sq_slater2_snd φ ψ hφ hψ]

/-- The first-coordinate kinetic integral of the Slater determinant. -/
private lemma twoElectronKinetic_fst (φ ψ : ℝ³ → ℝ) (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (hψ : ∀ x, DifferentiableAt ℝ ψ x)
    (hgradφ : Integrable (gradSq φ)) (hgradψ : Integrable (gradSq ψ))
    (hgradφψ : Integrable (gradDot φ ψ))
    (hφφ : Integrable (fun x => φ x * φ x)) (hψψ : Integrable (fun x => ψ x * ψ x))
    (hφψ : Integrable (fun x => φ x * ψ x))
    (hnφ : ∫ x, φ x * φ x = 1) (hnψ : ∫ x, ψ x * ψ x = 1) (hoφψ : ∫ x, φ x * ψ x = 0) :
    ∫ z, ∑ i, (fderiv ℝ (fun x' => slater2 φ ψ (x', z.2)) z.1 (Pi.single i 1)) ^ 2
        ∂(volume.prod volume) = kinetic φ φ + kinetic ψ ψ := by
  have hcongr : (fun z : ℝ³ × ℝ³ =>
        ∑ i, (fderiv ℝ (fun x' => slater2 φ ψ (x', z.2)) z.1 (Pi.single i 1)) ^ 2)
      =ᵐ[volume.prod volume]
      fun z => (1 / 2) * (gradSq φ z.1 * (fun y => ψ y * ψ y) z.2
        - 2 * gradDot φ ψ z.1 * (fun y => φ y * ψ y) z.2
        + gradSq ψ z.1 * (fun y => φ y * φ y) z.2) :=
    Filter.Eventually.of_forall fun z => by
      simp only [sum_sq_slater2_fst φ ψ hφ hψ]
  rw [integral_congr_ae hcongr,
    integral_quadratic (gradSq φ) (fun y => ψ y * ψ y) (gradDot φ ψ) (fun y => φ y * ψ y)
      (gradSq ψ) (fun y => φ y * φ y) hgradφ hψψ hgradφψ hφψ hgradψ hφφ,
    integral_gradSq, integral_gradDot, integral_gradSq, hnφ, hnψ, hoφψ]
  ring

/-- The second-coordinate kinetic integral of the Slater determinant. -/
private lemma twoElectronKinetic_snd (φ ψ : ℝ³ → ℝ) (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (hψ : ∀ x, DifferentiableAt ℝ ψ x)
    (hgradφ : Integrable (gradSq φ)) (hgradψ : Integrable (gradSq ψ))
    (hgradφψ : Integrable (gradDot φ ψ))
    (hφφ : Integrable (fun x => φ x * φ x)) (hψψ : Integrable (fun x => ψ x * ψ x))
    (hφψ : Integrable (fun x => φ x * ψ x))
    (hnφ : ∫ x, φ x * φ x = 1) (hnψ : ∫ x, ψ x * ψ x = 1) (hoφψ : ∫ x, φ x * ψ x = 0) :
    ∫ z, ∑ i, (fderiv ℝ (fun y' => slater2 φ ψ (z.1, y')) z.2 (Pi.single i 1)) ^ 2
        ∂(volume.prod volume) = kinetic φ φ + kinetic ψ ψ := by
  have hcongr : (fun z : ℝ³ × ℝ³ =>
        ∑ i, (fderiv ℝ (fun y' => slater2 φ ψ (z.1, y')) z.2 (Pi.single i 1)) ^ 2)
      =ᵐ[volume.prod volume]
      fun z => (1 / 2) * ((fun x => φ x * φ x) z.1 * gradSq ψ z.2
        - 2 * (fun x => φ x * ψ x) z.1 * gradDot ψ φ z.2
        + (fun x => ψ x * ψ x) z.1 * gradSq φ z.2) :=
    Filter.Eventually.of_forall fun z => by
      simp only [sum_sq_slater2_snd φ ψ hφ hψ]
  have hgradψφ : Integrable (gradDot ψ φ) := by
    refine hgradφψ.congr ?_
    filter_upwards with x
    simp only [gradDot]
    exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).symm
  rw [integral_congr_ae hcongr,
    integral_quadratic (fun x => φ x * φ x) (gradSq ψ) (fun x => φ x * ψ x) (gradDot ψ φ)
      (fun x => ψ x * ψ x) (gradSq φ) hφφ hgradψ hφψ hgradψφ hψψ hgradφ,
    integral_gradSq, integral_gradDot, integral_gradSq, hnφ, hnψ, hoφψ]
  rw [kinetic_comm ψ φ]
  ring

/-- The kinetic part of the first-quantized two-electron energy of a Slater determinant is the
sum of the one-electron kinetic energies of its orbitals. -/
theorem twoElectronKinetic_slater2 (φ ψ : ℝ³ → ℝ) (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (hψ : ∀ x, DifferentiableAt ℝ ψ x)
    (hgradφ : Integrable (gradSq φ)) (hgradψ : Integrable (gradSq ψ))
    (hgradφψ : Integrable (gradDot φ ψ))
    (hφφ : Integrable (fun x => φ x * φ x)) (hψψ : Integrable (fun x => ψ x * ψ x))
    (hφψ : Integrable (fun x => φ x * ψ x))
    (hnφ : ∫ x, φ x * φ x = 1) (hnψ : ∫ x, ψ x * ψ x = 1) (hoφψ : ∫ x, φ x * ψ x = 0) :
    twoElectronKinetic (slater2 φ ψ) = kinetic φ φ + kinetic ψ ψ := by
  have hFint := integrable_sum_sq_fst φ ψ hφ hψ hgradφ hgradψ hgradφψ hφφ hψψ hφψ
  have hGint := integrable_sum_sq_snd φ ψ hφ hψ hgradφ hgradψ hgradφψ hφφ hψψ hφψ
  have h1 := twoElectronKinetic_fst φ ψ hφ hψ hgradφ hgradψ hgradφψ hφφ hψψ hφψ hnφ hnψ hoφψ
  have h2 := twoElectronKinetic_snd φ ψ hφ hψ hgradφ hgradψ hgradφψ hφφ hψψ hφψ hnφ hnψ hoφψ
  unfold twoElectronKinetic
  rw [integral_add hFint hGint, h1, h2]
  ring

/-! ## The potential part -/

/-- Pointwise expansion of the `z.1` half of the potential integrand of the Slater determinant. -/
private lemma potential_fst_pointwise (φ ψ V : ℝ³ → ℝ) (z : ℝ³ × ℝ³) :
    V z.1 * slater2 φ ψ z ^ 2 =
      (1 / 2) * (V z.1 * (φ z.1 * φ z.1) * (ψ z.2 * ψ z.2)
          - 2 * (V z.1 * (φ z.1 * ψ z.1)) * (φ z.2 * ψ z.2)
          + V z.1 * (ψ z.1 * ψ z.1) * (φ z.2 * φ z.2)) := by
  unfold slater2
  rw [mul_pow, sqrt2_inv_sq]
  ring

/-- Pointwise expansion of the `z.2` half of the potential integrand of the Slater determinant. -/
private lemma potential_snd_pointwise (φ ψ V : ℝ³ → ℝ) (z : ℝ³ × ℝ³) :
    V z.2 * slater2 φ ψ z ^ 2 =
      (1 / 2) * ((φ z.1 * φ z.1) * (V z.2 * (ψ z.2 * ψ z.2))
          - 2 * (φ z.1 * ψ z.1) * (V z.2 * (φ z.2 * ψ z.2))
          + (ψ z.1 * ψ z.1) * (V z.2 * (φ z.2 * φ z.2))) := by
  unfold slater2
  rw [mul_pow, sqrt2_inv_sq]
  ring

/-- The `z.1` half of the potential integral. -/
private lemma twoElectronPotential_fst (φ ψ V : ℝ³ → ℝ)
    (hVφφ : Integrable (fun x => V x * (φ x * φ x)))
    (hVψψ : Integrable (fun x => V x * (ψ x * ψ x)))
    (hVφψ : Integrable (fun x => V x * (φ x * ψ x)))
    (hφφ : Integrable (fun x => φ x * φ x)) (hψψ : Integrable (fun x => ψ x * ψ x))
    (hφψ : Integrable (fun x => φ x * ψ x))
    (hnφ : ∫ x, φ x * φ x = 1) (hnψ : ∫ x, ψ x * ψ x = 1) (hoφψ : ∫ x, φ x * ψ x = 0) :
    ∫ z, V z.1 * slater2 φ ψ z ^ 2 ∂(volume.prod volume)
      = (1 / 2) * ((∫ x, V x * (φ x * φ x)) + ∫ x, V x * (ψ x * ψ x)) := by
  have hcongr : (fun z : ℝ³ × ℝ³ => V z.1 * slater2 φ ψ z ^ 2) =ᵐ[volume.prod volume]
      fun z => (1 / 2) * ((fun x => V x * (φ x * φ x)) z.1 * (fun y => ψ y * ψ y) z.2
        - 2 * (fun x => V x * (φ x * ψ x)) z.1 * (fun y => φ y * ψ y) z.2
        + (fun x => V x * (ψ x * ψ x)) z.1 * (fun y => φ y * φ y) z.2) :=
    Filter.Eventually.of_forall fun z => by
      simp only [potential_fst_pointwise φ ψ V]
  rw [integral_congr_ae hcongr,
    integral_quadratic (fun x => V x * (φ x * φ x)) (fun y => ψ y * ψ y)
      (fun x => V x * (φ x * ψ x)) (fun y => φ y * ψ y)
      (fun x => V x * (ψ x * ψ x)) (fun y => φ y * φ y)
      hVφφ hψψ hVφψ hφψ hVψψ hφφ,
    hnφ, hnψ, hoφψ]
  ring

/-- The `z.2` half of the potential integral. -/
private lemma twoElectronPotential_snd (φ ψ V : ℝ³ → ℝ)
    (hVφφ : Integrable (fun x => V x * (φ x * φ x)))
    (hVψψ : Integrable (fun x => V x * (ψ x * ψ x)))
    (hVφψ : Integrable (fun x => V x * (φ x * ψ x)))
    (hφφ : Integrable (fun x => φ x * φ x)) (hψψ : Integrable (fun x => ψ x * ψ x))
    (hφψ : Integrable (fun x => φ x * ψ x))
    (hnφ : ∫ x, φ x * φ x = 1) (hnψ : ∫ x, ψ x * ψ x = 1) (hoφψ : ∫ x, φ x * ψ x = 0) :
    ∫ z, V z.2 * slater2 φ ψ z ^ 2 ∂(volume.prod volume)
      = (1 / 2) * ((∫ x, V x * (φ x * φ x)) + ∫ x, V x * (ψ x * ψ x)) := by
  have hcongr : (fun z : ℝ³ × ℝ³ => V z.2 * slater2 φ ψ z ^ 2) =ᵐ[volume.prod volume]
      fun z => (1 / 2) * ((fun x => φ x * φ x) z.1 * (fun y => V y * (ψ y * ψ y)) z.2
        - 2 * (fun x => φ x * ψ x) z.1 * (fun y => V y * (φ y * ψ y)) z.2
        + (fun x => ψ x * ψ x) z.1 * (fun y => V y * (φ y * φ y)) z.2) :=
    Filter.Eventually.of_forall fun z => by
      simp only [potential_snd_pointwise φ ψ V]
  rw [integral_congr_ae hcongr,
    integral_quadratic (fun x => φ x * φ x) (fun y => V y * (ψ y * ψ y))
      (fun x => φ x * ψ x) (fun y => V y * (φ y * ψ y))
      (fun x => ψ x * ψ x) (fun y => V y * (φ y * φ y))
      hφφ hVψψ hφψ hVφψ hψψ hVφφ,
    hnφ, hnψ, hoφψ]
  ring

/-- Integrability of the first half of the potential integrand. -/
private lemma integrable_potential_fst (φ ψ V : ℝ³ → ℝ)
    (hVφφ : Integrable (fun x => V x * (φ x * φ x)))
    (hVψψ : Integrable (fun x => V x * (ψ x * ψ x)))
    (hVφψ : Integrable (fun x => V x * (φ x * ψ x)))
    (hφφ : Integrable (fun x => φ x * φ x)) (hψψ : Integrable (fun x => ψ x * ψ x))
    (hφψ : Integrable (fun x => φ x * ψ x)) :
    Integrable (fun z : ℝ³ × ℝ³ => V z.1 * slater2 φ ψ z ^ 2) (volume.prod volume) := by
  refine (integrable_quadratic (fun x => V x * (φ x * φ x)) (fun y => ψ y * ψ y)
    (fun x => V x * (φ x * ψ x)) (fun y => φ y * ψ y)
    (fun x => V x * (ψ x * ψ x)) (fun y => φ y * φ y)
    hVφφ hψψ hVφψ hφψ hVψψ hφφ).congr ?_
  filter_upwards with z
  simp only [potential_fst_pointwise φ ψ V]

/-- Integrability of the second half of the potential integrand. -/
private lemma integrable_potential_snd (φ ψ V : ℝ³ → ℝ)
    (hVφφ : Integrable (fun x => V x * (φ x * φ x)))
    (hVψψ : Integrable (fun x => V x * (ψ x * ψ x)))
    (hVφψ : Integrable (fun x => V x * (φ x * ψ x)))
    (hφφ : Integrable (fun x => φ x * φ x)) (hψψ : Integrable (fun x => ψ x * ψ x))
    (hφψ : Integrable (fun x => φ x * ψ x)) :
    Integrable (fun z : ℝ³ × ℝ³ => V z.2 * slater2 φ ψ z ^ 2) (volume.prod volume) := by
  refine (integrable_quadratic (fun x => φ x * φ x) (fun y => V y * (ψ y * ψ y))
    (fun x => φ x * ψ x) (fun y => V y * (φ y * ψ y))
    (fun x => ψ x * ψ x) (fun y => V y * (φ y * φ y))
    hφφ hVψψ hφψ hVφψ hψψ hVφφ).congr ?_
  filter_upwards with z
  simp only [potential_snd_pointwise φ ψ V]

/-- The potential part of the first-quantized two-electron energy of a Slater determinant is the
sum of the one-electron potential energies of its orbitals. -/
theorem twoElectronPotential_slater2 (Z : κ → ℝ) (C : κ → ℝ³) (φ ψ : ℝ³ → ℝ)
    (hVφφ : Integrable (fun x => nuclearPotential Z C x * (φ x * φ x)))
    (hVψψ : Integrable (fun x => nuclearPotential Z C x * (ψ x * ψ x)))
    (hVφψ : Integrable (fun x => nuclearPotential Z C x * (φ x * ψ x)))
    (hφφ : Integrable (fun x => φ x * φ x)) (hψψ : Integrable (fun x => ψ x * ψ x))
    (hφψ : Integrable (fun x => φ x * ψ x))
    (hnφ : ∫ x, φ x * φ x = 1) (hnψ : ∫ x, ψ x * ψ x = 1) (hoφψ : ∫ x, φ x * ψ x = 0) :
    twoElectronPotential Z C (slater2 φ ψ)
      = (∫ x, nuclearPotential Z C x * (φ x * φ x))
        + ∫ x, nuclearPotential Z C x * (ψ x * ψ x) := by
  have hpoint (z : ℝ³ × ℝ³) :
      (nuclearPotential Z C z.1 + nuclearPotential Z C z.2) * slater2 φ ψ z ^ 2
        = nuclearPotential Z C z.1 * slater2 φ ψ z ^ 2
          + nuclearPotential Z C z.2 * slater2 φ ψ z ^ 2 := by ring
  have hFint := integrable_potential_fst φ ψ (nuclearPotential Z C) hVφφ hVψψ hVφψ hφφ hψψ hφψ
  have hGint := integrable_potential_snd φ ψ (nuclearPotential Z C) hVφφ hVψψ hVφψ hφφ hψψ hφψ
  have h1 := twoElectronPotential_fst φ ψ (nuclearPotential Z C) hVφφ hVψψ hVφψ hφφ hψψ hφψ
    hnφ hnψ hoφψ
  have h2 := twoElectronPotential_snd φ ψ (nuclearPotential Z C) hVφφ hVψψ hVφψ hφφ hψψ hφψ
    hnφ hnψ hoφψ
  unfold twoElectronPotential
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint), integral_add hFint hGint, h1, h2]
  ring

/-! ## The Coulomb part -/

/-- The `(φφ|ψψ)` term of the Coulomb integrand, as a function on `ℝ³ × ℝ³`. -/
noncomputable def coulombA (φ ψ : ℝ³ → ℝ) : ℝ³ × ℝ³ → ℝ :=
  fun z => φ z.1 * φ z.1 * coulomb z.1 z.2 * (ψ z.2 * ψ z.2)

/-- The `(φψ|ψφ)` exchange term of the Coulomb integrand. -/
noncomputable def coulombB (φ ψ : ℝ³ → ℝ) : ℝ³ × ℝ³ → ℝ :=
  fun z => φ z.1 * ψ z.1 * coulomb z.1 z.2 * (φ z.2 * ψ z.2)

/-- The `(ψψ|φφ)` term of the Coulomb integrand. -/
noncomputable def coulombC (φ ψ : ℝ³ → ℝ) : ℝ³ × ℝ³ → ℝ :=
  fun z => ψ z.1 * ψ z.1 * coulomb z.1 z.2 * (φ z.2 * φ z.2)

private lemma integral_coulombA (φ ψ : ℝ³ → ℝ)
    (h : Integrable (coulombA φ ψ) (volume.prod volume)) :
    ∫ z, coulombA φ ψ z ∂(volume.prod volume) = electronRepulsion φ φ ψ ψ := by
  rw [integral_prod _ h]
  unfold coulombA electronRepulsion
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

private lemma integral_coulombB (φ ψ : ℝ³ → ℝ)
    (h : Integrable (coulombB φ ψ) (volume.prod volume)) :
    ∫ z, coulombB φ ψ z ∂(volume.prod volume) = electronRepulsion φ ψ ψ φ := by
  rw [integral_prod _ h]
  unfold coulombB electronRepulsion
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

private lemma integral_coulombC (φ ψ : ℝ³ → ℝ)
    (h : Integrable (coulombC φ ψ) (volume.prod volume)) :
    ∫ z, coulombC φ ψ z ∂(volume.prod volume) = electronRepulsion ψ ψ φ φ := by
  rw [integral_prod _ h]
  unfold coulombC electronRepulsion
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

/-- The Coulomb part of the first-quantized two-electron energy of a Slater determinant is the
Coulomb minus exchange combination of its orbitals. -/
theorem twoElectronCoulomb_slater2 (φ ψ : ℝ³ → ℝ)
    (hA : Integrable (coulombA φ ψ) (volume.prod volume))
    (hB : Integrable (coulombB φ ψ) (volume.prod volume))
    (hC : Integrable (coulombC φ ψ) (volume.prod volume)) :
    twoElectronCoulomb (slater2 φ ψ)
      = (1 / 2) * electronRepulsion φ φ ψ ψ - electronRepulsion φ ψ ψ φ
        + (1 / 2) * electronRepulsion ψ ψ φ φ := by
  have hpoint : (fun z : ℝ³ × ℝ³ => slater2 φ ψ z ^ 2 * coulomb z.1 z.2) =
      fun z => (1 / 2) * coulombA φ ψ z - coulombB φ ψ z + (1 / 2) * coulombC φ ψ z := by
    funext z
    unfold slater2 coulombA coulombB coulombC
    rw [mul_pow, sqrt2_inv_sq]
    ring
  unfold twoElectronCoulomb
  rw [hpoint]
  have hAB : Integrable (fun z : ℝ³ × ℝ³ =>
      (1 / 2) * coulombA φ ψ z - coulombB φ ψ z) (volume.prod volume) :=
    (hA.const_mul (1 / 2)).sub hB
  calc ∫ z, (1 / 2) * coulombA φ ψ z - coulombB φ ψ z + (1 / 2) * coulombC φ ψ z
        ∂(volume.prod volume)
      = (∫ z, ((1 / 2) * coulombA φ ψ z - coulombB φ ψ z) ∂(volume.prod volume))
          + ∫ z, (1 / 2) * coulombC φ ψ z ∂(volume.prod volume) :=
        integral_add hAB (hC.const_mul (1 / 2))
    _ = ((∫ z, (1 / 2) * coulombA φ ψ z ∂(volume.prod volume))
            - ∫ z, coulombB φ ψ z ∂(volume.prod volume))
          + ∫ z, (1 / 2) * coulombC φ ψ z ∂(volume.prod volume) := by
        congr 1
        exact integral_sub (hA.const_mul (1 / 2)) hB
    _ = ((1 / 2) * ∫ z, coulombA φ ψ z ∂(volume.prod volume)
            - ∫ z, coulombB φ ψ z ∂(volume.prod volume))
          + (1 / 2) * ∫ z, coulombC φ ψ z ∂(volume.prod volume) := by
        rw [integral_const_mul, integral_const_mul]
    _ = (1 / 2) * electronRepulsion φ φ ψ ψ - electronRepulsion φ ψ ψ φ
          + (1 / 2) * electronRepulsion ψ ψ φ φ := by
        rw [integral_coulombA φ ψ hA, integral_coulombB φ ψ hB, integral_coulombC φ ψ hC]

/-! ## Assembling the two-electron expectation value -/

/-- Integrability of `nuclearPotential Z C` times an orbital product, from the per-nucleus
integrability conditions. -/
private lemma integrable_nuclearPotential_mul (Z : κ → ℝ) (C : κ → ℝ³) (φ ψ : ℝ³ → ℝ)
    (h : ∀ k, Integrable (fun x => coulomb x (C k) * (φ x * ψ x))) :
    Integrable (fun x => nuclearPotential Z C x * (φ x * ψ x)) := by
  have hsum : (fun x => nuclearPotential Z C x * (φ x * ψ x)) =
      fun x => ∑ k, (-Z k) * (coulomb x (C k) * (φ x * ψ x)) := by
    funext x
    unfold nuclearPotential
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun k _ => (h k).const_mul (-Z k)

/-- The integral of `nuclearPotential Z C` against an orbital product is the sum over the nuclei
of the corresponding nuclear-attraction integrals. -/
private lemma integral_nuclearPotential_mul (Z : κ → ℝ) (C : κ → ℝ³) (φ ψ : ℝ³ → ℝ)
    (h : ∀ k, Integrable (fun x => coulomb x (C k) * (φ x * ψ x))) :
    ∫ x, nuclearPotential Z C x * (φ x * ψ x)
      = ∑ k, (-Z k) * nuclearAttraction (C k) φ ψ := by
  have hsum : (fun x => nuclearPotential Z C x * (φ x * ψ x)) =
      fun x => ∑ k, (-Z k) * (coulomb x (C k) * (φ x * ψ x)) := by
    funext x
    unfold nuclearPotential
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, integral_finsetSum Finset.univ
    (fun k _ => (h k).const_mul (-Z k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (fun x => (-Z k) * (coulomb x (C k) * (φ x * ψ x))) =
      fun x => (-Z k) * (φ x * coulomb x (C k) * ψ x) from by funext x; ring,
    integral_const_mul]
  rfl

/-- Integrability and normalization data for a pair of orthonormal orbitals in the field of the
nuclei `(Z, C)`, sufficient for the first-quantized two-electron expectation value. -/
structure TwoElectronData (Z : κ → ℝ) (C : κ → ℝ³) (φ ψ : ℝ³ → ℝ) : Prop where
  /-- `φ` is differentiable. -/
  diff_φ : ∀ x, DifferentiableAt ℝ φ x
  /-- `ψ` is differentiable. -/
  diff_ψ : ∀ x, DifferentiableAt ℝ ψ x
  int_gradφ : Integrable (gradSq φ)
  int_gradψ : Integrable (gradSq ψ)
  int_gradφψ : Integrable (gradDot φ ψ)
  int_φφ : Integrable (fun x => φ x * φ x)
  int_ψψ : Integrable (fun x => ψ x * ψ x)
  int_φψ : Integrable (fun x => φ x * ψ x)
  int_Vφφ : ∀ k, Integrable (fun x => coulomb x (C k) * (φ x * φ x))
  int_Vψψ : ∀ k, Integrable (fun x => coulomb x (C k) * (ψ x * ψ x))
  int_Vφψ : ∀ k, Integrable (fun x => coulomb x (C k) * (φ x * ψ x))
  int_coulombA : Integrable (coulombA φ ψ) (volume.prod volume)
  int_coulombB : Integrable (coulombB φ ψ) (volume.prod volume)
  int_coulombC : Integrable (coulombC φ ψ) (volume.prod volume)
  norm_φ : ∫ x, φ x * φ x = 1
  norm_ψ : ∫ x, ψ x * ψ x = 1
  orth_φψ : ∫ x, φ x * ψ x = 0

/-- The first-quantized two-electron energy of a normalized Slater determinant of two orthonormal
orbitals, in terms of the core-Hamiltonian and electron-repulsion integrals. -/
theorem twoElectronEnergy_slater2 (Z : κ → ℝ) (C : κ → ℝ³) (φ ψ : ℝ³ → ℝ)
    (h : TwoElectronData Z C φ ψ) :
    twoElectronEnergy Z C (slater2 φ ψ)
      = coreHamiltonian Z C φ φ + coreHamiltonian Z C ψ ψ
        + (1 / 2) * (electronRepulsion φ φ ψ ψ + electronRepulsion ψ ψ φ φ)
        - electronRepulsion φ ψ ψ φ := by
  have hkin := twoElectronKinetic_slater2 φ ψ h.diff_φ h.diff_ψ h.int_gradφ h.int_gradψ
    h.int_gradφψ h.int_φφ h.int_ψψ h.int_φψ h.norm_φ h.norm_ψ h.orth_φψ
  have hpot := twoElectronPotential_slater2 Z C φ ψ
    (integrable_nuclearPotential_mul Z C φ φ h.int_Vφφ)
    (integrable_nuclearPotential_mul Z C ψ ψ h.int_Vψψ)
    (integrable_nuclearPotential_mul Z C φ ψ h.int_Vφψ)
    h.int_φφ h.int_ψψ h.int_φψ h.norm_φ h.norm_ψ h.orth_φψ
  have hcoul := twoElectronCoulomb_slater2 φ ψ h.int_coulombA h.int_coulombB h.int_coulombC
  have hVφφ := integral_nuclearPotential_mul Z C φ φ h.int_Vφφ
  have hVψψ := integral_nuclearPotential_mul Z C ψ ψ h.int_Vψψ
  rw [twoElectronEnergy, hkin, hpot, hcoul, hVφφ, hVψψ]
  unfold coreHamiltonian
  ring

/-- **The second-quantized Hamiltonian matches the first-quantized integral.** For an orthonormal
orbital pair `χ 0`, `χ 1`, the Fock-space matrix element of `hamiltonianMatrix` on the
two-electron determinant equals the first-quantized two-electron energy of the Slater
determinant. -/
theorem twoElectronEnergy_eq_hamiltonianMatrix (Z : κ → ℝ) (C : κ → ℝ³)
    (χ : Fin 2 → ℝ³ → ℝ) (h : TwoElectronData Z C (χ 0) (χ 1)) :
    twoElectronEnergy Z C (slater2 (χ 0) (χ 1))
      = hamiltonianMatrix (coreHamiltonianMatrix Z C χ) (eriTensor χ) {0, 1} {0, 1} := by
  have hg : ∀ p q r s : Fin 2, eriTensor χ p q r s = eriTensor χ q p s r := by
    intro p q r s
    simp only [eriTensor]
    rw [GTO.electronRepulsion_swap_12, GTO.electronRepulsion_swap_34]
  rw [twoElectronEnergy_slater2 Z C (χ 0) (χ 1) h,
    hamiltonianMatrix_pairFinTwo_symm (coreHamiltonianMatrix Z C χ) (eriTensor χ) hg]
  simp only [coreHamiltonianMatrix, eriTensor, Matrix.of_apply]
