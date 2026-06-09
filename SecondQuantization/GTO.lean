import SecondQuantization.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi

/-!

# Gaussian Type Orbitals

This file formalizes the Cartesian Gaussian Type Orbitals (GTO), which are the standard atomic
basis functions used in quantum chemistry. A primitive Cartesian GTO centered at `R ∈ ℝ³` with
exponent `α > 0` and angular momentum `(lx, ly, lz) : Fin 3 → ℕ` is the function

  φ(r) = (x - Rx)^lx · (y - Ry)^ly · (z - Rz)^lz · exp (-α · ‖r - R‖²)

A contracted GTO is a finite linear combination of primitive GTOs that share the same center and
angular momentum but have different exponents and coefficients.

## Definitions

* `primitiveGTO` — a primitive Cartesian Gaussian centered at `R` with exponent `α` and angular
  momentum `l`.
* `contractedGTO` — a contracted Gaussian: finite sum of primitives with shared center / angular
  momentum.
* `overlap` — the overlap integral `∫ φ(r) ψ(r) dr` between two GTOs.
* `nuclearAttraction` — the one-electron nuclear attraction integral `∫ φ(r) (1/‖r - C‖) ψ(r) dr`.
* `electronRepulsion` — the two-electron repulsion integral
  `∫∫ φ₁(r₁) φ₂(r₁) (1/‖r₁ - r₂‖) φ₃(r₂) φ₄(r₂) dr₁ dr₂`.
* `kinetic` — the kinetic energy integral `-½ ∫ φ(r) (∇² ψ)(r) dr`.

-/

namespace Fock

open Real MeasureTheory

/-- A primitive Cartesian Gaussian Type Orbital with center `R`, exponent `α` and
angular momentum quantum numbers `l : Fin 3 → ℕ`:
  `φ(r) = ∏ᵢ (rᵢ - Rᵢ)^lᵢ · exp (-α · ‖r - R‖²)`. -/
noncomputable def primitiveGTO (α : ℝ) (R : ℝ³) (l : Fin 3 → ℕ) : ℝ³ → ℝ :=
  fun r ↦ (∏ i : Fin 3, (r i - R i) ^ l i) * Real.exp (-α * ∑ i : Fin 3, (r i - R i) ^ 2)

/-- An s-type primitive GTO has zero angular momentum. -/
noncomputable abbrev primitiveGTO_s (α : ℝ) (R : ℝ³) : ℝ³ → ℝ :=
  primitiveGTO α R 0

/-- A contracted GTO: a finite linear combination of primitive GTOs sharing the same center `R`
and angular momentum `l`, parameterized by an index type `ι` with coefficients `c i` and exponents
`α i`. -/
noncomputable def contractedGTO {ι : Type} [Fintype ι]
    (c : ι → ℝ) (α : ι → ℝ) (R : ℝ³) (l : Fin 3 → ℕ) : ℝ³ → ℝ :=
  fun r ↦ ∑ i : ι, c i * primitiveGTO (α i) R l r

/-- The overlap integral between two basis functions:
  `S = ∫ φ(r) · ψ(r) dr` over `ℝ³`. -/
noncomputable def overlap (φ ψ : ℝ³ → ℝ) : ℝ :=
  ∫ r : ℝ³, φ r * ψ r

/-- The nuclear attraction integral for a nucleus at `C`:
  `V = ∫ φ(r) · (1 / ‖r - C‖) · ψ(r) dr` over `ℝ³`. -/
noncomputable def nuclearAttraction (C : ℝ³) (φ ψ : ℝ³ → ℝ) : ℝ :=
  ∫ r : ℝ³, φ r * (1 / ‖(r - C : ℝ³)‖) * ψ r

/-- The two-electron repulsion integral (electron-electron interaction):
  `(φ₁ φ₂ | φ₃ φ₄) = ∫∫ φ₁(r₁) · φ₂(r₁) · (1 / ‖r₁ - r₂‖) · φ₃(r₂) · φ₄(r₂) dr₁ dr₂`. -/
noncomputable def electronRepulsion (φ₁ φ₂ φ₃ φ₄ : ℝ³ → ℝ) : ℝ :=
  ∫ r₁ : ℝ³, ∫ r₂ : ℝ³,
    φ₁ r₁ * φ₂ r₁ * (1 / ‖(r₁ - r₂ : ℝ³)‖) * φ₃ r₂ * φ₄ r₂

/-- The kinetic energy integral:
  `T = -½ ∫ φ(r) · (Δ ψ)(r) dr` where `Δ` is the Laplacian on `ℝ³`. -/
noncomputable def kinetic (φ ψ : ℝ³ → ℝ) : ℝ :=
  -(1/2) * ∫ r : ℝ³, φ r *
    (∑ i : Fin 3, iteratedFDeriv ℝ 2 ψ r (fun _ ↦ Pi.single i 1))

/-- The one-electron core Hamiltonian matrix element for nuclei `{(Z_k, C_k) : k}`:
  `h = T + ∑ₖ -Zₖ · ⟨φ | 1/‖r - Cₖ‖ | ψ⟩`. -/
noncomputable def coreHamiltonian {ι : Type} [Fintype ι]
    (Z : ι → ℝ) (C : ι → ℝ³) (φ ψ : ℝ³ → ℝ) : ℝ :=
  kinetic φ ψ + ∑ k : ι, (- Z k) * nuclearAttraction (C k) φ ψ

/-! ## Explicit integral evaluations -/

/-- The overlap of two s-type primitive GTOs sharing the same center is
  `∫ exp(-α‖r-R‖²) · exp(-β‖r-R‖²) dr = (√(π / (α + β)))^3`. -/
theorem overlap_primitiveGTO_s_same_center (α β : ℝ) (R : ℝ³) :
    overlap (primitiveGTO_s α R) (primitiveGTO_s β R) =
      (Real.sqrt (π / (α + β))) ^ 3 := by
  -- Reduce to a 3D Gaussian integral over r ↦ r - R
  have hsimp : ∀ r : ℝ³,
      primitiveGTO_s α R r * primitiveGTO_s β R r =
        Real.exp (-(α + β) * ∑ i : Fin 3, (r i - R i) ^ 2) := by
    intro r
    simp only [primitiveGTO_s, primitiveGTO, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, one_mul]
    rw [← Real.exp_add]
    congr 1
    ring
  -- Translate r ↦ r + R so r - R becomes r
  have htrans :
      (∫ r : ℝ³, Real.exp (-(α + β) * ∑ i : Fin 3, (r i - R i) ^ 2)) =
        ∫ r : ℝ³, Real.exp (-(α + β) * ∑ i : Fin 3, (r i) ^ 2) := by
    have h := integral_sub_right_eq_self (μ := (volume : Measure ℝ³))
      (fun r : ℝ³ => Real.exp (-(α + β) * ∑ i : Fin 3, (r i) ^ 2)) R
    simp only at h
    rw [← h]
    simp only [Pi.sub_apply]
  -- Split exp of sum into product of exps; apply Fubini and 1D gaussian
  have hsplit : ∀ r : ℝ³,
      Real.exp (-(α + β) * ∑ i : Fin 3, (r i) ^ 2) =
        ∏ i : Fin 3, Real.exp (-(α + β) * (r i) ^ 2) := by
    intro r
    rw [Finset.mul_sum, ← Real.exp_sum]
  -- Stitch everything together
  change (∫ r : ℝ³, primitiveGTO_s α R r * primitiveGTO_s β R r) = _
  conv_lhs =>
    arg 2; intro r
    rw [hsimp r]
  rw [htrans]
  conv_lhs =>
    arg 2; intro r
    rw [hsplit r]
  rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => Real.exp (-(α + β) * x ^ 2)),
      integral_gaussian]
  simp [Fintype.card_fin]

/-- The overlap of an s-type primitive GTO with itself.
A special case of `overlap_primitiveGTO_s_same_center`. -/
theorem overlap_primitiveGTO_s_self {α : ℝ} (R : ℝ³) :
    overlap (primitiveGTO_s α R) (primitiveGTO_s α R) =
      (Real.sqrt (π / (2 * α))) ^ 3 := by
  rw [overlap_primitiveGTO_s_same_center]
  ring_nf

/-- The Gaussian product theorem: the product of two s-type primitive GTOs at different centers
can be rewritten as a single Gaussian centered at the weighted average `P = (αA + βB)/(α + β)`,
multiplied by a factor `exp(-αβ/(α+β) · ‖A-B‖²)`. -/
theorem gaussianProductTheorem {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (A B : ℝ³) :
    ∀ r : ℝ³,
      primitiveGTO_s α A r * primitiveGTO_s β B r =
        Real.exp (-α * β / (α + β) * ∑ i, (A i - B i) ^ 2) *
        Real.exp (-(α + β) * ∑ i, (r i - (α * A i + β * B i) / (α + β)) ^ 2) := by
  intro r
  simp only [primitiveGTO_s, primitiveGTO, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have hterm : ∀ i : Fin 3,
      -α * (r i - A i) ^ 2 - β * (r i - B i) ^ 2 =
        -α * β / (α + β) * (A i - B i) ^ 2 - (α + β) * (r i - (α * A i + β * B i) / (α + β)) ^ 2 := by
    intro i
    field_simp
    ring
  have eq1 : -α * ∑ i, (r i - A i) ^ 2 - β * ∑ i, (r i - B i) ^ 2 =
      (-α) * ∑ i, (r i - A i) ^ 2 + (-β) * ∑ i, (r i - B i) ^ 2 := by ring
  have eq2 : (-α) * ∑ i, (r i - A i) ^ 2 + (-β) * ∑ i, (r i - B i) ^ 2 =
      ∑ i, (-α * (r i - A i) ^ 2) + ∑ i, (-β * (r i - B i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
  have eq3 : ∑ i, (-α * (r i - A i) ^ 2) + ∑ i, (-β * (r i - B i) ^ 2) =
      ∑ i, (-α * (r i - A i) ^ 2 - β * (r i - B i) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have eq4 : ∑ i, (-α * (r i - A i) ^ 2 - β * (r i - B i) ^ 2) =
      ∑ i, (-α * β / (α + β) * (A i - B i) ^ 2 - (α + β) * (r i - (α * A i + β * B i) / (α + β)) ^ 2) := by
    apply Finset.sum_congr rfl
    intro i _
    exact hterm i
  have eq5 : ∑ i, (-α * β / (α + β) * (A i - B i) ^ 2 - (α + β) * (r i - (α * A i + β * B i) / (α + β)) ^ 2) =
      -α * β / (α + β) * ∑ i, (A i - B i) ^ 2 - (α + β) * ∑ i, (r i - (α * A i + β * B i) / (α + β)) ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  --rw [eq1, eq2, eq3, eq4, eq5]
  


/-- The overlap of two s-type primitive GTOs at different centers:
`S = (π/(α+β))^(3/2) · exp(-αβ/(α+β) · |A-B|²)`. -/
theorem overlap_primitiveGTO_s_diff_center {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (A B : ℝ³) :
    overlap (primitiveGTO_s α A) (primitiveGTO_s β B) =
      Real.exp (-α * β / (α + β) * ∑ i, (A i - B i) ^ 2) *
      (Real.sqrt (π / (α + β))) ^ 3 := by
  have hprod := gaussianProductTheorem hα hβ A B
  change ∫ r : ℝ³, primitiveGTO_s α A r * primitiveGTO_s β B r = _
  conv_lhs =>
    arg 2; intro r
    rw [hprod r]
  rw [integral_smul]
  have htrans :
      (∫ r : ℝ³, Real.exp (-(α + β) * ∑ i, (r i - (α * A i + β * B i) / (α + β)) ^ 2)) =
        ∫ r : ℝ³, Real.exp (-(α + β) * ∑ i, (r i) ^ 2) := by
    have h := integral_sub_right_eq_self (μ := (volume : Measure ℝ³))
      (fun r : ℝ³ => Real.exp (-(α + β) * ∑ i, (r i) ^ 2)) (fun i => (α * A i + β * B i) / (α + β))
    simp only at h
    rw [← h]
    simp only [Pi.sub_apply]
  rw [htrans]
  have hsplit : ∀ r : ℝ³,
      Real.exp (-(α + β) * ∑ i, (r i) ^ 2) =
        ∏ i : Fin 3, Real.exp (-(α + β) * (r i) ^ 2) := by
    intro r
    rw [Finset.mul_sum, ← Real.exp_sum]
  conv_lhs =>
    arg 2; intro r
    rw [hsplit r]
  rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => Real.exp (-(α + β) * x ^ 2)),
      integral_gaussian]
  simp [Fintype.card_fin]

/-- The overlap is linear in the left argument for contracted GTOs. -/
theorem overlap_contractedGTO_left {ι : Type} [Fintype ι]
    (c : ι → ℝ) (α : ι → ℝ) (R : ℝ³) (l : Fin 3 → ℕ) (ψ : ℝ³ → ℝ) :
    overlap (contractedGTO c α R l) ψ = ∑ i : ι, c i * overlap (primitiveGTO (α i) R l) ψ := by
  simp only [overlap, contractedGTO]
  have h1 : ∀ r : ℝ³,
      (∑ i : ι, c i * primitiveGTO (α i) R l r) * ψ r =
        ∑ i : ι, c i * (primitiveGTO (α i) R l r * ψ r) := by
    intro r
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  conv_lhs =>
    arg 2; intro r
    rw [h1 r]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul]
  · -- TODO: prove integrability of GTO products
    sorry

/-- The overlap is linear in the right argument for contracted GTOs. -/
theorem overlap_contractedGTO_right {ι : Type} [Fintype ι]
    (c : ι → ℝ) (α : ι → ℝ) (R : ℝ³) (l : Fin 3 → ℕ) (φ : ℝ³ → ℝ) :
    overlap φ (contractedGTO c α R l) = ∑ i : ι, c i * overlap φ (primitiveGTO (α i) R l) := by
  simp only [overlap, contractedGTO]
  have h1 : ∀ r : ℝ³,
      φ r * (∑ i : ι, c i * primitiveGTO (α i) R l r) =
        ∑ i : ι, c i * (φ r * primitiveGTO (α i) R l r) := by
    intro r
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  conv_lhs =>
    arg 2; intro r
    rw [h1 r]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul]
  · -- TODO: prove integrability of GTO products
    sorry

/-- A normalized s-type primitive GTO with exponent `α`. -/
noncomputable def normalizedPrimitiveGTO_s (α : ℝ) (R : ℝ³) : ℝ³ → ℝ :=
  fun r ↦ (2 * α / π) ^ (3 / 4 : ℝ) * primitiveGTO_s α R r

/-- The overlap of a normalized s-type primitive GTO with itself is 1. -/
theorem overlap_normalizedPrimitiveGTO_s_same_center {α : ℝ} (hα : 0 < α) (R : ℝ³) :
    overlap (normalizedPrimitiveGTO_s α R) (normalizedPrimitiveGTO_s α R) = 1 := by
  have hconst : ∀ r : ℝ³,
      normalizedPrimitiveGTO_s α R r * normalizedPrimitiveGTO_s α R r =
        ((2 * α / π) ^ (3 / 4 : ℝ)) ^ 2 * (primitiveGTO_s α R r * primitiveGTO_s α R r) := by
    intro r
    simp only [normalizedPrimitiveGTO_s]
    ring
  simp only [overlap]
  conv_lhs =>
    arg 2; intro r
    rw [hconst r]
  rw [integral_smul]
  have hself : (∫ r : ℝ³, primitiveGTO_s α R r * primitiveGTO_s α R r) = (Real.sqrt (π / (2 * α))) ^ 3 := by
    rw [← overlap]
    exact overlap_primitiveGTO_s_self R
  rw [hself]
  have h3 : ((2 * α / π) ^ (3 / 4 : ℝ)) ^ 2 = (2 * α / π) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul]
    norm_num
    all_goals positivity
  have h4 : (Real.sqrt (π / (2 * α))) ^ 3 = (π / (2 * α)) ^ (3 / 2 : ℝ) := by
    have h5 : (Real.sqrt (π / (2 * α))) ^ 3 = ((π / (2 * α)) ^ (1 / 2 : ℝ)) ^ 3 := by
      rw [Real.sqrt_eq_rpow]
    rw [h5]
    rw [← Real.rpow_natCast, ← Real.rpow_mul]
    norm_num
    all_goals positivity
  rw [h3, h4]
  have h5 : (2 * α / π : ℝ) ^ (3 / 2 : ℝ) * (π / (2 * α) : ℝ) ^ (3 / 2 : ℝ) = 1 := by
    have h6 : (π / (2 * α) : ℝ) ^ (3 / 2 : ℝ) = (2 * α / π : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [show (π / (2 * α) : ℝ) = (2 * α / π : ℝ) ⁻¹ by field_simp]
      rw [Real.inv_rpow]
      all_goals positivity
    rw [h6]
    rw [← Real.rpow_add]
    norm_num
    all_goals positivity
  exact h5

end Fock
