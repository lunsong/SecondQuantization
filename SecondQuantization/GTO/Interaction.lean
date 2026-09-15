import SecondQuantization.GTO.Nuclear
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Electron-repulsion integrals

This file derives the closed form of the s-type **electron-repulsion** (two-electron, ERI)
integral and its general-angular-momentum version, expressing both in terms of the Boys function
`boys0` defined in `Nuclear.lean`.

The ERI is two nested swaps of the Coulomb kernel's Gaussian representation against Gaussians,
with a second change of variables (section 1) handling the inner one. The s-type result is
section 2; the general-angular-momentum version (section 3) reduces to the two-electron Coulomb
moments `eriMomentν`.

## Main results

* `electronRepulsion_primitiveGTO_s` — closed form of the s-type two-electron repulsion integral.
* `electronRepulsion_primitiveGTO` — closed form for general angular momentum.
-/

namespace GTO

open Real MeasureTheory Set

set_option linter.style.longLine false

/-! ## 1. Change of variables for the ERI identity -/

/-- Variant of `hasDerivAt_u_div_sqrt_add_sq` with a weighted quadratic `q + p·x²`
(`q > 0`, `p ≥ 0`): `d/dx[x/√(q+p·x²)] = q/(q+p·x²)^(3/2)`. -/
private lemma hasDerivAt_u_div_sqrt_add_p_sq (q p u : ℝ) (hq : 0 < q) (hp : 0 ≤ p) :
    HasDerivAt (fun x : ℝ => x / Real.sqrt (q + p * x ^ 2))
      (q / (q + p * u ^ 2) ^ (3/2 : ℝ)) u := by
  have h_add_pos : 0 < q + p * u ^ 2 := by nlinarith
  have h_sqrt_ne : Real.sqrt (q + p * u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h_add_pos).ne'
  have h_ne : q + p * u ^ 2 ≠ 0 := h_add_pos.ne'
  have h_sq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
    have := (hasDerivAt_id u).mul (hasDerivAt_id u)
    simp [sq, two_mul] at this ⊢
    exact this
  have h_pu2 : HasDerivAt (fun x : ℝ => p * x ^ 2) (p * (2 * u)) u := h_sq.const_mul p
  have h_add_deriv : HasDerivAt (fun x : ℝ => q + p * x ^ 2) (p * (2 * u)) u := h_pu2.const_add q
  have h_denom_deriv : HasDerivAt (fun x : ℝ => Real.sqrt (q + p * x ^ 2))
      (p * u / Real.sqrt (q + p * u ^ 2)) u := by
    have h_sqrt_deriv : HasDerivAt Real.sqrt ((2 * Real.sqrt (q + p * u ^ 2))⁻¹) (q + p * u ^ 2) := by
      simpa [one_div] using hasDerivAt_sqrt (by nlinarith : q + p * u ^ 2 ≠ 0)
    have h_comp := HasDerivAt.comp u h_sqrt_deriv h_add_deriv
    convert h_comp <;> try rfl
    ring
  have h_div := HasDerivAt.div (hasDerivAt_id u) h_denom_deriv h_sqrt_ne
  refine h_div.congr_deriv ?_
  have h_sq_sqrt : Real.sqrt (q + p * u ^ 2) ^ 2 = q + p * u ^ 2 := Real.sq_sqrt (by nlinarith)
  have h_pow_eq : (q + p * u ^ 2) ^ (3/2 : ℝ) = Real.sqrt (q + p * u ^ 2) ^ 3 := by
    calc (q + p * u ^ 2) ^ (3/2 : ℝ)
        = (q + p * u ^ 2) ^ ((1/2 : ℝ) * (3 : ℝ)) := by norm_num
      _ = ((q + p * u ^ 2) ^ (1/2 : ℝ)) ^ (3 : ℝ) := by
        rw [rpow_mul (by nlinarith : 0 ≤ q + p * u ^ 2) (1/2 : ℝ) (3 : ℝ)]
      _ = (Real.sqrt (q + p * u ^ 2)) ^ (3 : ℝ) := by rw [Real.sqrt_eq_rpow]
      _ = (Real.sqrt (q + p * u ^ 2)) ^ 3 := by norm_num
  simp only [Function.id_def]
  rw [h_pow_eq]
  field_simp [h_sqrt_ne, h_ne]
  rw [h_sq_sqrt]
  ring

/-- Change of variables `v = u·√((p+q)/(q+p·u²))` on `[0,1]`, used by the ERI identity
`integral_double_exp_coulomb`. Maps `[0,1]` onto `[0,1]` with `φ 0 = 0`, `φ 1 = 1`;
the Jacobian `φ'` cancels the prefactor exactly. -/
private lemma integral_Icc_gaussian_to_boys0 (p q S : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (∫ u in (0:ℝ)..1, ((Real.sqrt (π / (q + p * u ^ 2))) ^ 3) *
      Real.exp (-(p * q * u ^ 2) / (q + p * u ^ 2) * S)) =
    ((Real.sqrt π) ^ 3 / (q * Real.sqrt (p + q))) * boys0 (p * q / (p + q) * S) := by
  set φ : ℝ → ℝ := fun u => Real.sqrt (p + q) * (u / Real.sqrt (q + p * u ^ 2)) with hφ
  set φ' : ℝ → ℝ := fun u => Real.sqrt (p + q) * q / (Real.sqrt (q + p * u ^ 2)) ^ 3 with hφ'
  set ρ : ℝ := p * q / (p + q) with hρ
  set C : ℝ := (Real.sqrt π) ^ 3 / (q * Real.sqrt (p + q)) with hC
  set g : ℝ → ℝ := fun v => C * Real.exp (-(ρ * S) * v ^ 2) with hg
  have hpq_pos : 0 < p + q := by linarith
  have h_pow3 (u : ℝ) : (q + p * u ^ 2) ^ (3/2 : ℝ) = (Real.sqrt (q + p * u ^ 2)) ^ 3 := by
    have hpos : 0 ≤ q + p * u ^ 2 := by nlinarith
    calc (q + p * u ^ 2) ^ (3/2 : ℝ)
        = (q + p * u ^ 2) ^ ((1/2 : ℝ) * (3 : ℝ)) := by norm_num
      _ = ((q + p * u ^ 2) ^ (1/2 : ℝ)) ^ (3 : ℝ) := by
        rw [rpow_mul hpos (1/2 : ℝ) (3 : ℝ)]
      _ = (Real.sqrt (q + p * u ^ 2)) ^ (3 : ℝ) := by rw [Real.sqrt_eq_rpow]
      _ = (Real.sqrt (q + p * u ^ 2)) ^ 3 := by norm_num
  have hφ_deriv (u : ℝ) : HasDerivAt φ (φ' u) u := by
    dsimp [φ]
    have hu := hasDerivAt_u_div_sqrt_add_p_sq q p u hq hp.le
    convert HasDerivAt.const_mul (Real.sqrt (p + q)) hu <;> try rfl
    dsimp [φ']; rw [h_pow3 u]; ring
  have hφ'_cont : ContinuousOn φ' (Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    dsimp [φ']
    have h_denom : ContinuousOn (fun u : ℝ => (Real.sqrt (q + p * u ^ 2)) ^ 3) (Icc 0 1) := by fun_prop
    have h_pos : ∀ u ∈ Icc (0:ℝ) 1, (Real.sqrt (q + p * u ^ 2)) ^ 3 ≠ 0 := by
      intro u _; positivity
    exact ContinuousOn.div continuousOn_const h_denom h_pos
  have hφ_0 : φ 0 = 0 := by dsimp [φ]; ring
  have hφ_1 : φ 1 = 1 := by
    dsimp [φ]
    have h1 : q + p * 1 ^ 2 = p + q := by rw [pow_two]; ring
    rw [h1]; field_simp [(Real.sqrt_pos.mpr hpq_pos).ne']
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have h_eq (u : ℝ) :
      ((Real.sqrt (π / (q + p * u ^ 2))) ^ 3) *
        Real.exp (-(p * q * u ^ 2) / (q + p * u ^ 2) * S) =
      g (φ u) * φ' u := by
    have hpos : 0 ≤ q + p * u ^ 2 := by nlinarith
    have h_φ_sq : (φ u) ^ 2 = (p + q) * u ^ 2 / (q + p * u ^ 2) := by
      dsimp [φ]
      have h1 : (Real.sqrt (p + q)) ^ 2 = p + q := Real.sq_sqrt (by linarith)
      have h2 : (Real.sqrt (q + p * u ^ 2)) ^ 2 = q + p * u ^ 2 := Real.sq_sqrt hpos
      rw [show (Real.sqrt (p + q) * (u / Real.sqrt (q + p * u ^ 2))) ^ 2 =
          (Real.sqrt (p + q)) ^ 2 * (u / Real.sqrt (q + p * u ^ 2)) ^ 2 from by ring,
        h1,
        show (u / Real.sqrt (q + p * u ^ 2)) ^ 2 = u ^ 2 / (Real.sqrt (q + p * u ^ 2)) ^ 2
          from by ring,
        h2]
      field_simp
    have h_sqrt_pi_cube : (Real.sqrt (π / (q + p * u ^ 2))) ^ 3 =
        ((Real.sqrt π) ^ 3) / ((Real.sqrt (q + p * u ^ 2)) ^ 3) := by
      rw [Real.sqrt_div (by positivity : 0 ≤ π) _]; ring
    have h_exp : -(p * q * u ^ 2) / (q + p * u ^ 2) * S = -(ρ * S) * (φ u) ^ 2 := by
      rw [hρ, h_φ_sq]; field_simp
    rw [h_sqrt_pi_cube, h_exp, hg, hC, hρ, hφ, hφ']
    field_simp
  calc (∫ u in (0:ℝ)..1, ((Real.sqrt (π / (q + p * u ^ 2))) ^ 3) *
      Real.exp (-(p * q * u ^ 2) / (q + p * u ^ 2) * S))
      = (∫ u in (0:ℝ)..1, g (φ u) * φ' u) := by
        exact intervalIntegral.integral_congr (fun u _ => h_eq u)
    _ = (∫ u in φ 0..φ 1, g u) := by
      exact intervalIntegral.integral_comp_mul_deriv
        (fun u _ => hφ_deriv u) hφ'_cont hg_cont
    _ = (∫ u in (0:ℝ)..1, g u) := by rw [hφ_0, hφ_1]
    _ = C * (∫ u in (0:ℝ)..1, Real.exp (-(ρ * S) * u ^ 2)) := by
      rw [hg, intervalIntegral.integral_const_mul]
    _ = C * boys0 (ρ * S) := rfl
    _ = ((Real.sqrt π) ^ 3 / (q * Real.sqrt (p + q))) * boys0 (p * q / (p + q) * S) := by
      rw [hC, hρ]

/-- Variant of `integral_exp_combined_3d` taking the second Gaussian's coefficient `c`
directly (with `0 ≤ c`) instead of `t ^ 2`, avoiding `√` plumbing. -/
private lemma integral_exp_combined_3d_nonneg (γ c : ℝ) (hγ : 0 < γ) (hc : 0 ≤ c) (A : ℝ³) :
    (∫ r : ℝ³, Real.exp (-γ * ∑ i, (r i) ^ 2 - c * ∑ i, (r i - A i) ^ 2)) =
    (Real.sqrt (π / (γ + c))) ^ 3 *
      Real.exp (-(γ * c) / (γ + c) * ∑ i : Fin 3, (A i) ^ 2) := by
  set t := Real.sqrt c with ht
  have htc : t ^ 2 = c := by rw [ht, Real.sq_sqrt hc]
  have h_eq : (fun r : ℝ³ => Real.exp (-γ * ∑ i, (r i) ^ 2 - c * ∑ i, (r i - A i) ^ 2)) =
              (fun r : ℝ³ => Real.exp (-γ * ∑ i, (r i) ^ 2 - t ^ 2 * ∑ i, (r i - A i) ^ 2)) := by
    funext r; rw [htc]
  rw [h_eq, integral_exp_combined_3d γ t hγ A, htc]

/-! ## 2. Electron repulsion integral -/

/-- Closed form of the s-type two-electron repulsion integral (ERI). For positive exponents,
  `(φ₁ φ₂ | φ₃ φ₄) = (2 π^(5/2)) / (p · q · √(p+q)) · K₁ · K₂ · boys0(pq/(p+q) · ‖P-Q‖²)`,
where `p = α₁+α₂`, `q = α₃+α₄` are the pair exponents, `P = (α₁R₁+α₂R₂)/p`,
`Q = (α₃R₃+α₄R₄)/q` the pair product centers, and `K₁`, `K₂` the product-theorem prefactors.
The inner `r₂` integral is a nuclear-attraction-type integral yielding `boys0(q·‖r₁-Q‖²)`; the
outer `r₁` integral is then a second Coulomb–Gaussian identity (via the change of variables of
section 1) yielding `boys0(pq/(p+q)·‖P-Q‖²)`. -/
theorem electronRepulsion_primitiveGTO_s
    (α₁ α₂ α₃ α₄ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    (R₁ R₂ R₃ R₄ : ℝ³) :
    electronRepulsion (primitiveGTO_s α₁ R₁) (primitiveGTO_s α₂ R₂)
        (primitiveGTO_s α₃ R₃) (primitiveGTO_s α₄ R₄) =
      (2 * π ^ (5/2 : ℝ)) /
        ((α₁ + α₂) * (α₃ + α₄) * Real.sqrt ((α₁ + α₂) + (α₃ + α₄))) *
        Real.exp (-(α₁ * α₂) / (α₁ + α₂) * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) *
        Real.exp (-(α₃ * α₄) / (α₃ + α₄) * ∑ i : Fin 3, (R₃ i - R₄ i) ^ 2) *
        boys0 ((α₁ + α₂) * (α₃ + α₄) / ((α₁ + α₂) + (α₃ + α₄)) *
          ∑ i : Fin 3, (((α₁ * R₁ i + α₂ * R₂ i) / (α₁ + α₂)) -
            ((α₃ * R₃ i + α₄ * R₄ i) / (α₃ + α₄))) ^ 2) := by
  -- Abbreviations
  set p : ℝ := α₁ + α₂ with hp
  set q : ℝ := α₃ + α₄ with hq
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hpq_pos : 0 < p + q := by linarith
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hq_ne : q ≠ 0 := hq_pos.ne'
  set P : ℝ³ := fun i => (α₁ * R₁ i + α₂ * R₂ i) / p with hP
  set Q : ℝ³ := fun i => (α₃ * R₃ i + α₄ * R₄ i) / q with hQ
  set K₁ : ℝ := Real.exp (-(α₁ * α₂) / p * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) with hK1
  set K₂ : ℝ := Real.exp (-(α₃ * α₄) / q * ∑ i : Fin 3, (R₃ i - R₄ i) ^ 2) with hK2
  -- Step 1: combine the two products of s-type GTOs (mirror nuclearAttraction `h_prod`).
  have hsq12 : ∀ x a b : ℝ, -α₁ * (x - a) ^ 2 + -α₂ * (x - b) ^ 2 =
      -(α₁ * α₂) / (α₁ + α₂) * (a - b) ^ 2 + -(α₁ + α₂) * (x - (α₁ * a + α₂ * b) / (α₁ + α₂)) ^ 2 := by
    intro x a b; field_simp [hp_ne]; ring
  have hsq34 : ∀ x a b : ℝ, -α₃ * (x - a) ^ 2 + -α₄ * (x - b) ^ 2 =
      -(α₃ * α₄) / (α₃ + α₄) * (a - b) ^ 2 + -(α₃ + α₄) * (x - (α₃ * a + α₄ * b) / (α₃ + α₄)) ^ 2 := by
    intro x a b; field_simp [hq_ne]; ring
  have h_prod12 (r : ℝ³) :
      primitiveGTO_s α₁ R₁ r * primitiveGTO_s α₂ R₂ r =
        K₁ * Real.exp (-p * ∑ i : Fin 3, (r i - P i) ^ 2) := by
    dsimp [K₁, P, p]
    simp only [primitiveGTO_s, primitiveGTO, Pi.zero_apply, pow_zero, Finset.prod_const_one,
      one_mul]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    calc
      -α₁ * ∑ i : Fin 3, (r i - R₁ i) ^ 2 + -α₂ * ∑ i : Fin 3, (r i - R₂ i) ^ 2
          = ∑ i : Fin 3, (-α₁ * (r i - R₁ i) ^ 2 + -α₂ * (r i - R₂ i) ^ 2) := by
        simp [Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ i : Fin 3,
            (-(α₁ * α₂) / (α₁ + α₂) * (R₁ i - R₂ i) ^ 2 +
              -(α₁ + α₂) * (r i - P i) ^ 2) := by
        refine Finset.sum_congr rfl (fun i _ => ?_); dsimp [P]; rw [hsq12 (r i) (R₁ i) (R₂ i)]
      _ = (-(α₁ * α₂) / (α₁ + α₂) * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) +
            (-(α₁ + α₂) * ∑ i : Fin 3, (r i - P i) ^ 2) := by
        simp [Finset.mul_sum, Finset.sum_add_distrib]
  have h_prod34 (r : ℝ³) :
      primitiveGTO_s α₃ R₃ r * primitiveGTO_s α₄ R₄ r =
        K₂ * Real.exp (-q * ∑ i : Fin 3, (r i - Q i) ^ 2) := by
    dsimp [K₂, Q, q]
    simp only [primitiveGTO_s, primitiveGTO, Pi.zero_apply, pow_zero, Finset.prod_const_one,
      one_mul]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    calc
      -α₃ * ∑ i : Fin 3, (r i - R₃ i) ^ 2 + -α₄ * ∑ i : Fin 3, (r i - R₄ i) ^ 2
          = ∑ i : Fin 3, (-α₃ * (r i - R₃ i) ^ 2 + -α₄ * (r i - R₄ i) ^ 2) := by
        simp [Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ i : Fin 3,
            (-(α₃ * α₄) / (α₃ + α₄) * (R₃ i - R₄ i) ^ 2 +
              -(α₃ + α₄) * (r i - Q i) ^ 2) := by
        refine Finset.sum_congr rfl (fun i _ => ?_); dsimp [Q]; rw [hsq34 (r i) (R₃ i) (R₄ i)]
      _ = (-(α₃ * α₄) / (α₃ + α₄) * ∑ i : Fin 3, (R₃ i - R₄ i) ^ 2) +
            (-(α₃ + α₄) * ∑ i : Fin 3, (r i - Q i) ^ 2) := by
        simp [Finset.mul_sum, Finset.sum_add_distrib]
  -- Coulomb symmetry: coulomb x y = coulomb y x.
  have h_coulomb_sym (x y : ℝ³) : coulomb x y = coulomb y x := by
    show 1 / Real.sqrt (∑ i, (x i - y i) ^ 2) = 1 / Real.sqrt (∑ i, (y i - x i) ^ 2)
    refine congr_arg (fun t => 1 / Real.sqrt t) ?_
    refine Finset.sum_congr rfl (fun i _ => ?_); ring
  -- Coulomb translation invariance: coulomb (x - a) (y - a) = coulomb x y.
  have h_coulomb_trans (a x y : ℝ³) : coulomb (x - a) (y - a) = coulomb x y := by
    show 1 / Real.sqrt (∑ i, ((x - a) i - (y - a) i) ^ 2) = 1 / Real.sqrt (∑ i, (x i - y i) ^ 2)
    refine congr_arg (fun t => 1 / Real.sqrt t) ?_
    refine Finset.sum_congr rfl (fun i _ => ?_); simp [Pi.sub_apply]
  -- Step 2: compute the inner r₂ integral, pointwise in r₁.
  have h_inner_r2 (r₁ : ℝ³) :
      (∫ r₂ : ℝ³, coulomb r₁ r₂ * primitiveGTO_s α₃ R₃ r₂ * primitiveGTO_s α₄ R₄ r₂) =
        K₂ * ((2 * π / q) * boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2)) := by
    have h_reassoc :
        (fun r₂ : ℝ³ => coulomb r₁ r₂ * primitiveGTO_s α₃ R₃ r₂ * primitiveGTO_s α₄ R₄ r₂) =
          (fun r₂ : ℝ³ => K₂ * (coulomb r₁ r₂ * Real.exp (-q * ∑ i : Fin 3, (r₂ i - Q i) ^ 2))) := by
      funext r₂
      calc coulomb r₁ r₂ * primitiveGTO_s α₃ R₃ r₂ * primitiveGTO_s α₄ R₄ r₂
          = coulomb r₁ r₂ * (primitiveGTO_s α₃ R₃ r₂ * primitiveGTO_s α₄ R₄ r₂) := by ring
        _ = K₂ * (coulomb r₁ r₂ * Real.exp (-q * ∑ i : Fin 3, (r₂ i - Q i) ^ 2)) := by
          rw [h_prod34 r₂]; ring
    rw [h_reassoc, integral_const_mul]
    have h_coul_trans_shift : ∀ r₂, coulomb r₁ r₂ = coulomb (r₁ - Q) (r₂ - Q) :=
      fun r₂ => (h_coulomb_trans Q r₁ r₂).symm
    have h_inner :
        (∫ r₂ : ℝ³, coulomb r₁ r₂ * Real.exp (-q * ∑ i : Fin 3, (r₂ i - Q i) ^ 2)) =
          (2 * π / q) * boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) := by
      -- Translate coulomb r₁ r₂ to coulomb (r₁-Q)(r₂-Q), shift r₂ by Q.
      have h_step1 : (∫ r₂ : ℝ³, coulomb r₁ r₂ * Real.exp (-q * ∑ i : Fin 3, (r₂ i - Q i) ^ 2)) =
          (∫ r₂ : ℝ³, coulomb (r₁ - Q) (r₂ - Q) * Real.exp (-q * ∑ i : Fin 3, (r₂ i - Q i) ^ 2)) := by
        refine integral_congr_ae ?_; filter_upwards with r₂; rw [h_coul_trans_shift r₂]
      rw [h_step1]
      -- Shift the integration variable r₂ by Q via integral_sub_right_eq_self.
      have h_trans : (∫ r₂ : ℝ³, coulomb (r₁ - Q) (r₂ - Q) * Real.exp (-q * ∑ i : Fin 3, (r₂ i - Q i) ^ 2)) =
          (∫ r₂ : ℝ³, coulomb (r₁ - Q) r₂ * Real.exp (-q * ∑ i : Fin 3, (r₂ i) ^ 2)) := by
        have h_eq := integral_sub_right_eq_self (μ := (volume : Measure ℝ³))
          (fun r : ℝ³ => coulomb (r₁ - Q) r * Real.exp (-q * ∑ i : Fin 3, (r i) ^ 2)) Q
        rw [← h_eq]
        refine integral_congr_ae ?_
        filter_upwards with r₂
        simp only [Pi.sub_apply]
      rw [h_trans]
      -- Swap coulomb args (symmetry) and apply the Coulomb-Gaussian lemma.
      rw [show (∫ r₂ : ℝ³, coulomb (r₁ - Q) r₂ * Real.exp (-q * ∑ i : Fin 3, (r₂ i) ^ 2)) =
            (∫ r₂ : ℝ³, Real.exp (-q * ∑ i : Fin 3, (r₂ i) ^ 2) * coulomb r₂ (r₁ - Q)) by
        refine integral_congr_ae ?_; filter_upwards with r₂
        rw [h_coulomb_sym (r₁ - Q) r₂]; ring]
      rw [integral_exp_neg_mul_sq_coulomb q hq_pos (r₁ - Q)]
      simp only [Pi.sub_apply]
    rw [h_inner]
  -- Step 3: rewrite the outer r₁ integral using h_inner_r2, pull out constants.
  unfold electronRepulsion
  have h_reassoc_outer :
      (fun r₁ : ℝ³ => ∫ r₂ : ℝ³,
        primitiveGTO_s α₁ R₁ r₁ * primitiveGTO_s α₂ R₂ r₁ * coulomb r₁ r₂ *
          primitiveGTO_s α₃ R₃ r₂ * primitiveGTO_s α₄ R₄ r₂) =
      (fun r₁ : ℝ³ => primitiveGTO_s α₁ R₁ r₁ * primitiveGTO_s α₂ R₂ r₁ *
        (∫ r₂ : ℝ³, coulomb r₁ r₂ * primitiveGTO_s α₃ R₃ r₂ * primitiveGTO_s α₄ R₄ r₂)) := by
    funext r₁
    rw [show (∫ r₂ : ℝ³,
          primitiveGTO_s α₁ R₁ r₁ * primitiveGTO_s α₂ R₂ r₁ * coulomb r₁ r₂ *
            primitiveGTO_s α₃ R₃ r₂ * primitiveGTO_s α₄ R₄ r₂) =
        (∫ r₂ : ℝ³, (primitiveGTO_s α₁ R₁ r₁ * primitiveGTO_s α₂ R₂ r₁) *
          (coulomb r₁ r₂ * primitiveGTO_s α₃ R₃ r₂ * primitiveGTO_s α₄ R₄ r₂)) by
      refine integral_congr_ae ?_; filter_upwards with r₂; ring,
      integral_const_mul]
  rw [h_reassoc_outer]
  rw [show (∫ r₁ : ℝ³, primitiveGTO_s α₁ R₁ r₁ * primitiveGTO_s α₂ R₂ r₁ *
        (∫ r₂ : ℝ³, coulomb r₁ r₂ * primitiveGTO_s α₃ R₃ r₂ * primitiveGTO_s α₄ R₄ r₂)) =
      (∫ r₁ : ℝ³, primitiveGTO_s α₁ R₁ r₁ * primitiveGTO_s α₂ R₂ r₁ *
        (K₂ * ((2 * π / q) * boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2)))) by
    refine integral_congr_ae ?_; filter_upwards with r₁; rw [h_inner_r2 r₁]]
  rw [show (∫ r₁ : ℝ³, primitiveGTO_s α₁ R₁ r₁ * primitiveGTO_s α₂ R₂ r₁ *
        (K₂ * ((2 * π / q) * boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2)))) =
      (∫ r₁ : ℝ³, (K₁ * Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2)) *
        (K₂ * ((2 * π / q) * boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2)))) by
    refine integral_congr_ae ?_; filter_upwards with r₁; rw [h_prod12 r₁]]
  -- Pull K₁ * K₂ * (2π/q) out of the integral.
  rw [show (∫ r₁ : ℝ³, (K₁ * Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2)) *
        (K₂ * ((2 * π / q) * boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2)))) =
      K₁ * (K₂ * ((2 * π / q) *
        (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2)))) by
    rw [show (∫ r₁ : ℝ³, (K₁ * Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2)) *
          (K₂ * ((2 * π / q) * boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2)))) =
        (∫ r₁ : ℝ³, K₁ * (K₂ * ((2 * π / q) *
          (Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
            boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))))) by
        refine integral_congr_ae ?_; filter_upwards with r₁; ring,
      integral_const_mul, integral_const_mul, integral_const_mul]]
  -- Step 4: Fubini swap ℝ³ × [0,1]. Expand boys0 as an interval integral and swap.
  have h_SPQ : ∑ i : Fin 3, ((P - Q) i) ^ 2 = ∑ i : Fin 3, ((Q - P) i) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_); simp [Pi.sub_apply]; ring
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have h_swap :
      (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
        boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2)) =
      (∫ u in (0:ℝ)..1, (∫ r₁ : ℝ³,
        Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2 -
          (q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) := by
    -- boys0 t = ∫ u in 0..1, exp(-t u²)  (definitional)
    have h_boys0_rw : ∀ r₁ : ℝ³,
        boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) =
          ∫ u in (0:ℝ)..1, Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2) := by
      intro r₁; rfl
    -- (1) replace boys0 by the interval integral
    rw [show (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2)) =
        (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          (∫ u in (0:ℝ)..1, Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2))) by
      refine integral_congr_ae ?_; filter_upwards with r₁; rw [h_boys0_rw r₁]]
    -- (2) interval integral ↔ set integral over Ioc 0 1
    rw [show (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          (∫ u in (0:ℝ)..1, Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2))) =
        (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          (∫ u in Ioc (0:ℝ) 1, Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2))) by
      refine integral_congr_ae ?_; filter_upwards with r₁
      rw [← intervalIntegral.integral_of_le h01]]
    -- (3) set integral ↔ whole-space indicator; pull exp(-pΣ) inside the u-integral.
    rw [show (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          (∫ u in Ioc (0:ℝ) 1, Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2))) =
        (∫ r₁ : ℝ³, ∫ u : ℝ, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          ((Ioc (0:ℝ) 1).indicator
            (fun u => Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2)) u)) by
      refine integral_congr_ae ?_; filter_upwards with r₁
      rw [← integral_indicator measurableSet_Ioc, ← integral_const_mul]]
    -- (4) integrability of the joint function, then Fubini.
    set F : ℝ³ × ℝ → ℝ := fun p_ => Real.exp (-p * ∑ i : Fin 3, (p_.1 i - P i) ^ 2) *
        ((Ioc (0:ℝ) 1).indicator
          (fun u => Real.exp (-(q * ∑ i : Fin 3, (p_.1 i - Q i) ^ 2) * u ^ 2)) p_.2) with hFdef
    have hF_int : Integrable F (volume.prod volume) := by
      set G : ℝ³ × ℝ → ℝ := fun p_ =>
        Real.exp (-p * ∑ i : Fin 3, (p_.1 i - P i) ^ 2) *
          ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) p_.2) with hGdef
      have hF_le_G : ∀ x, ‖F x‖ ≤ G x := by
        intro x
        have hFn : 0 ≤ F x := by
          simp only [F]
          by_cases hu : x.2 ∈ Ioc (0:ℝ) 1
          · rw [Set.indicator_of_mem hu]; positivity
          · rw [Set.indicator_of_notMem hu]; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hFn]
        simp only [F, G]
        by_cases hu : x.2 ∈ Ioc (0:ℝ) 1
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          have h_qu_nn : 0 ≤ q * ∑ i, (x.1 i - Q i) ^ 2 := by
            refine mul_nonneg hq_pos.le ?_
            exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          have h_prod_nn : 0 ≤ (q * ∑ i, (x.1 i - Q i) ^ 2) * x.2 ^ 2 :=
            mul_nonneg h_qu_nn (sq_nonneg _)
          have h_le1 : Real.exp (-((q * ∑ i, (x.1 i - Q i) ^ 2)) * x.2 ^ 2) ≤ 1 := by
            exact Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
          linarith
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
      have hG_int : Integrable G (volume.prod volume) := by
        have hG_eq : G = fun p_ =>
            (fun r : ℝ³ => Real.exp (-p * ∑ i : Fin 3, (r i - P i) ^ 2)) p_.1 *
            ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) p_.2) := by rfl
        rw [hG_eq]
        have h_int_r : Integrable (fun r : ℝ³ => Real.exp (-p * ∑ i : Fin 3, (r i - P i) ^ 2))
            volume := by
          have h_each : Integrable (fun x : ℝ => Real.exp (-p * x ^ 2)) volume :=
            integrable_exp_neg_mul_sq hp_pos
          have h_prod_centered : Integrable
              (fun r : ℝ³ => ∏ i, Real.exp (-p * (r i - P i) ^ 2)) volume := by
            have h_base : Integrable (fun r : ℝ³ => ∏ i, Real.exp (-p * (r i) ^ 2)) volume :=
              Integrable.fintype_prod (μ := fun _ => volume) (fun _ => h_each)
            have h_eq : (fun r : ℝ³ => ∏ i, Real.exp (-p * (r i - P i) ^ 2)) =
                fun r : ℝ³ => ∏ i, Real.exp (-p * ((r - P) i) ^ 2) := by
              funext r; simp only [Pi.sub_apply]
            rw [h_eq]; exact h_base.comp_sub_right P
          convert h_prod_centered using 1
          funext r; rw [Finset.mul_sum, ← Real.exp_sum]
        have h_int_u : Integrable ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ))) volume := by
          have h_finite : volume (Ioc (0:ℝ) 1) < ⊤ := by
            rw [Real.volume_Ioc]; simp
          clear * -
          rw [integrable_indicator_iff] <;> simp
        --exact ⟨h_int_r, h_int_u⟩
        --clear * - h_int_r h_int_u
        --rw [integrable_prod]
        exact h_int_r.mul_prod h_int_u
      refine hG_int.mono' ?_ ?_
      · have hF_meas : Measurable F := by
          refine Measurable.mul ?_ ?_
          · fun_prop
          · refine Measurable.indicator ?_ (measurable_snd measurableSet_Ioc)
            fun_prop
        exact hF_meas.aestronglyMeasurable
      · exact Filter.Eventually.of_forall hF_le_G
    have hF_eq : (Function.uncurry fun (r₁ : ℝ³) (u : ℝ) =>
        Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          ((Ioc (0:ℝ) 1).indicator
            (fun u => Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2)) u)) = F := by
      ext ⟨r₁, u⟩; rfl
    rw [show (∫ r₁ : ℝ³, ∫ u : ℝ, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          ((Ioc (0:ℝ) 1).indicator
            (fun u => Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2)) u)) =
        (∫ r₁ : ℝ³, ∫ u : ℝ, F (r₁, u)) by rfl, integral_integral_swap hF_int]
    -- (5) split off the indicator; combine the two exponentials.
    rw [show (∫ u : ℝ, ∫ r₁ : ℝ³, F (r₁, u)) =
        (∫ u : ℝ, ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
          (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
            Real.exp (-(q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) by
      refine integral_congr_ae ?_; filter_upwards with u
      have h_ind (r₁ : ℝ³) : ((Ioc (0:ℝ) 1).indicator
            (fun u => Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2)) u) =
          ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
            Real.exp (-(q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) := by
        by_cases hu : u ∈ Ioc (0:ℝ) 1
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, one_mul]; congr 1; ring
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]; ring
      calc (∫ r₁ : ℝ³, F (r₁, u))
          = (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
              ((Ioc (0:ℝ) 1).indicator
                (fun u => Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2)) u)) := rfl
        _ = (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
              (((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
                Real.exp (-(q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) := by
          refine integral_congr_ae ?_; filter_upwards with r₁; rw [h_ind r₁]
        _ = ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
              (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
                Real.exp (-(q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2)) := by
          rw [show (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
                (((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
                  Real.exp (-(q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) =
              (∫ r₁ : ℝ³, ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
                (Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
                  Real.exp (-(q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) by
              refine integral_congr_ae ?_; filter_upwards with r₁; ring,
            integral_const_mul]]
    -- (6) combine the two exps into one.
    rw [show (∫ u : ℝ, ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
          (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
            Real.exp (-(q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) =
        (∫ u : ℝ, ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
          (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2 -
            (q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) by
      refine integral_congr_ae ?_; filter_upwards with u
      refine congr_arg _ ?_
      refine integral_congr_ae ?_; filter_upwards with r₁
      rw [← Real.exp_add]; ring_nf]
    -- (7) collapse the indicator back to a set integral over Ioc 0 1, then to an interval integral.
    rw [show (∫ u : ℝ, ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
          (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2 -
            (q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) =
        (∫ u in Ioc (0:ℝ) 1, (∫ r₁ : ℝ³,
          Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2 - (q * u ^ 2) * ∑ i : Fin 3,
            (r₁ i - Q i) ^ 2))) by
      rw [show (∫ u : ℝ, ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
            (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2 -
              (q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) =
          (∫ u : ℝ, (Ioc (0:ℝ) 1).indicator
            (fun u => ∫ r₁ : ℝ³,
              Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2 - (q * u ^ 2) * ∑ i : Fin 3,
                (r₁ i - Q i) ^ 2)) u) by
        refine integral_congr_ae ?_; filter_upwards with u
        by_cases hu : u ∈ Ioc (0:ℝ) 1 <;> simp [Set.indicator, hu],
        ← integral_indicator measurableSet_Ioc]]
    rw [intervalIntegral.integral_of_le h01]
  rw [h_swap]
  -- Step 5: shift r₁ by P, apply helper with γ=p, c=q*u², A=Q-P.
  have h_c_nn (u : ℝ) : 0 ≤ q * u ^ 2 := by
    refine mul_nonneg hq_pos.le ?_; exact sq_nonneg _
  rw [show (∫ u in (0:ℝ)..1, (∫ r₁ : ℝ³,
        Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2 -
          (q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) =
      (∫ u in (0:ℝ)..1, (∫ r₁ : ℝ³,
        Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2 -
          (q * u ^ 2) * ∑ i : Fin 3, (r₁ i - (Q - P) i) ^ 2))) by
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    have h_trans := integral_sub_right_eq_self (μ := (volume : Measure ℝ³))
      (fun r₁ : ℝ³ => Real.exp (-p * ∑ i, (r₁ i) ^ 2 -
        (q * u ^ 2) * ∑ i, (r₁ i - (Q - P) i) ^ 2)) P
    rw [← h_trans]
    refine integral_congr_ae ?_
    filter_upwards with r₁
    simp [Pi.sub_apply]]
  -- Apply the helper: γ=p, c=q*u², A=Q-P.
  have h_inner (u : ℝ) : (∫ r₁ : ℝ³,
      Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2 - (q * u ^ 2) * ∑ i, (r₁ i - (Q - P) i) ^ 2)) =
    (Real.sqrt (π / (p + q * u ^ 2))) ^ 3 *
      Real.exp (-(p * (q * u ^ 2)) / (p + q * u ^ 2) * ∑ i : Fin 3, ((Q - P) i) ^ 2) := by
    rw [integral_exp_combined_3d_nonneg p (q * u ^ 2) hp_pos (h_c_nn u) (Q - P)]
  simp_rw [h_inner]
  -- Step 6: outer u integral via integral_Icc_gaussian_to_boys0.
  -- Lemma with lemma's p := q, lemma's q := p, S := Σ(Q-P)², so the denominators match p+q*u².
  rw [show (∫ u in (0:ℝ)..1, (Real.sqrt (π / (p + q * u ^ 2))) ^ 3 *
        Real.exp (-(p * (q * u ^ 2)) / (p + q * u ^ 2) * ∑ i : Fin 3, ((Q - P) i) ^ 2)) =
      (∫ u in (0:ℝ)..1, (Real.sqrt (π / (p + q * u ^ 2))) ^ 3 *
        Real.exp (-(q * p * u ^ 2) / (p + q * u ^ 2) * ∑ i : Fin 3, ((Q - P) i) ^ 2)) by
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    refine congr_arg (fun t => (Real.sqrt (π / (p + q * u ^ 2))) ^ 3 * Real.exp t) ?_
    field_simp
    try ring,
    integral_Icc_gaussian_to_boys0 q p (∑ i : Fin 3, ((Q - P) i) ^ 2) hq_pos hp_pos]
  -- Step 7: reconcile constants and the boys0 argument; unfold p,q,P,Q,K₁,K₂ to the target.
  have h_sqrt_pi_cube : (Real.sqrt π) ^ 3 = π ^ (3/2 : ℝ) := by
    have h1 : (Real.sqrt π) ^ 3 = ((Real.sqrt π) ^ 2) * Real.sqrt π := by ring
    rw [h1, Real.sq_sqrt (by positivity : 0 ≤ π)]
    have h_pi_1 : π ^ (1 : ℝ) = π := by simp
    rw [show (3/2 : ℝ) = 1 + (1/2 : ℝ) by norm_num, Real.rpow_add Real.pi_pos,
      Real.sqrt_eq_rpow, h_pi_1]
  have h_pi_5_2 : π ^ (5/2 : ℝ) = π * π ^ (3/2 : ℝ) := by
    rw [show (5/2 : ℝ) = 1 + (3/2 : ℝ) by norm_num, Real.rpow_add Real.pi_pos]
    simp
  rw [h_sqrt_pi_cube, h_pi_5_2]
  -- The boys0 argument: qp/(p+q) * Σ(Q-P)² = pq/(p+q) * Σ(P-Q)² with P,Q unfolded.
  have h_SPQ_symm : ∑ i : Fin 3, ((Q - P) i) ^ 2 =
      ∑ i : Fin 3, (((α₁ * R₁ i + α₂ * R₂ i) / (α₁ + α₂)) -
        ((α₃ * R₃ i + α₄ * R₄ i) / (α₃ + α₄))) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.sub_apply]
    dsimp only [P, Q, p, q]
    ring
  rw [h_SPQ_symm]
  dsimp only [K₁, K₂, p, q]
  have hpq_ne : α₁ + α₂ + (α₃ + α₄) ≠ 0 := by linarith
  have hq_inner_ne : α₃ + α₄ ≠ 0 := by linarith
  have hp_inner_ne : α₁ + α₂ ≠ 0 := by linarith
  -- Normalize the boys0-argument factor order and the √ argument to match the target exactly.
  rw [show (α₃ + α₄) * (α₁ + α₂) = (α₁ + α₂) * (α₃ + α₄) by ring,
      show (α₃ + α₄) + (α₁ + α₂) = (α₁ + α₂) + (α₃ + α₄) by ring]
  field_simp [hp_inner_ne, hq_inner_ne, hpq_ne]

/-- The outer integral of the ERI computation: a Gaussian times a Boys function,
  `∫ exp(-p‖r-P‖²) · boys0(q‖r-Q‖²) dr = (√π)³/(p·√(p+q)) · boys0(pq/(p+q)·‖P-Q‖²)`.
This is exactly steps 4–6 of `electronRepulsion_primitiveGTO_s` (expand `boys0`, Fubini-swap
against the Gaussian, evaluate the 3D Gaussian integral, then the change of variables of
section 1), factored out for reuse in `eriMomentν_zero`. -/
private lemma integral_gaussian_mul_boys0 (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (P Q : ℝ³) :
    (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
        boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2)) =
      ((Real.sqrt π) ^ 3 / (p * Real.sqrt (p + q))) *
        boys0 (p * q / (p + q) * ∑ i : Fin 3, (P i - Q i) ^ 2) := by
  have hp_pos : 0 < p := hp
  have hq_pos : 0 < q := hq
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have h_swap :
      (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
        boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2)) =
      (∫ u in (0:ℝ)..1, (∫ r₁ : ℝ³,
        Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2 -
          (q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) := by
    -- boys0 t = ∫ u in 0..1, exp(-t u²)  (definitional)
    have h_boys0_rw : ∀ r₁ : ℝ³,
        boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) =
          ∫ u in (0:ℝ)..1, Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2) := by
      intro r₁; rfl
    -- (1) replace boys0 by the interval integral
    rw [show (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          boys0 (q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2)) =
        (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          (∫ u in (0:ℝ)..1, Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2))) by
      refine integral_congr_ae ?_; filter_upwards with r₁; rw [h_boys0_rw r₁]]
    -- (2) interval integral ↔ set integral over Ioc 0 1
    rw [show (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          (∫ u in (0:ℝ)..1, Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2))) =
        (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          (∫ u in Ioc (0:ℝ) 1, Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2))) by
      refine integral_congr_ae ?_; filter_upwards with r₁
      rw [← intervalIntegral.integral_of_le h01]]
    -- (3) set integral ↔ whole-space indicator; pull exp(-pΣ) inside the u-integral.
    rw [show (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          (∫ u in Ioc (0:ℝ) 1, Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2))) =
        (∫ r₁ : ℝ³, ∫ u : ℝ, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          ((Ioc (0:ℝ) 1).indicator
            (fun u => Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2)) u)) by
      refine integral_congr_ae ?_; filter_upwards with r₁
      rw [← integral_indicator measurableSet_Ioc, ← integral_const_mul]]
    -- (4) integrability of the joint function, then Fubini.
    set F : ℝ³ × ℝ → ℝ := fun p_ => Real.exp (-p * ∑ i : Fin 3, (p_.1 i - P i) ^ 2) *
        ((Ioc (0:ℝ) 1).indicator
          (fun u => Real.exp (-(q * ∑ i : Fin 3, (p_.1 i - Q i) ^ 2) * u ^ 2)) p_.2) with hFdef
    have hF_int : Integrable F (volume.prod volume) := by
      set G : ℝ³ × ℝ → ℝ := fun p_ =>
        Real.exp (-p * ∑ i : Fin 3, (p_.1 i - P i) ^ 2) *
          ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) p_.2) with hGdef
      have hF_le_G : ∀ x, ‖F x‖ ≤ G x := by
        intro x
        have hFn : 0 ≤ F x := by
          simp only [F]
          by_cases hu : x.2 ∈ Ioc (0:ℝ) 1
          · rw [Set.indicator_of_mem hu]; positivity
          · rw [Set.indicator_of_notMem hu]; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hFn]
        simp only [F, G]
        by_cases hu : x.2 ∈ Ioc (0:ℝ) 1
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          have h_qu_nn : 0 ≤ q * ∑ i, (x.1 i - Q i) ^ 2 := by
            refine mul_nonneg hq_pos.le ?_
            exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          have h_prod_nn : 0 ≤ (q * ∑ i, (x.1 i - Q i) ^ 2) * x.2 ^ 2 :=
            mul_nonneg h_qu_nn (sq_nonneg _)
          have h_le1 : Real.exp (-((q * ∑ i, (x.1 i - Q i) ^ 2)) * x.2 ^ 2) ≤ 1 := by
            exact Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
          linarith
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
      have hG_int : Integrable G (volume.prod volume) := by
        have hG_eq : G = fun p_ =>
            (fun r : ℝ³ => Real.exp (-p * ∑ i : Fin 3, (r i - P i) ^ 2)) p_.1 *
            ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) p_.2) := by rfl
        rw [hG_eq]
        have h_int_r : Integrable (fun r : ℝ³ => Real.exp (-p * ∑ i : Fin 3, (r i - P i) ^ 2))
            volume := by
          have h_each : Integrable (fun x : ℝ => Real.exp (-p * x ^ 2)) volume :=
            integrable_exp_neg_mul_sq hp_pos
          have h_prod_centered : Integrable
              (fun r : ℝ³ => ∏ i, Real.exp (-p * (r i - P i) ^ 2)) volume := by
            have h_base : Integrable (fun r : ℝ³ => ∏ i, Real.exp (-p * (r i) ^ 2)) volume :=
              Integrable.fintype_prod (μ := fun _ => volume) (fun _ => h_each)
            have h_eq : (fun r : ℝ³ => ∏ i, Real.exp (-p * (r i - P i) ^ 2)) =
                fun r : ℝ³ => ∏ i, Real.exp (-p * ((r - P) i) ^ 2) := by
              funext r; simp only [Pi.sub_apply]
            rw [h_eq]; exact h_base.comp_sub_right P
          convert h_prod_centered using 1
          funext r; rw [Finset.mul_sum, ← Real.exp_sum]
        have h_int_u : Integrable ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ))) volume := by
          have h_finite : volume (Ioc (0:ℝ) 1) < ⊤ := by
            rw [Real.volume_Ioc]; simp
          clear * -
          rw [integrable_indicator_iff] <;> simp
        exact h_int_r.mul_prod h_int_u
      refine hG_int.mono' ?_ ?_
      · have hF_meas : Measurable F := by
          refine Measurable.mul ?_ ?_
          · fun_prop
          · refine Measurable.indicator ?_ (measurable_snd measurableSet_Ioc)
            fun_prop
        exact hF_meas.aestronglyMeasurable
      · exact Filter.Eventually.of_forall hF_le_G
    have hF_eq : (Function.uncurry fun (r₁ : ℝ³) (u : ℝ) =>
        Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          ((Ioc (0:ℝ) 1).indicator
            (fun u => Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2)) u)) = F := by
      ext ⟨r₁, u⟩; rfl
    rw [show (∫ r₁ : ℝ³, ∫ u : ℝ, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
          ((Ioc (0:ℝ) 1).indicator
            (fun u => Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2)) u)) =
        (∫ r₁ : ℝ³, ∫ u : ℝ, F (r₁, u)) by rfl, integral_integral_swap hF_int]
    -- (5) split off the indicator; combine the two exponentials.
    rw [show (∫ u : ℝ, ∫ r₁ : ℝ³, F (r₁, u)) =
        (∫ u : ℝ, ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
          (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
            Real.exp (-(q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) by
      refine integral_congr_ae ?_; filter_upwards with u
      have h_ind (r₁ : ℝ³) : ((Ioc (0:ℝ) 1).indicator
            (fun u => Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2)) u) =
          ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
            Real.exp (-(q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) := by
        by_cases hu : u ∈ Ioc (0:ℝ) 1
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, one_mul]; congr 1; ring
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]; ring
      calc (∫ r₁ : ℝ³, F (r₁, u))
          = (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
              ((Ioc (0:ℝ) 1).indicator
                (fun u => Real.exp (-(q * ∑ i : Fin 3, (r₁ i - Q i) ^ 2) * u ^ 2)) u)) := rfl
        _ = (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
              (((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
                Real.exp (-(q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) := by
          refine integral_congr_ae ?_; filter_upwards with r₁; rw [h_ind r₁]
        _ = ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
              (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
                Real.exp (-(q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2)) := by
          rw [show (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
                (((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
                  Real.exp (-(q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) =
              (∫ r₁ : ℝ³, ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
                (Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
                  Real.exp (-(q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) by
              refine integral_congr_ae ?_; filter_upwards with r₁; ring,
            integral_const_mul]]
    -- (6) combine the two exps into one.
    rw [show (∫ u : ℝ, ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
          (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2) *
            Real.exp (-(q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) =
        (∫ u : ℝ, ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
          (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2 -
            (q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) by
      refine integral_congr_ae ?_; filter_upwards with u
      refine congr_arg _ ?_
      refine integral_congr_ae ?_; filter_upwards with r₁
      rw [← Real.exp_add]; ring_nf]
    -- (7) collapse the indicator back to a set integral over Ioc 0 1, then to an interval integral.
    rw [show (∫ u : ℝ, ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
          (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2 -
            (q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) =
        (∫ u in Ioc (0:ℝ) 1, (∫ r₁ : ℝ³,
          Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2 - (q * u ^ 2) * ∑ i : Fin 3,
            (r₁ i - Q i) ^ 2))) by
      rw [show (∫ u : ℝ, ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u) *
            (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2 -
              (q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) =
          (∫ u : ℝ, (Ioc (0:ℝ) 1).indicator
            (fun u => ∫ r₁ : ℝ³,
              Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2 - (q * u ^ 2) * ∑ i : Fin 3,
                (r₁ i - Q i) ^ 2)) u) by
        refine integral_congr_ae ?_; filter_upwards with u
        by_cases hu : u ∈ Ioc (0:ℝ) 1 <;> simp [Set.indicator, hu],
        ← integral_indicator measurableSet_Ioc]]
    rw [intervalIntegral.integral_of_le h01]
  rw [h_swap]
  -- Step 5: shift r₁ by P, apply helper with γ=p, c=q*u², A=Q-P.
  have h_c_nn (u : ℝ) : 0 ≤ q * u ^ 2 := by
    refine mul_nonneg hq_pos.le ?_; exact sq_nonneg _
  rw [show (∫ u in (0:ℝ)..1, (∫ r₁ : ℝ³,
        Real.exp (-p * ∑ i : Fin 3, (r₁ i - P i) ^ 2 -
          (q * u ^ 2) * ∑ i : Fin 3, (r₁ i - Q i) ^ 2))) =
      (∫ u in (0:ℝ)..1, (∫ r₁ : ℝ³,
        Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2 -
          (q * u ^ 2) * ∑ i : Fin 3, (r₁ i - (Q - P) i) ^ 2))) by
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    have h_trans := integral_sub_right_eq_self (μ := (volume : Measure ℝ³))
      (fun r₁ : ℝ³ => Real.exp (-p * ∑ i, (r₁ i) ^ 2 -
        (q * u ^ 2) * ∑ i, (r₁ i - (Q - P) i) ^ 2)) P
    rw [← h_trans]
    refine integral_congr_ae ?_
    filter_upwards with r₁
    simp [Pi.sub_apply]]
  -- Apply the helper: γ=p, c=q*u², A=Q-P.
  have h_inner (u : ℝ) : (∫ r₁ : ℝ³,
      Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2 - (q * u ^ 2) * ∑ i, (r₁ i - (Q - P) i) ^ 2)) =
    (Real.sqrt (π / (p + q * u ^ 2))) ^ 3 *
      Real.exp (-(p * (q * u ^ 2)) / (p + q * u ^ 2) * ∑ i : Fin 3, ((Q - P) i) ^ 2) := by
    rw [integral_exp_combined_3d_nonneg p (q * u ^ 2) hp_pos (h_c_nn u) (Q - P)]
  simp_rw [h_inner]
  -- Step 6: outer u integral via integral_Icc_gaussian_to_boys0.
  rw [show (∫ u in (0:ℝ)..1, (Real.sqrt (π / (p + q * u ^ 2))) ^ 3 *
        Real.exp (-(p * (q * u ^ 2)) / (p + q * u ^ 2) * ∑ i : Fin 3, ((Q - P) i) ^ 2)) =
      (∫ u in (0:ℝ)..1, (Real.sqrt (π / (p + q * u ^ 2))) ^ 3 *
        Real.exp (-(q * p * u ^ 2) / (p + q * u ^ 2) * ∑ i : Fin 3, ((Q - P) i) ^ 2)) by
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    refine congr_arg (fun t => (Real.sqrt (π / (p + q * u ^ 2))) ^ 3 * Real.exp t) ?_
    field_simp
    try ring,
    integral_Icc_gaussian_to_boys0 q p (∑ i : Fin 3, ((Q - P) i) ^ 2) hq_pos hp_pos]
  -- Reconcile with the target: q+p = p+q, qp = pq, ‖Q-P‖² = ‖P-Q‖².
  have h_SPQ' : ∑ i : Fin 3, ((Q - P) i) ^ 2 = ∑ i : Fin 3, (P i - Q i) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_); simp [Pi.sub_apply]; ring
  rw [h_SPQ', add_comm q p, mul_comm q p]

/-! ## 3. Higher angular momentum: the two-electron Coulomb moment

For general angular momentum the surviving polynomial prefactors binomial-expand into a finite sum
of **two-electron Coulomb moments** `eriMomentν` — moments of two Gaussians against the Coulomb
kernel — which reduce to the higher Boys functions `boys n`. Their evaluation is governed by the
s-type base case and the McMurchie–Davidson transfer recurrences `eriMomentν_succ_left` /
`eriMomentν_succ_right`, which raise a Cartesian moment by one unit in a coordinate in exchange
for a partial derivative of the moment with respect to the Coulomb center `W`.

The `r₁`-recurrence `eriMomentν_succ_left` and the general-angular-momentum theorem
`electronRepulsion_primitiveGTO` are currently asserted without proof; they are the scaffold for a
future derivation. Each specializes, at zero angular momentum, to the corresponding s-type result
of section 2. -/

/-- The two-electron Coulomb moment: moments of two Gaussians (exponents `p`, `q`) against the
Coulomb kernel `1/‖r₁ - r₂ + W‖` (with `W = P - Q` the separation of the two product centers),
  `eriMomentν ν μ p q W =
    ∫∫ ∏ᵢ r₁ᵢ^νᵢ · ∏ᵢ r₂ᵢ^μᵢ · exp(-p·‖r₁‖² - q·‖r₂‖²) · (1/‖r₁ - r₂ + W‖) dr₁ dr₂`.
For `ν = μ = 0` this is the s-type ERI auxiliary, i.e.
`(2π^(5/2))/(p·q·√(p+q))·boys0(pq/(p+q)·‖W‖²)`. -/
noncomputable def eriMomentν (ν μ : Fin 3 → ℕ) (p q : ℝ) (W : ℝ³) : ℝ :=
  ∫ r₁ : ℝ³, ∫ r₂ : ℝ³,
    (∏ i : Fin 3, r₁ i ^ ν i) * (∏ i : Fin 3, r₂ i ^ μ i) *
      Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2) * Real.exp (-q * ∑ i : Fin 3, (r₂ i) ^ 2) *
      coulomb r₁ (r₂ - W)

/-- Base case of the two-electron Coulomb moment: the s-type ERI auxiliary. -/
lemma eriMomentν_zero (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (W : ℝ³) :
    eriMomentν 0 0 p q W =
      (2 * π ^ (5/2 : ℝ)) / (p * q * Real.sqrt (p + q))
        * boys0 (p * q / (p + q) * ∑ i : Fin 3, (W i) ^ 2) := by
  have hpq : 0 < p + q := by linarith
  -- Coulomb symmetry/translation: coulomb r₁ (r₂ - W) = coulomb r₂ (r₁ + W).
  have h_coul (r₁ r₂ : ℝ³) : coulomb r₁ (r₂ - W) = coulomb r₂ (r₁ + W) := by
    show 1 / Real.sqrt (∑ i, (r₁ i - (r₂ - W) i) ^ 2) =
      1 / Real.sqrt (∑ i, (r₂ i - (r₁ + W) i) ^ 2)
    refine congr_arg (fun t => 1 / Real.sqrt t) ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Pi.sub_apply, Pi.add_apply]
    ring
  -- Inner r₂ integral: a Coulomb–Gaussian identity centered at r₁ + W.
  have h_inner (r₁ : ℝ³) :
      (∫ r₂ : ℝ³, Real.exp (-q * ∑ i : Fin 3, (r₂ i) ^ 2) * coulomb r₁ (r₂ - W)) =
        (2 * π / q) * boys0 (q * ∑ i : Fin 3, ((r₁ + W) i) ^ 2) := by
    rw [show (∫ r₂ : ℝ³, Real.exp (-q * ∑ i : Fin 3, (r₂ i) ^ 2) * coulomb r₁ (r₂ - W)) =
        (∫ r₂ : ℝ³, Real.exp (-q * ∑ i : Fin 3, (r₂ i) ^ 2) * coulomb r₂ (r₁ + W)) by
      refine integral_congr_ae ?_; filter_upwards with r₂; rw [h_coul r₁ r₂]]
    exact integral_exp_neg_mul_sq_coulomb q hq (r₁ + W)
  unfold eriMomentν
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
  -- Reassociate the integrand and pull exp(-p‖r₁‖²) out of the r₂ integral.
  rw [show (∫ r₁ : ℝ³, ∫ r₂ : ℝ³,
        Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2) * Real.exp (-q * ∑ i : Fin 3, (r₂ i) ^ 2) *
          coulomb r₁ (r₂ - W)) =
      (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2) *
        (∫ r₂ : ℝ³, Real.exp (-q * ∑ i : Fin 3, (r₂ i) ^ 2) * coulomb r₁ (r₂ - W))) by
    refine integral_congr_ae ?_; filter_upwards with r₁
    rw [show (∫ r₂ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2) *
          Real.exp (-q * ∑ i : Fin 3, (r₂ i) ^ 2) * coulomb r₁ (r₂ - W)) =
        (∫ r₂ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2) *
          (Real.exp (-q * ∑ i : Fin 3, (r₂ i) ^ 2) * coulomb r₁ (r₂ - W))) by
      refine integral_congr_ae ?_; filter_upwards with r₂; ring,
      integral_const_mul]]
  -- Evaluate the inner integral, then pull the constant (2π/q) out.
  rw [show (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2) *
        (∫ r₂ : ℝ³, Real.exp (-q * ∑ i : Fin 3, (r₂ i) ^ 2) * coulomb r₁ (r₂ - W))) =
      (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2) *
        ((2 * π / q) * boys0 (q * ∑ i : Fin 3, ((r₁ + W) i) ^ 2))) by
    refine integral_congr_ae ?_; filter_upwards with r₁; rw [h_inner r₁]]
  rw [show (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2) *
        ((2 * π / q) * boys0 (q * ∑ i : Fin 3, ((r₁ + W) i) ^ 2))) =
      (2 * π / q) * (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2) *
        boys0 (q * ∑ i : Fin 3, ((r₁ + W) i) ^ 2)) by
    rw [show (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2) *
          ((2 * π / q) * boys0 (q * ∑ i : Fin 3, ((r₁ + W) i) ^ 2))) =
        (∫ r₁ : ℝ³, (2 * π / q) * (Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2) *
          boys0 (q * ∑ i : Fin 3, ((r₁ + W) i) ^ 2))) by
      refine integral_congr_ae ?_; filter_upwards with r₁; ring,
      integral_const_mul]]
  -- The remaining integral is `integral_gaussian_mul_boys0` with P = 0, Q = -W.
  rw [show (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i) ^ 2) *
        boys0 (q * ∑ i : Fin 3, ((r₁ + W) i) ^ 2)) =
      (∫ r₁ : ℝ³, Real.exp (-p * ∑ i : Fin 3, (r₁ i - (0 : ℝ³) i) ^ 2) *
        boys0 (q * ∑ i : Fin 3, (r₁ i - (-W) i) ^ 2)) by
    refine integral_congr_ae ?_; filter_upwards with r₁
    simp [Pi.add_apply, Pi.neg_apply]]
  rw [integral_gaussian_mul_boys0 p q hp hq 0 (-W)]
  -- Reconcile ‖0 - (-W)‖² = ‖W‖² and the constant prefactor.
  have h_sum : ∑ i : Fin 3, ((0 : ℝ³) i - (-W) i) ^ 2 = ∑ i : Fin 3, (W i) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_); simp
  rw [h_sum]
  have h_sqrt_pi_cube : (Real.sqrt π) ^ 3 = π ^ (3/2 : ℝ) := by
    have h1 : (Real.sqrt π) ^ 3 = ((Real.sqrt π) ^ 2) * Real.sqrt π := by ring
    rw [h1, Real.sq_sqrt (by positivity : 0 ≤ π)]
    have h_pi_1 : π ^ (1 : ℝ) = π := by simp
    rw [show (3/2 : ℝ) = 1 + (1/2 : ℝ) by norm_num, Real.rpow_add Real.pi_pos,
      Real.sqrt_eq_rpow, h_pi_1]
  have h_pi_5_2 : π ^ (5/2 : ℝ) = π * π ^ (3/2 : ℝ) := by
    rw [show (5/2 : ℝ) = 1 + (3/2 : ℝ) by norm_num, Real.rpow_add Real.pi_pos]
    simp
  rw [h_sqrt_pi_cube, h_pi_5_2]
  field_simp [hp.ne', hq.ne', (Real.sqrt_pos.mpr hpq).ne']

/-! ### Auxiliary product bounds for the transfer recurrences -/

/-- Coordinatewise product bound: `∏ᵢ |xᵢ|^(νᵢ) ≤ ∏ᵢ (1+|xᵢ|)^M` when `νᵢ ≤ M`. -/
private lemma prod_abs_pow_le_prod_one_add_abs_pow (ν : Fin 3 → ℕ) (M : ℕ) (hν : ∀ j, ν j ≤ M)
    (x : ℝ³) :
    (∏ i : Fin 3, |x i| ^ ν i) ≤ ∏ i : Fin 3, (1 + |x i|) ^ M := by
  refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
  calc |x i| ^ ν i ≤ (1 + |x i|) ^ ν i :=
        pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg (x i)]) _
    _ ≤ (1 + |x i|) ^ M := pow_le_pow_right₀ (by linarith [abs_nonneg (x i)]) (hν i)

/-- Coordinatewise product bound with a translated argument:
`∏ᵢ (1+|xᵢ+yᵢ|)^(κᵢ) ≤ (∏ᵢ (2+|yᵢ|)^M) · ∏ᵢ (1+|xᵢ|)^M` when `κᵢ ≤ M`. -/
private lemma prod_one_add_abs_add_le (κ : Fin 3 → ℕ) (M : ℕ) (hκ : ∀ j, κ j ≤ M) (x y : ℝ³) :
    (∏ j : Fin 3, (1 + |x j + y j|) ^ (κ j)) ≤
      (∏ j : Fin 3, (2 + |y j|) ^ M) * ∏ j : Fin 3, (1 + |x j|) ^ M := by
  have h1 : ∀ j : Fin 3, (1 + |x j + y j|) ^ (κ j) ≤ (2 + |y j|) ^ M * (1 + |x j|) ^ M := by
    intro j
    have h2 : 1 + |x j + y j| ≤ (2 + |y j|) * (1 + |x j|) := by
      have h3 := abs_add_le (x j) (y j)
      have h4 := abs_nonneg (x j); have h5 := abs_nonneg (y j)
      nlinarith
    calc (1 + |x j + y j|) ^ (κ j) ≤ ((2 + |y j|) * (1 + |x j|)) ^ (κ j) :=
          pow_le_pow_left₀ (by positivity) h2 _
      _ = (2 + |y j|) ^ (κ j) * (1 + |x j|) ^ (κ j) := mul_pow _ _ _
      _ ≤ (2 + |y j|) ^ M * (1 + |x j|) ^ M :=
          mul_le_mul (pow_le_pow_right₀ (by linarith [abs_nonneg (y j)]) (hκ j))
            (pow_le_pow_right₀ (by linarith [abs_nonneg (x j)]) (hκ j))
            (by positivity) (by positivity)
  calc (∏ j : Fin 3, (1 + |x j + y j|) ^ (κ j))
      ≤ ∏ j : Fin 3, ((2 + |y j|) ^ M * (1 + |x j|) ^ M) :=
        Finset.prod_le_prod (fun j _ => by positivity) fun j _ => h1 j
    _ = (∏ j : Fin 3, (2 + |y j|) ^ M) * ∏ j : Fin 3, (1 + |x j|) ^ M :=
        Finset.prod_mul_distrib

/-- Transfer recurrence for the `r₁`-moment (electron 1), with sign `+1/(2p)` on the derivative
(since `∂_{r₁ᵢ} coulomb(r₁,r₂-W) = ∂_{Wᵢ} coulomb(r₁,r₂-W)`). -/
lemma eriMomentν_succ_left (ν μ : Fin 3 → ℕ) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (i : Fin 3) (W : ℝ³) :
    eriMomentν (Function.update ν i (ν i + 1)) μ p q W =
      (ν i : ℝ) / (2 * p) * eriMomentν (Function.update ν i (ν i - 1)) μ p q W
        + (1 / (2 * p))
            * deriv (fun x => eriMomentν ν μ p q (Function.update W i x)) (W i) := by
  -- ## Step 1: Coulomb symmetry and the inner `r₂`-integral as a one-electron moment
  have h_coul : ∀ (W' r₁ r₂ : ℝ³), coulomb r₁ (r₂ - W') = coulomb r₂ (r₁ + W') := by
    intro W' r₁ r₂
    show 1 / √(∑ i, (r₁ i - (r₂ - W') i) ^ 2) = 1 / √(∑ i, (r₂ i - (r₁ + W') i) ^ 2)
    refine congr_arg (fun t => 1 / √t) ?_
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply, Pi.add_apply]; ring
  have h_rep : ∀ (ν' : Fin 3 → ℕ) (W' : ℝ³), eriMomentν ν' μ p q W' =
      ∫ r₁, (∏ i, r₁ i ^ ν' i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        coulombMomentν μ q (r₁ + W') := by
    intro ν' W'
    unfold eriMomentν coulombMomentν
    refine integral_congr_ae ?_
    filter_upwards with r₁
    rw [show (∫ r₂ : ℝ³, (∏ i, r₁ i ^ ν' i) * (∏ i, r₂ i ^ μ i) *
          Real.exp (-p * ∑ i, (r₁ i) ^ 2) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) *
          coulomb r₁ (r₂ - W')) =
        (∏ i, r₁ i ^ ν' i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
          (∫ r₂ : ℝ³, (∏ i, r₂ i ^ μ i) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) *
            coulomb r₁ (r₂ - W')) from by
      rw [show (∫ r₂ : ℝ³, (∏ i, r₁ i ^ ν' i) * (∏ i, r₂ i ^ μ i) *
            Real.exp (-p * ∑ i, (r₁ i) ^ 2) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) *
            coulomb r₁ (r₂ - W')) =
          (∫ r₂ : ℝ³, ((∏ i, r₁ i ^ ν' i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2)) *
            ((∏ i, r₂ i ^ μ i) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) *
              coulomb r₁ (r₂ - W'))) from
        integral_congr_ae (Filter.Eventually.of_forall fun r₂ => by ring), integral_const_mul]]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun r₂ => by
      show (∏ i, r₂ i ^ μ i) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) * coulomb r₁ (r₂ - W') =
        (∏ i, r₂ i ^ μ i) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) * coulomb r₂ (r₁ + W')
      rw [h_coul W' r₁ r₂])
  -- ## Step 2: growth constants and the dominating function
  set M : ℕ := (∑ j : Fin 3, (μ j + 1)) + (∑ j : Fin 3, ν j) + 1 with hM
  have hνM : ∀ j : Fin 3, ν j ≤ M := by
    intro j
    have h : ν j ≤ ∑ j : Fin 3, ν j :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [hM]; omega
  have hμM : ∀ j : Fin 3, μ j + 1 ≤ M := by
    intro j
    have h : μ j + 1 ≤ ∑ j : Fin 3, (μ j + 1) :=
      Finset.single_le_sum (f := fun j : Fin 3 => μ j + 1) (fun i _ => Nat.zero_le _)
        (Finset.mem_univ j)
    simp only [hM]; omega
  have hν1M : ∀ j : Fin 3, ν j + 1 ≤ M := by
    intro j
    have h : ν j ≤ ∑ j : Fin 3, ν j :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [hM]; omega
  set KW : ℝ := (∏ j : Fin 3, (2 + |W j|) ^ M) * 2 ^ M with hKW
  have hKW_nn : 0 ≤ KW := by rw [hKW]; positivity
  set Kder : ℝ := (μ i : ℝ) * coulombMomentνGrowth (Function.update μ i (μ i - 1)) q +
      2 * q * coulombMomentνGrowth (Function.update μ i (μ i + 1)) q with hKder
  have hKder_nn : 0 ≤ Kder := by
    rw [hKder]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (coulombMomentνGrowth_nonneg _ _)) (mul_nonneg (by positivity)
      (coulombMomentνGrowth_nonneg _ _))
  set Ca : ℝ := coulombMomentνGrowth (Function.update μ i (μ i + 1)) q * KW with hCa
  set Cb : ℝ := coulombMomentνGrowth (Function.update μ i (μ i - 1)) q * KW with hCb
  set Cμ : ℝ := coulombMomentνGrowth μ q * KW with hCμ
  set Cd : ℝ := Kder * KW with hCd
  have hCa_nonneg : 0 ≤ Ca :=
    mul_nonneg (coulombMomentνGrowth_nonneg _ _) hKW_nn
  set C : ℝ := max (max (max Ca Cb) Cμ) Cd with hC
  have hCa_le : Ca ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCb_le : Cb ≤ C := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCμ_le : Cμ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCd_le : Cd ≤ C := le_max_right _ _
  have hC_nn : 0 ≤ C := le_trans hCa_nonneg hCa_le
  set bnd : ℝ³ → ℝ := fun r₁ =>
      ∏ j : Fin 3, ((1 + |r₁ j|) ^ (2 * M) * Real.exp (-p * (r₁ j) ^ 2)) with hbnd
  have hbnd_nn : ∀ r₁, 0 ≤ bnd r₁ := fun r₁ => by rw [hbnd]; positivity
  have h1d : Integrable (fun x : ℝ => (1 + |x|) ^ (2 * M) * Real.exp (-p * x ^ 2)) volume := by
    have h := integrable_one_add_abs_pow_mul_abs_pow_exp_1d (2 * M) 0 p hp
    simpa using h
  have hbnd_int : Integrable bnd volume := by
    rw [hbnd]
    exact MeasureTheory.Integrable.fintype_prod (ι := Fin 3) (𝕜 := ℝ) (E := ℝ)
      (μ := fun _ => volume) (fun _ => h1d)
  have hexp_sum : ∀ (c : ℝ) (x : ℝ³),
      Real.exp (c * ∑ i, (x i) ^ 2) = ∏ i : Fin 3, Real.exp (c * (x i) ^ 2) := by
    intro c x
    rw [Finset.mul_sum, Real.exp_sum]
  have hbnd_eq : ∀ r₁ : ℝ³, bnd r₁ = (∏ i : Fin 3, (1 + |r₁ i|) ^ M) *
      ((∏ i : Fin 3, (1 + |r₁ i|) ^ M) * Real.exp (-p * ∑ i, (r₁ i) ^ 2)) := by
    intro r₁
    rw [hbnd]
    calc (∏ j : Fin 3, ((1 + |r₁ j|) ^ (2 * M) * Real.exp (-p * (r₁ j) ^ 2)))
        = ∏ j : Fin 3, ((1 + |r₁ j|) ^ M *
            ((1 + |r₁ j|) ^ M * Real.exp (-p * (r₁ j) ^ 2))) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [show 2 * M = M + M from by ring, pow_add]
          ring
      _ = (∏ j : Fin 3, (1 + |r₁ j|) ^ M) *
            ∏ j : Fin 3, ((1 + |r₁ j|) ^ M * Real.exp (-p * (r₁ j) ^ 2)) :=
          Finset.prod_mul_distrib
      _ = (∏ j : Fin 3, (1 + |r₁ j|) ^ M) *
            ((∏ j : Fin 3, (1 + |r₁ j|) ^ M) * ∏ j : Fin 3, Real.exp (-p * (r₁ j) ^ 2)) := by
          rw [Finset.prod_mul_distrib]
      _ = (∏ j : Fin 3, (1 + |r₁ j|) ^ M) *
            ((∏ j : Fin 3, (1 + |r₁ j|) ^ M) * Real.exp (-p * ∑ j, (r₁ j) ^ 2)) := by
          rw [← hexp_sum (-p) r₁]
  have hmeas_deriv : Measurable fun D : ℝ³ =>
      deriv (fun z => coulombMomentν μ q (Function.update D i z)) (D i) := by
    have hfun : (fun D : ℝ³ =>
        deriv (fun z => coulombMomentν μ q (Function.update D i z)) (D i)) =
        fun D : ℝ³ =>
          (μ i : ℝ) * coulombMomentν (Function.update μ i (μ i - 1)) q D -
            2 * q * coulombMomentν (Function.update μ i (μ i + 1)) q D :=
      funext fun D => deriv_coulombMomentν_update_eq μ q hq i D
    rw [hfun]
    exact (((measurable_coulombMomentν _ q).const_mul _).sub
      ((measurable_coulombMomentν _ q).const_mul _))
  -- ## Step 3: pointwise domination of the moment integrands
  have hmoment_le (κ : Fin 3 → ℕ) (hκ : ∀ j, κ j ≤ M) (r₁ : ℝ³) :
      |(∏ i, r₁ i ^ κ i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) * coulombMomentν μ q (r₁ + W)| ≤
        (coulombMomentνGrowth μ q * KW) * bnd r₁ := by
    have hA := prod_abs_pow_le_prod_one_add_abs_pow κ M hκ r₁
    have hB := prod_one_add_abs_add_le μ M (fun j => by have := hμM j; omega) r₁ W
    have hg := coulombMomentν_abs_le μ q hq (r₁ + W)
    have hgnn := coulombMomentνGrowth_nonneg μ q
    have hXnn : 0 ≤ ∏ i : Fin 3, (1 + |r₁ i|) ^ M := Finset.prod_nonneg fun i _ => by positivity
    have hEnn : 0 ≤ Real.exp (-p * ∑ i, (r₁ i) ^ 2) := Real.exp_nonneg _
    have hB' : (∏ j : Fin 3, (1 + |(r₁ + W) j|) ^ (μ j)) ≤
        KW * ∏ j : Fin 3, (1 + |r₁ j|) ^ M := by
      refine hB.trans ?_
      rw [hKW]
      refine mul_le_mul_of_nonneg_right ?_ hXnn
      exact le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => by positivity)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    rw [abs_mul, abs_mul, abs_of_nonneg hEnn, Finset.abs_prod]
    simp only [abs_pow]
    calc (∏ i : Fin 3, |r₁ i| ^ κ i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
          |coulombMomentν μ q (r₁ + W)|
        ≤ (∏ i : Fin 3, |r₁ i| ^ κ i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
            (coulombMomentνGrowth μ q * ∏ j : Fin 3, (1 + |(r₁ + W) j|) ^ (μ j)) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ (∏ i : Fin 3, (1 + |r₁ i|) ^ M) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
            (coulombMomentνGrowth μ q * (KW * ∏ i : Fin 3, (1 + |r₁ i|) ^ M)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hA hEnn)
            (mul_le_mul_of_nonneg_left hB' hgnn) (by positivity) (by positivity)
      _ = (coulombMomentνGrowth μ q * KW) * bnd r₁ := by
          rw [hbnd_eq r₁]
          ring
  -- ## Step 4: pointwise domination of the derivative integrand
  have hderiv_le (r₁ : ℝ³) :
      |(∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) ((r₁ + W) i)| ≤
        Cd * bnd r₁ := by
    have hA := prod_abs_pow_le_prod_one_add_abs_pow ν M hνM r₁
    have hB := prod_one_add_abs_add_le (fun j => μ j + 1) M hμM r₁ W
    have hg := deriv_coulombMomentν_abs_le μ q hq i (r₁ + W)
    have hXnn : 0 ≤ ∏ i : Fin 3, (1 + |r₁ i|) ^ M := Finset.prod_nonneg fun i _ => by positivity
    have hEnn : 0 ≤ Real.exp (-p * ∑ i, (r₁ i) ^ 2) := Real.exp_nonneg _
    have hB' : (∏ j : Fin 3, (1 + |(r₁ + W) j|) ^ (μ j + 1)) ≤
        KW * ∏ j : Fin 3, (1 + |r₁ j|) ^ M := by
      refine hB.trans ?_
      rw [hKW]
      refine mul_le_mul_of_nonneg_right ?_ hXnn
      exact le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => by positivity)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    rw [abs_mul, abs_mul, abs_of_nonneg hEnn, Finset.abs_prod]
    simp only [abs_pow]
    calc (∏ i : Fin 3, |r₁ i| ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
          |deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) ((r₁ + W) i)|
        ≤ (∏ i : Fin 3, |r₁ i| ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
            (Kder * ∏ j : Fin 3, (1 + |(r₁ + W) j|) ^ (μ j + 1)) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ (∏ i : Fin 3, (1 + |r₁ i|) ^ M) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
            (Kder * (KW * ∏ i : Fin 3, (1 + |r₁ i|) ^ M)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hA hEnn)
            (mul_le_mul_of_nonneg_left hB' hKder_nn) (by positivity) (by positivity)
      _ = Cd * bnd r₁ := by
          rw [hbnd_eq r₁, hCd]
          ring
  -- ## Step 5: integrability of the pieces
  have h_int_moment (κ : Fin 3 → ℕ) (hκ : ∀ j, κ j ≤ M)
      (hCκ : coulombMomentνGrowth μ q * KW ≤ C) :
      Integrable (fun r₁ : ℝ³ => (∏ i, r₁ i ^ κ i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        coulombMomentν μ q (r₁ + W)) volume := by
    refine (hbnd_int.const_mul C).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (by fun_prop : Measurable fun r₁ : ℝ³ =>
        (∏ i, r₁ i ^ κ i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2)).mul
        ((measurable_coulombMomentν μ q).comp (by fun_prop : Measurable fun r₁ : ℝ³ => r₁ + W))
    · filter_upwards with r₁
      exact (hmoment_le κ hκ r₁).trans (mul_le_mul_of_nonneg_right hCκ (hbnd_nn r₁))
  have h_int_deriv :
      Integrable (fun r₁ : ℝ³ => (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) ((r₁ + W) i))
        volume := by
    refine (hbnd_int.const_mul C).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (by fun_prop : Measurable fun r₁ : ℝ³ =>
        (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2)).mul
        (hmeas_deriv.comp (by fun_prop : Measurable fun r₁ : ℝ³ => r₁ + W))
    · filter_upwards with r₁
      exact (hderiv_le r₁).trans (mul_le_mul_of_nonneg_right hCd_le (hbnd_nn r₁))
  -- ## Step 6: the derivative identity by dominated differentiation
  have h_hasDerivAt : HasDerivAt (fun y => ∫ r₁, (∏ i, r₁ i ^ ν i) *
        Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        coulombMomentν μ q (Function.update (r₁ + W) i (r₁ i + y)))
      (∫ r₁, (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) ((r₁ + W) i))
      (W i) := by
    have hderiv_ball (y : ℝ) (hy : y ∈ Metric.ball (W i) 1) (r₁ : ℝ³) :
        |deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) (r₁ i + y)| ≤
          Kder * KW * ∏ j : Fin 3, (1 + |r₁ j|) ^ M := by
      have hD : deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) (r₁ i + y) =
          deriv (fun z => coulombMomentν μ q
            (Function.update (Function.update (r₁ + W) i (r₁ i + y)) i z))
            ((Function.update (r₁ + W) i (r₁ i + y)) i) := by
        rw [Function.update_self]
        congr 1
        funext z
        rw [show Function.update (Function.update (r₁ + W) i (r₁ i + y)) i z =
          Function.update (r₁ + W) i z from by
            by_cases hz : z = i <;> simp [hz]]
      rw [hD, hKder]
      have hg := deriv_coulombMomentν_abs_le μ q hq i (Function.update (r₁ + W) i (r₁ i + y))
      have hy' : |r₁ i + y| ≤ |r₁ i + W i| + 1 := by
        have h2 := Metric.mem_ball.mp hy
        rw [Real.dist_eq] at h2
        have h4 := abs_add_le (r₁ i + W i) (y - W i)
        have h5 : r₁ i + W i + (y - W i) = r₁ i + y := by ring
        rw [h5] at h4
        linarith [h2.le]
      have hfac : ∀ j : Fin 3,
          (1 + |Function.update (r₁ + W) i (r₁ i + y) j|) ^ (μ j + 1) ≤
            2 ^ (μ j + 1) * (1 + |r₁ j + W j|) ^ (μ j + 1) := by
        intro j
        have h1 : 1 + |Function.update (r₁ + W) i (r₁ i + y) j| ≤ 2 * (1 + |r₁ j + W j|) := by
          by_cases hj : j = i
          · rw [hj, Function.update_self]
            linarith [hy', abs_nonneg (r₁ i + W i)]
          · rw [Function.update_of_ne hj]
            simp only [Pi.add_apply]
            linarith [abs_nonneg (r₁ j + W j)]
        calc (1 + |Function.update (r₁ + W) i (r₁ i + y) j|) ^ (μ j + 1)
            ≤ (2 * (1 + |r₁ j + W j|)) ^ (μ j + 1) := pow_le_pow_left₀ (by positivity) h1 _
          _ = 2 ^ (μ j + 1) * (1 + |r₁ j + W j|) ^ (μ j + 1) := mul_pow _ _ _
      have h2M : (∏ j : Fin 3, (2 : ℝ) ^ (μ j + 1)) ≤ (2 : ℝ) ^ M := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ (by norm_num) (by simp only [hM]; omega)
      have hmain : (∏ j : Fin 3,
            (1 + |Function.update (r₁ + W) i (r₁ i + y) j|) ^ (μ j + 1)) ≤
          KW * ∏ j : Fin 3, (1 + |r₁ j|) ^ M := by
        refine (Finset.prod_le_prod (fun j _ => by positivity) fun j _ => hfac j).trans ?_
        rw [Finset.prod_mul_distrib]
        refine (mul_le_mul (a := ∏ j : Fin 3, 2 ^ (μ j + 1)) (b := 2 ^ M)
          (c := ∏ j : Fin 3, (1 + |r₁ j + W j|) ^ (μ j + 1))
          (d := (∏ j : Fin 3, (2 + |W j|) ^ M) * ∏ j : Fin 3, (1 + |r₁ j|) ^ M)
          h2M (prod_one_add_abs_add_le (fun j => μ j + 1) M hμM r₁ W)
          (by positivity) (by positivity)).trans_eq ?_
        rw [hKW]
        ring
      refine hg.trans ?_
      have hKnn : (0 : ℝ) ≤ (μ i : ℝ) * coulombMomentνGrowth (Function.update μ i (μ i - 1)) q +
          2 * q * coulombMomentνGrowth (Function.update μ i (μ i + 1)) q := by positivity
      rw [show ((μ i : ℝ) * coulombMomentνGrowth (Function.update μ i (μ i - 1)) q +
            2 * q * coulombMomentνGrowth (Function.update μ i (μ i + 1)) q) * KW *
            ∏ j : Fin 3, (1 + |r₁ j|) ^ M =
          ((μ i : ℝ) * coulombMomentνGrowth (Function.update μ i (μ i - 1)) q +
            2 * q * coulombMomentνGrowth (Function.update μ i (μ i + 1)) q) *
            (KW * ∏ j : Fin 3, (1 + |r₁ j|) ^ M) from mul_assoc _ _ _]
      exact mul_le_mul_of_nonneg_left hmain hKnn
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (volume : Measure ℝ³)) (x₀ := W i) (s := Metric.ball (W i) 1)
      (F := fun y r₁ => (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        coulombMomentν μ q (Function.update (r₁ + W) i (r₁ i + y)))
      (F' := fun y r₁ => (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) (r₁ i + y))
      (bound := fun r₁ => C * bnd r₁) (Metric.ball_mem_nhds (W i) one_pos)
      ?hF_meas ?hF_int ?hF'_meas ?h_bound (hbnd_int.const_mul C) ?h_diff).2
    · -- `hF_meas`
      refine Filter.Eventually.of_forall fun y => ?_
      refine Measurable.aestronglyMeasurable ((by fun_prop : Measurable fun r₁ : ℝ³ =>
        (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2)).mul ?_)
      refine (measurable_coulombMomentν μ q).comp ?_
      rw [measurable_pi_iff]
      intro j
      by_cases hj : j = i
      · rw [hj]; simp only [Function.update_self]; fun_prop
      · simp only [Function.update_of_ne hj]; fun_prop
    · -- `hF_int`
      have hfun : (fun r₁ : ℝ³ => (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
          coulombMomentν μ q (Function.update (r₁ + W) i (r₁ i + W i))) =
          (fun r₁ : ℝ³ => (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
            coulombMomentν μ q (r₁ + W)) := by
        funext r₁
        have h : Function.update (r₁ + W) i (r₁ i + W i) = r₁ + W := by
          rw [show r₁ i + W i = (r₁ + W) i from rfl, Function.update_eq_self]
        rw [h]
      rw [hfun]
      exact h_int_moment ν hνM hCμ_le
    · -- `hF'_meas`
      refine Measurable.aestronglyMeasurable ?_
      exact (by fun_prop : Measurable fun r₁ : ℝ³ =>
        (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2)).mul
        (hmeas_deriv.comp (by fun_prop : Measurable fun r₁ : ℝ³ => r₁ + W))
    · -- `h_bound`
      refine Filter.Eventually.of_forall fun r₁ => ?_
      intro y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _), Finset.abs_prod]
      simp only [abs_pow]
      have hA := prod_abs_pow_le_prod_one_add_abs_pow ν M hνM r₁
      have hXnn : 0 ≤ ∏ i : Fin 3, (1 + |r₁ i|) ^ M := Finset.prod_nonneg fun i _ => by positivity
      have hEnn : 0 ≤ Real.exp (-p * ∑ i, (r₁ i) ^ 2) := Real.exp_nonneg _
      calc (∏ i : Fin 3, |r₁ i| ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
            |deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) (r₁ i + y)|
          ≤ (∏ i : Fin 3, |r₁ i| ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
              (Kder * KW * ∏ j : Fin 3, (1 + |r₁ j|) ^ M) :=
            mul_le_mul_of_nonneg_left (hderiv_ball y hy r₁) (by positivity)
        _ ≤ (∏ i : Fin 3, (1 + |r₁ i|) ^ M) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
              (Kder * KW * ∏ i : Fin 3, (1 + |r₁ i|) ^ M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hEnn) (by positivity)
        _ ≤ C * bnd r₁ := by
            have hCK : Kder * KW ≤ C := by rw [← hCd]; exact hCd_le
            rw [hbnd_eq r₁]
            have h1 : (∏ i : Fin 3, (1 + |r₁ i|) ^ M) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
                  (Kder * KW * ∏ i : Fin 3, (1 + |r₁ i|) ^ M) =
                (Kder * KW) * ((∏ i : Fin 3, (1 + |r₁ i|) ^ M) *
                  ((∏ i : Fin 3, (1 + |r₁ i|) ^ M) * Real.exp (-p * ∑ i, (r₁ i) ^ 2))) := by
              ring
            rw [h1]
            exact mul_le_mul_of_nonneg_right hCK (by positivity)
    · -- `h_diff`
      refine Filter.Eventually.of_forall fun r₁ => ?_
      intro y hy
      have h2 : HasDerivAt (fun z : ℝ => coulombMomentν μ q (Function.update (r₁ + W) i z))
          (deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) (r₁ i + y))
          (r₁ i + y) := by
        have hD : ∀ z : ℝ, Function.update (Function.update (r₁ + W) i (r₁ i + y)) i z =
            Function.update (r₁ + W) i z := by
          intro z
          funext j
          by_cases hj : j = i
          · rw [hj, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hj, Function.update_of_ne hj, Function.update_of_ne hj]
        have h := hasDerivAt_coulombMomentν μ q hq i (Function.update (r₁ + W) i (r₁ i + y))
        simp only [hD, Function.update_self] at h
        rw [h.deriv]
        exact h
      have h1 : HasDerivAt (fun y : ℝ => r₁ i + y) 1 y := by
        simpa using (hasDerivAt_id y).const_add (r₁ i)
      have hcomp := h2.comp y h1
      have hfin := hcomp.const_mul ((∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2))
      refine hfin.congr_deriv ?_
      ring
  -- ## Step 7: identify the derivative of `eriMomentν` with the integral of Step 6
  have h_deriv_eq : deriv (fun x => eriMomentν ν μ p q (Function.update W i x)) (W i) =
      ∫ r₁, (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) ((r₁ + W) i) := by
    have hfun : (fun x => eriMomentν ν μ p q (Function.update W i x)) =
        fun y => ∫ r₁, (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
          coulombMomentν μ q (Function.update (r₁ + W) i (r₁ i + y)) := by
      funext y
      rw [h_rep ν (Function.update W i y)]
      refine integral_congr_ae ?_
      filter_upwards with r₁
      congr 2
      funext j
      by_cases hj : j = i
      · rw [hj]; simp only [Pi.add_apply, Function.update_self]
      · simp only [Pi.add_apply, Function.update_of_ne hj]
    rw [hfun]
    exact h_hasDerivAt.deriv
  -- ## Step 8: integration by parts on the outer `r₁`-integral
  set v : ℝ³ := Pi.single i 1 with hv
  set Ffun : ℝ³ → ℝ := fun x => (∏ j, x j ^ ν j) * Real.exp (-p * ∑ j, (x j) ^ 2) with hFfun
  set F'fun : ℝ³ → ℝ := fun x =>
      (ν i : ℝ) * ((∏ j, x j ^ (Function.update ν i (ν i - 1)) j) *
        Real.exp (-p * ∑ j, (x j) ^ 2))
      - 2 * p * ((∏ j, x j ^ (Function.update ν i (ν i + 1)) j) *
        Real.exp (-p * ∑ j, (x j) ^ 2)) with hF'fun
  set Gfun : ℝ³ → ℝ := fun x => coulombMomentν μ q (x + W) with hGfun
  set G'fun : ℝ³ → ℝ := fun x =>
      deriv (fun z => coulombMomentν μ q (Function.update (x + W) i z)) ((x + W) i) with hG'fun
  have h_prod_upd : ∀ (x : ℝ³) (k : ℕ),
      (∏ j, x j ^ (Function.update ν i k) j) = (x i) ^ k * ∏ j ∈ Finset.univ \ {i}, x j ^ ν j := by
    intro x k
    rw [show (∏ j : Fin 3, x j ^ (Function.update ν i k) j) =
        ∏ j, Function.update (fun j => x j ^ ν j) i (x i ^ k) j from by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i <;> simp [hj, Function.update]]
    rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
  have h_sum_base : ∀ x : ℝ³,
      (∑ j : Fin 3, (x j) ^ 2) = (x i) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (x j) ^ 2 := by
    intro x
    rw [show (∑ j : Fin 3, (x j) ^ 2) =
        ∑ j, Function.update (fun j => (x j) ^ 2) i ((x i) ^ 2) j from by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i <;> simp [hj, Function.update]]
    rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  have hF_deriv : ∀ x : ℝ³, HasLineDerivAt ℝ Ffun (F'fun x) x v := by
    intro x
    have h_update : ∀ t : ℝ, x + t • v = Function.update x i (x i + t) := by
      intro t
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [hv, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          Function.update_self]
      · simp only [hv, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, add_zero,
          Function.update_of_ne hj]
    have h_prod_t : ∀ t : ℝ, (∏ j, (x + t • v) j ^ ν j) =
        (x i + t) ^ (ν i) * ∏ j ∈ Finset.univ \ {i}, x j ^ ν j := by
      intro t
      rw [h_update t]
      rw [show (∏ j : Fin 3, (Function.update x i (x i + t)) j ^ ν j) =
          ∏ j, Function.update (fun j => x j ^ ν j) i ((x i + t) ^ (ν i)) j from by
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j = i <;> simp [hj, Function.update]]
      rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
    have h_sum_t : ∀ t : ℝ, (∑ j, ((x + t • v) j) ^ 2) =
        (x i + t) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (x j) ^ 2 := by
      intro t
      rw [h_update t]
      rw [show (∑ j : Fin 3, ((Function.update x i (x i + t)) j) ^ 2) =
          ∑ j, Function.update (fun j => (x j) ^ 2) i ((x i + t) ^ 2) j from by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = i <;> simp [hj, Function.update]]
      rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
    have h_line : (fun t : ℝ => Ffun (x + t • v)) =
        fun t : ℝ => (x i + t) ^ (ν i) * (∏ j ∈ Finset.univ \ {i}, x j ^ ν j) *
          Real.exp (-p * ((x i + t) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (x j) ^ 2)) := by
      funext t
      simp only [hFfun]
      rw [h_prod_t t, h_sum_t t]
    have hbase : HasDerivAt (fun t : ℝ => x i + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
    have hΦ : HasDerivAt
        (fun t : ℝ => (x i + t) ^ (ν i) * (∏ j ∈ Finset.univ \ {i}, x j ^ ν j) *
          Real.exp (-p * ((x i + t) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (x j) ^ 2)))
        (F'fun x) 0 := by
      have hpow := hbase.pow (ν i)
      have hconst : HasDerivAt (fun _ : ℝ => (∏ j ∈ Finset.univ \ {i}, x j ^ ν j)) 0 0 :=
        hasDerivAt_const (0 : ℝ) _
      have hprod := hpow.mul hconst
      have hquad : HasDerivAt
          (fun t : ℝ => -p * ((x i + t) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (x j) ^ 2))
          (-p * (2 * (x i + 0) * 1)) 0 := by
        have h2 : HasDerivAt (fun t : ℝ => (x i + t) ^ 2)
            ((2 : ℝ) * (x i + 0) ^ (2 - 1) * 1) 0 := hbase.pow 2
        have h3 := (h2.const_add (∑ j ∈ Finset.univ \ {i}, (x j) ^ 2)).const_mul (-p)
        have hfun : (fun t : ℝ => -p * ((x i + t) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (x j) ^ 2)) =
            fun y => -p * ((∑ j ∈ Finset.univ \ {i}, (x j) ^ 2) + (x i + y) ^ 2) := by
          funext t; ring
        have h3' : HasDerivAt
            (fun y : ℝ => -p * ((∑ j ∈ Finset.univ \ {i}, (x j) ^ 2) + (x i + y) ^ 2))
            (-p * (2 * (x i + 0) * 1)) 0 := by
          refine h3.congr_deriv ?_
          ring
        rw [hfun]
        exact h3'
      have hall := hprod.mul hquad.exp
      refine hall.congr_deriv ?_
      simp only [hF'fun]
      rw [h_prod_upd x (ν i - 1), h_prod_upd x (ν i + 1), h_sum_base x]
      simp only [add_zero, Pi.pow_apply, Pi.mul_apply]
      rw [show x i ^ (ν i + 1) = x i ^ (ν i) * x i from pow_succ _ _]
      ring
    show HasDerivAt (fun t : ℝ => Ffun (x + t • v)) (F'fun x) 0
    rw [h_line]
    exact hΦ
  have hG_deriv : ∀ x : ℝ³, HasLineDerivAt ℝ Gfun (G'fun x) x v := by
    intro x
    have h_update : ∀ t : ℝ, (x + t • v) + W = Function.update (x + W) i ((x + W) i + t) := by
      intro t
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [hv, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          Function.update_self]
        ring
      · simp only [hv, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, add_zero,
          Function.update_of_ne hj]
    have hcm' : HasDerivAt (fun z => coulombMomentν μ q (Function.update (x + W) i z))
        (G'fun x) ((x + W) i + 0) := by
      have hcm := hasDerivAt_coulombMomentν μ q hq i (x + W)
      have h1 : HasDerivAt (fun z => coulombMomentν μ q (Function.update (x + W) i z))
          (deriv (fun z => coulombMomentν μ q (Function.update (x + W) i z)) ((x + W) i))
          ((x + W) i) := hcm.congr_deriv hcm.deriv.symm
      simpa only [hG'fun, add_zero] using h1
    have hshift : HasDerivAt (fun t : ℝ => (x + W) i + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add ((x + W) i)
    have hcomp := hcm'.comp 0 hshift
    show HasDerivAt (fun t : ℝ => Gfun (x + t • v)) (G'fun x) 0
    rw [show (fun t : ℝ => Gfun (x + t • v)) =
        fun t : ℝ => coulombMomentν μ q (Function.update (x + W) i ((x + W) i + t)) from by
      funext t
      simp only [hGfun]
      rw [h_update t]]
    exact hcomp.congr_deriv (by ring)
  have hlowM : ∀ j : Fin 3, (Function.update ν i (ν i - 1)) j ≤ M := by
    intro j
    by_cases hj : j = i
    · rw [hj, Function.update_self]; have := hνM i; omega
    · rw [Function.update_of_ne hj]; exact hνM j
  have hhighM : ∀ j : Fin 3, (Function.update ν i (ν i + 1)) j ≤ M := by
    intro j
    by_cases hj : j = i
    · rw [hj, Function.update_self]; have := hν1M i; omega
    · rw [Function.update_of_ne hj]; exact hνM j
  have h_int_FG : Integrable (fun x : ℝ³ => Ffun x * Gfun x) volume := by
    refine (h_int_moment ν hνM hCμ_le).congr ?_
    filter_upwards with x
    simp only [hFfun, hGfun]
  have h_int_FG' : Integrable (fun x : ℝ³ => Ffun x * G'fun x) volume := by
    refine h_int_deriv.congr ?_
    filter_upwards with x
    simp only [hFfun, hG'fun]
  have h_int_F'G : Integrable (fun x : ℝ³ => F'fun x * Gfun x) volume := by
    have hlow := h_int_moment (Function.update ν i (ν i - 1)) hlowM hCμ_le
    have hhigh := h_int_moment (Function.update ν i (ν i + 1)) hhighM hCμ_le
    refine ((hlow.const_mul (ν i : ℝ)).sub (hhigh.const_mul (2 * p))).congr ?_
    filter_upwards with x
    simp only [hF'fun, hGfun, Pi.sub_apply]
    ring
  have hIBP : (∫ x : ℝ³, Ffun x * G'fun x) = -(∫ x : ℝ³, F'fun x * Gfun x) := by
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure ℝ³)) (B := ContinuousLinearMap.mul ℝ ℝ)
      (v := v) (f := Ffun) (f' := F'fun) (g := Gfun) (g' := G'fun)
      h_int_F'G h_int_FG' h_int_FG (fun x _ => hF_deriv x) (fun x _ => hG_deriv x)
    simpa using h
  have h_int_FG'_eq : (∫ x : ℝ³, Ffun x * G'fun x) =
      deriv (fun x => eriMomentν ν μ p q (Function.update W i x)) (W i) := by
    rw [h_deriv_eq]
  have h_int_F'G_val : (∫ x : ℝ³, F'fun x * Gfun x) =
      (ν i : ℝ) * eriMomentν (Function.update ν i (ν i - 1)) μ p q W
        - 2 * p * eriMomentν (Function.update ν i (ν i + 1)) μ p q W := by
    have hlow := h_int_moment (Function.update ν i (ν i - 1)) hlowM hCμ_le
    have hhigh := h_int_moment (Function.update ν i (ν i + 1)) hhighM hCμ_le
    rw [show (∫ x : ℝ³, F'fun x * Gfun x) =
        ∫ x : ℝ³, ((ν i : ℝ) * ((∏ j, x j ^ (Function.update ν i (ν i - 1)) j) *
            Real.exp (-p * ∑ j, (x j) ^ 2) * coulombMomentν μ q (x + W))
          - 2 * p * ((∏ j, x j ^ (Function.update ν i (ν i + 1)) j) *
            Real.exp (-p * ∑ j, (x j) ^ 2) * coulombMomentν μ q (x + W))) from
      integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simp only [hF'fun, hGfun]; ring)]
    rw [integral_sub (hlow.const_mul _) (hhigh.const_mul _), integral_const_mul,
      integral_const_mul, ← h_rep (Function.update ν i (ν i - 1)) W,
      ← h_rep (Function.update ν i (ν i + 1)) W]
  -- ## Step 9: assemble
  have h_deriv_val : deriv (fun x => eriMomentν ν μ p q (Function.update W i x)) (W i) =
      -(ν i : ℝ) * eriMomentν (Function.update ν i (ν i - 1)) μ p q W
        + 2 * p * eriMomentν (Function.update ν i (ν i + 1)) μ p q W := by
    rw [← h_int_FG'_eq, hIBP, h_int_F'G_val]
    ring
  rw [h_deriv_val]
  field_simp [hp.ne']
  ring


/-- Transfer recurrence for the `r₂`-moment (electron 2), with sign `-1/(2q)` on the derivative
(since `∂_{r₂ᵢ} coulomb(r₁,r₂-W) = -∂_{Wᵢ} coulomb(r₁,r₂-W)`). -/
lemma eriMomentν_succ_right (ν μ : Fin 3 → ℕ) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (i : Fin 3) (W : ℝ³) :
    eriMomentν ν (Function.update μ i (μ i + 1)) p q W =
      (μ i : ℝ) / (2 * q) * eriMomentν ν (Function.update μ i (μ i - 1)) p q W
        - (1 / (2 * q))
            * deriv (fun x => eriMomentν ν μ p q (Function.update W i x)) (W i) := by
  -- ## Step 1: the inner `r₂`-integral is the one-electron moment at `r₁ + W`
  have h_coul : ∀ (W' r₁ r₂ : ℝ³), coulomb r₁ (r₂ - W') = coulomb r₂ (r₁ + W') := by
    intro W' r₁ r₂
    show 1 / √(∑ i, (r₁ i - (r₂ - W') i) ^ 2) = 1 / √(∑ i, (r₂ i - (r₁ + W') i) ^ 2)
    refine congr_arg (fun t => 1 / √t) ?_
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply, Pi.add_apply]; ring
  have h_rep : ∀ (μ' : Fin 3 → ℕ) (W' : ℝ³), eriMomentν ν μ' p q W' =
      ∫ r₁, (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        coulombMomentν μ' q (r₁ + W') := by
    intro μ' W'
    unfold eriMomentν coulombMomentν
    refine integral_congr_ae ?_
    filter_upwards with r₁
    rw [show (∫ r₂ : ℝ³, (∏ i, r₁ i ^ ν i) * (∏ i, r₂ i ^ μ' i) *
          Real.exp (-p * ∑ i, (r₁ i) ^ 2) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) *
          coulomb r₁ (r₂ - W')) =
        (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
          (∫ r₂ : ℝ³, (∏ i, r₂ i ^ μ' i) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) *
            coulomb r₁ (r₂ - W')) from by
      rw [show (∫ r₂ : ℝ³, (∏ i, r₁ i ^ ν i) * (∏ i, r₂ i ^ μ' i) *
            Real.exp (-p * ∑ i, (r₁ i) ^ 2) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) *
            coulomb r₁ (r₂ - W')) =
          (∫ r₂ : ℝ³, ((∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2)) *
            ((∏ i, r₂ i ^ μ' i) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) *
              coulomb r₁ (r₂ - W'))) from
        integral_congr_ae (Filter.Eventually.of_forall fun r₂ => by ring), integral_const_mul]]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun r₂ => by
      show (∏ i, r₂ i ^ μ' i) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) * coulomb r₁ (r₂ - W') =
        (∏ i, r₂ i ^ μ' i) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) * coulomb r₂ (r₁ + W')
      rw [h_coul W' r₁ r₂])
  -- ## Step 2: pointwise McMurchie–Davidson recurrence for the inner moment
  have h_pt (r₁ : ℝ³) : coulombMomentν (Function.update μ i (μ i + 1)) q (r₁ + W) =
      (μ i : ℝ) / (2 * q) * coulombMomentν (Function.update μ i (μ i - 1)) q (r₁ + W) -
        (1 / (2 * q)) *
          deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) ((r₁ + W) i) :=
    coulombMomentν_succ μ q hq i (r₁ + W)
  have hexp_sum : ∀ (c : ℝ) (x : ℝ³),
      Real.exp (c * ∑ i, (x i) ^ 2) = ∏ i : Fin 3, Real.exp (c * (x i) ^ 2) := by
    intro c x
    rw [Finset.mul_sum, Real.exp_sum]
  -- ## Step 3: growth constants and the dominating function
  set M : ℕ := (∑ j : Fin 3, (μ j + 1)) + (∑ j : Fin 3, ν j) + 1 with hM
  have hνM : ∀ j : Fin 3, ν j ≤ M := by
    intro j
    have h : ν j ≤ ∑ j : Fin 3, ν j :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [hM]; omega
  have hμM : ∀ j : Fin 3, μ j + 1 ≤ M := by
    intro j
    have h : μ j + 1 ≤ ∑ j : Fin 3, (μ j + 1) :=
      Finset.single_le_sum (f := fun j : Fin 3 => μ j + 1) (fun i _ => Nat.zero_le _)
        (Finset.mem_univ j)
    simp only [hM]; omega
  set KW : ℝ := (∏ j : Fin 3, (2 + |W j|) ^ M) * 2 ^ M with hKW
  have hKW_nn : 0 ≤ KW := by rw [hKW]; positivity
  set Kder : ℝ := (μ i : ℝ) * coulombMomentνGrowth (Function.update μ i (μ i - 1)) q +
      2 * q * coulombMomentνGrowth (Function.update μ i (μ i + 1)) q with hKder
  have hKder_nn : 0 ≤ Kder := by
    rw [hKder]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (coulombMomentνGrowth_nonneg _ _)) (mul_nonneg (by positivity)
      (coulombMomentνGrowth_nonneg _ _))
  set Ca : ℝ := coulombMomentνGrowth (Function.update μ i (μ i + 1)) q * KW with hCa
  set Cb : ℝ := coulombMomentνGrowth (Function.update μ i (μ i - 1)) q * KW with hCb
  set Cμ : ℝ := coulombMomentνGrowth μ q * KW with hCμ
  set Cd : ℝ := Kder * KW with hCd
  have hCa_nonneg : 0 ≤ Ca :=
    mul_nonneg (coulombMomentνGrowth_nonneg _ _) hKW_nn
  set C : ℝ := max (max (max Ca Cb) Cμ) Cd with hC
  have hCa_le : Ca ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCb_le : Cb ≤ C := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCμ_le : Cμ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCd_le : Cd ≤ C := le_max_right _ _
  have hC_nn : 0 ≤ C := le_trans hCa_nonneg hCa_le
  set bnd : ℝ³ → ℝ := fun r₁ =>
      ∏ j : Fin 3, ((1 + |r₁ j|) ^ (2 * M) * Real.exp (-p * (r₁ j) ^ 2)) with hbnd
  have hbnd_nn : ∀ r₁, 0 ≤ bnd r₁ := fun r₁ => by rw [hbnd]; positivity
  have h1d : Integrable (fun x : ℝ => (1 + |x|) ^ (2 * M) * Real.exp (-p * x ^ 2)) volume := by
    have h := integrable_one_add_abs_pow_mul_abs_pow_exp_1d (2 * M) 0 p hp
    simpa using h
  have hbnd_int : Integrable bnd volume := by
    rw [hbnd]
    exact MeasureTheory.Integrable.fintype_prod (ι := Fin 3) (𝕜 := ℝ) (E := ℝ)
      (μ := fun _ => volume) (fun _ => h1d)
  have hbnd_eq : ∀ r₁ : ℝ³, bnd r₁ = (∏ i : Fin 3, (1 + |r₁ i|) ^ M) *
      ((∏ i : Fin 3, (1 + |r₁ i|) ^ M) * Real.exp (-p * ∑ i, (r₁ i) ^ 2)) := by
    intro r₁
    rw [hbnd]
    calc (∏ j : Fin 3, ((1 + |r₁ j|) ^ (2 * M) * Real.exp (-p * (r₁ j) ^ 2)))
        = ∏ j : Fin 3, ((1 + |r₁ j|) ^ M *
            ((1 + |r₁ j|) ^ M * Real.exp (-p * (r₁ j) ^ 2))) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [show 2 * M = M + M from by ring, pow_add]
          ring
      _ = (∏ j : Fin 3, (1 + |r₁ j|) ^ M) *
            ∏ j : Fin 3, ((1 + |r₁ j|) ^ M * Real.exp (-p * (r₁ j) ^ 2)) :=
          Finset.prod_mul_distrib
      _ = (∏ j : Fin 3, (1 + |r₁ j|) ^ M) *
            ((∏ j : Fin 3, (1 + |r₁ j|) ^ M) * ∏ j : Fin 3, Real.exp (-p * (r₁ j) ^ 2)) := by
          rw [Finset.prod_mul_distrib]
      _ = (∏ j : Fin 3, (1 + |r₁ j|) ^ M) *
            ((∏ j : Fin 3, (1 + |r₁ j|) ^ M) * Real.exp (-p * ∑ j, (r₁ j) ^ 2)) := by
          rw [← hexp_sum (-p) r₁]
  have hmeas_deriv : Measurable fun D : ℝ³ =>
      deriv (fun z => coulombMomentν μ q (Function.update D i z)) (D i) := by
    have hfun : (fun D : ℝ³ =>
        deriv (fun z => coulombMomentν μ q (Function.update D i z)) (D i)) =
        fun D : ℝ³ =>
          (μ i : ℝ) * coulombMomentν (Function.update μ i (μ i - 1)) q D -
            2 * q * coulombMomentν (Function.update μ i (μ i + 1)) q D :=
      funext fun D => deriv_coulombMomentν_update_eq μ q hq i D
    rw [hfun]
    exact (((measurable_coulombMomentν _ q).const_mul _).sub
      ((measurable_coulombMomentν _ q).const_mul _))
  -- ## Step 4: pointwise domination of the moment integrands
  have hmoment_le (κ : Fin 3 → ℕ) (hκ : ∀ j, κ j ≤ M) (r₁ : ℝ³) :
      |(∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) * coulombMomentν κ q (r₁ + W)| ≤
        (coulombMomentνGrowth κ q * KW) * bnd r₁ := by
    have hA := prod_abs_pow_le_prod_one_add_abs_pow ν M hνM r₁
    have hB := prod_one_add_abs_add_le κ M hκ r₁ W
    have hg := coulombMomentν_abs_le κ q hq (r₁ + W)
    have hgnn := coulombMomentνGrowth_nonneg κ q
    have hXnn : 0 ≤ ∏ i : Fin 3, (1 + |r₁ i|) ^ M := Finset.prod_nonneg fun i _ => by positivity
    have hEnn : 0 ≤ Real.exp (-p * ∑ i, (r₁ i) ^ 2) := Real.exp_nonneg _
    have hB' : (∏ j : Fin 3, (1 + |(r₁ + W) j|) ^ (κ j)) ≤
        KW * ∏ j : Fin 3, (1 + |r₁ j|) ^ M := by
      refine hB.trans ?_
      rw [hKW]
      refine mul_le_mul_of_nonneg_right ?_ hXnn
      exact le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => by positivity)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    rw [abs_mul, abs_mul, abs_of_nonneg hEnn, Finset.abs_prod]
    simp only [abs_pow]
    calc (∏ i : Fin 3, |r₁ i| ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
          |coulombMomentν κ q (r₁ + W)|
        ≤ (∏ i : Fin 3, |r₁ i| ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
            (coulombMomentνGrowth κ q * ∏ j : Fin 3, (1 + |(r₁ + W) j|) ^ (κ j)) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ (∏ i : Fin 3, (1 + |r₁ i|) ^ M) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
            (coulombMomentνGrowth κ q * (KW * ∏ i : Fin 3, (1 + |r₁ i|) ^ M)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hA hEnn)
            (mul_le_mul_of_nonneg_left hB' hgnn) (by positivity) (by positivity)
      _ = (coulombMomentνGrowth κ q * KW) * bnd r₁ := by
          rw [hbnd_eq r₁]
          ring
  -- ## Step 5: pointwise domination of the derivative integrand
  have hderiv_le (r₁ : ℝ³) :
      |(∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) ((r₁ + W) i)| ≤
        Cd * bnd r₁ := by
    have hA := prod_abs_pow_le_prod_one_add_abs_pow ν M hνM r₁
    have hB := prod_one_add_abs_add_le (fun j => μ j + 1) M hμM r₁ W
    have hg := deriv_coulombMomentν_abs_le μ q hq i (r₁ + W)
    have hXnn : 0 ≤ ∏ i : Fin 3, (1 + |r₁ i|) ^ M := Finset.prod_nonneg fun i _ => by positivity
    have hEnn : 0 ≤ Real.exp (-p * ∑ i, (r₁ i) ^ 2) := Real.exp_nonneg _
    have hB' : (∏ j : Fin 3, (1 + |(r₁ + W) j|) ^ (μ j + 1)) ≤
        KW * ∏ j : Fin 3, (1 + |r₁ j|) ^ M := by
      refine hB.trans ?_
      rw [hKW]
      refine mul_le_mul_of_nonneg_right ?_ hXnn
      exact le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => by positivity)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    rw [abs_mul, abs_mul, abs_of_nonneg hEnn, Finset.abs_prod]
    simp only [abs_pow]
    calc (∏ i : Fin 3, |r₁ i| ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
          |deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) ((r₁ + W) i)|
        ≤ (∏ i : Fin 3, |r₁ i| ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
            (Kder * ∏ j : Fin 3, (1 + |(r₁ + W) j|) ^ (μ j + 1)) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ (∏ i : Fin 3, (1 + |r₁ i|) ^ M) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
            (Kder * (KW * ∏ i : Fin 3, (1 + |r₁ i|) ^ M)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hA hEnn)
            (mul_le_mul_of_nonneg_left hB' hKder_nn) (by positivity) (by positivity)
      _ = Cd * bnd r₁ := by
          rw [hbnd_eq r₁, hCd]
          ring
  -- ## Step 6: integrability of the pieces
  have h_int_moment (κ : Fin 3 → ℕ) (hκ : ∀ j, κ j ≤ M)
      (hCκ : coulombMomentνGrowth κ q * KW ≤ C) :
      Integrable (fun r₁ : ℝ³ => (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        coulombMomentν κ q (r₁ + W)) volume := by
    refine (hbnd_int.const_mul C).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (by fun_prop : Measurable fun r₁ : ℝ³ =>
        (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2)).mul
        ((measurable_coulombMomentν κ q).comp (by fun_prop : Measurable fun r₁ : ℝ³ => r₁ + W))
    · filter_upwards with r₁
      exact (hmoment_le κ hκ r₁).trans (mul_le_mul_of_nonneg_right hCκ (hbnd_nn r₁))
  have h_int_deriv :
      Integrable (fun r₁ : ℝ³ => (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) ((r₁ + W) i))
        volume := by
    refine (hbnd_int.const_mul C).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (by fun_prop : Measurable fun r₁ : ℝ³ =>
        (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2)).mul
        (hmeas_deriv.comp (by fun_prop : Measurable fun r₁ : ℝ³ => r₁ + W))
    · filter_upwards with r₁
      exact (hderiv_le r₁).trans (mul_le_mul_of_nonneg_right hCd_le (hbnd_nn r₁))
  -- ## Step 7: the derivative identity by dominated differentiation
  have h_hasDerivAt : HasDerivAt (fun y => ∫ r₁, (∏ i, r₁ i ^ ν i) *
        Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        coulombMomentν μ q (Function.update (r₁ + W) i (r₁ i + y)))
      (∫ r₁, (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) ((r₁ + W) i))
      (W i) := by
    have hderiv_ball (y : ℝ) (hy : y ∈ Metric.ball (W i) 1) (r₁ : ℝ³) :
        |deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) (r₁ i + y)| ≤
          Kder * KW * ∏ j : Fin 3, (1 + |r₁ j|) ^ M := by
      have hD : deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) (r₁ i + y) =
          deriv (fun z => coulombMomentν μ q
            (Function.update (Function.update (r₁ + W) i (r₁ i + y)) i z))
            ((Function.update (r₁ + W) i (r₁ i + y)) i) := by
        rw [Function.update_self]
        congr 1
        funext z
        rw [show Function.update (Function.update (r₁ + W) i (r₁ i + y)) i z =
          Function.update (r₁ + W) i z from by
            by_cases hz : z = i <;> simp [hz]]
      rw [hD, hKder]
      have hg := deriv_coulombMomentν_abs_le μ q hq i (Function.update (r₁ + W) i (r₁ i + y))
      have hy' : |r₁ i + y| ≤ |r₁ i + W i| + 1 := by
        have h2 := Metric.mem_ball.mp hy
        rw [Real.dist_eq] at h2
        have h4 := abs_add_le (r₁ i + W i) (y - W i)
        have h5 : r₁ i + W i + (y - W i) = r₁ i + y := by ring
        rw [h5] at h4
        linarith [h2.le]
      have hfac : ∀ j : Fin 3,
          (1 + |Function.update (r₁ + W) i (r₁ i + y) j|) ^ (μ j + 1) ≤
            2 ^ (μ j + 1) * (1 + |r₁ j + W j|) ^ (μ j + 1) := by
        intro j
        have h1 : 1 + |Function.update (r₁ + W) i (r₁ i + y) j| ≤ 2 * (1 + |r₁ j + W j|) := by
          by_cases hj : j = i
          · rw [hj, Function.update_self]
            linarith [hy', abs_nonneg (r₁ i + W i)]
          · rw [Function.update_of_ne hj]
            simp only [Pi.add_apply]
            linarith [abs_nonneg (r₁ j + W j)]
        calc (1 + |Function.update (r₁ + W) i (r₁ i + y) j|) ^ (μ j + 1)
            ≤ (2 * (1 + |r₁ j + W j|)) ^ (μ j + 1) := pow_le_pow_left₀ (by positivity) h1 _
          _ = 2 ^ (μ j + 1) * (1 + |r₁ j + W j|) ^ (μ j + 1) := mul_pow _ _ _
      have h2M : (∏ j : Fin 3, (2 : ℝ) ^ (μ j + 1)) ≤ (2 : ℝ) ^ M := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ (by norm_num) (by simp only [hM]; omega)
      have hmain : (∏ j : Fin 3,
            (1 + |Function.update (r₁ + W) i (r₁ i + y) j|) ^ (μ j + 1)) ≤
          KW * ∏ j : Fin 3, (1 + |r₁ j|) ^ M := by
        refine (Finset.prod_le_prod (fun j _ => by positivity) fun j _ => hfac j).trans ?_
        rw [Finset.prod_mul_distrib]
        refine (mul_le_mul (a := ∏ j : Fin 3, 2 ^ (μ j + 1)) (b := 2 ^ M)
          (c := ∏ j : Fin 3, (1 + |r₁ j + W j|) ^ (μ j + 1))
          (d := (∏ j : Fin 3, (2 + |W j|) ^ M) * ∏ j : Fin 3, (1 + |r₁ j|) ^ M)
          h2M (prod_one_add_abs_add_le (fun j => μ j + 1) M hμM r₁ W)
          (by positivity) (by positivity)).trans_eq ?_
        rw [hKW]
        ring
      refine hg.trans ?_
      have hKnn : (0 : ℝ) ≤ (μ i : ℝ) * coulombMomentνGrowth (Function.update μ i (μ i - 1)) q +
          2 * q * coulombMomentνGrowth (Function.update μ i (μ i + 1)) q := by positivity
      rw [show ((μ i : ℝ) * coulombMomentνGrowth (Function.update μ i (μ i - 1)) q +
            2 * q * coulombMomentνGrowth (Function.update μ i (μ i + 1)) q) * KW *
            ∏ j : Fin 3, (1 + |r₁ j|) ^ M =
          ((μ i : ℝ) * coulombMomentνGrowth (Function.update μ i (μ i - 1)) q +
            2 * q * coulombMomentνGrowth (Function.update μ i (μ i + 1)) q) *
            (KW * ∏ j : Fin 3, (1 + |r₁ j|) ^ M) from mul_assoc _ _ _]
      exact mul_le_mul_of_nonneg_left hmain hKnn
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (volume : Measure ℝ³)) (x₀ := W i) (s := Metric.ball (W i) 1)
      (F := fun y r₁ => (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        coulombMomentν μ q (Function.update (r₁ + W) i (r₁ i + y)))
      (F' := fun y r₁ => (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) (r₁ i + y))
      (bound := fun r₁ => C * bnd r₁) (Metric.ball_mem_nhds (W i) one_pos)
      ?hF_meas ?hF_int ?hF'_meas ?h_bound (hbnd_int.const_mul C) ?h_diff).2
    · -- `hF_meas`
      refine Filter.Eventually.of_forall fun y => ?_
      refine Measurable.aestronglyMeasurable ((by fun_prop : Measurable fun r₁ : ℝ³ =>
        (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2)).mul ?_)
      refine (measurable_coulombMomentν μ q).comp ?_
      rw [measurable_pi_iff]
      intro j
      by_cases hj : j = i
      · rw [hj]; simp only [Function.update_self]; fun_prop
      · simp only [Function.update_of_ne hj]; fun_prop
    · -- `hF_int`
      have hfun : (fun r₁ : ℝ³ => (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
          coulombMomentν μ q (Function.update (r₁ + W) i (r₁ i + W i))) =
          (fun r₁ : ℝ³ => (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
            coulombMomentν μ q (r₁ + W)) := by
        funext r₁
        have h : Function.update (r₁ + W) i (r₁ i + W i) = r₁ + W := by
          rw [show r₁ i + W i = (r₁ + W) i from rfl, Function.update_eq_self]
        rw [h]
      rw [hfun]
      exact h_int_moment μ (fun j => by have := hμM j; omega) hCμ_le
    · -- `hF'_meas`
      refine Measurable.aestronglyMeasurable ?_
      exact (by fun_prop : Measurable fun r₁ : ℝ³ =>
        (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2)).mul
        (hmeas_deriv.comp (by fun_prop : Measurable fun r₁ : ℝ³ => r₁ + W))
    · -- `h_bound`
      refine Filter.Eventually.of_forall fun r₁ => ?_
      intro y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _), Finset.abs_prod]
      simp only [abs_pow]
      have hA := prod_abs_pow_le_prod_one_add_abs_pow ν M hνM r₁
      have hXnn : 0 ≤ ∏ i : Fin 3, (1 + |r₁ i|) ^ M := Finset.prod_nonneg fun i _ => by positivity
      have hEnn : 0 ≤ Real.exp (-p * ∑ i, (r₁ i) ^ 2) := Real.exp_nonneg _
      calc (∏ i : Fin 3, |r₁ i| ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
            |deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) (r₁ i + y)|
          ≤ (∏ i : Fin 3, |r₁ i| ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
              (Kder * KW * ∏ j : Fin 3, (1 + |r₁ j|) ^ M) :=
            mul_le_mul_of_nonneg_left (hderiv_ball y hy r₁) (by positivity)
        _ ≤ (∏ i : Fin 3, (1 + |r₁ i|) ^ M) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
              (Kder * KW * ∏ i : Fin 3, (1 + |r₁ i|) ^ M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hEnn) (by positivity)
        _ ≤ C * bnd r₁ := by
            have hCK : Kder * KW ≤ C := by rw [← hCd]; exact hCd_le
            rw [hbnd_eq r₁]
            have h1 : (∏ i : Fin 3, (1 + |r₁ i|) ^ M) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
                  (Kder * KW * ∏ i : Fin 3, (1 + |r₁ i|) ^ M) =
                (Kder * KW) * ((∏ i : Fin 3, (1 + |r₁ i|) ^ M) *
                  ((∏ i : Fin 3, (1 + |r₁ i|) ^ M) * Real.exp (-p * ∑ i, (r₁ i) ^ 2))) := by
              ring
            rw [h1]
            exact mul_le_mul_of_nonneg_right hCK (by positivity)
    · -- `h_diff`
      refine Filter.Eventually.of_forall fun r₁ => ?_
      intro y hy
      have h2 : HasDerivAt (fun z : ℝ => coulombMomentν μ q (Function.update (r₁ + W) i z))
          (deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) (r₁ i + y))
          (r₁ i + y) := by
        have hD : ∀ z : ℝ, Function.update (Function.update (r₁ + W) i (r₁ i + y)) i z =
            Function.update (r₁ + W) i z := by
          intro z
          funext j
          by_cases hj : j = i
          · rw [hj, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hj, Function.update_of_ne hj, Function.update_of_ne hj]
        have h := hasDerivAt_coulombMomentν μ q hq i (Function.update (r₁ + W) i (r₁ i + y))
        simp only [hD, Function.update_self] at h
        rw [h.deriv]
        exact h
      have h1 : HasDerivAt (fun y : ℝ => r₁ i + y) 1 y := by
        simpa using (hasDerivAt_id y).const_add (r₁ i)
      have hcomp := h2.comp y h1
      have hfin := hcomp.const_mul ((∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2))
      refine hfin.congr_deriv ?_
      ring
  -- ## Step 8: identify the derivative of `eriMomentν` with the integral of Step 7
  have h_deriv_eq : deriv (fun x => eriMomentν ν μ p q (Function.update W i x)) (W i) =
      ∫ r₁, (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) ((r₁ + W) i) := by
    have hfun : (fun x => eriMomentν ν μ p q (Function.update W i x)) =
        fun y => ∫ r₁, (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
          coulombMomentν μ q (Function.update (r₁ + W) i (r₁ i + y)) := by
      funext y
      rw [h_rep μ (Function.update W i y)]
      refine integral_congr_ae ?_
      filter_upwards with r₁
      congr 2
      funext j
      by_cases hj : j = i
      · rw [hj]; simp only [Pi.add_apply, Function.update_self]
      · simp only [Pi.add_apply, Function.update_of_ne hj]
    rw [hfun]
    exact h_hasDerivAt.deriv
  -- ## Step 9: assemble
  have hκb : ∀ j : Fin 3, (Function.update μ i (μ i - 1)) j ≤ M := by
    intro j
    by_cases hj : j = i
    · rw [hj, Function.update_self]; have := hμM i; omega
    · rw [Function.update_of_ne hj]; have := hμM j; omega
  calc eriMomentν ν (Function.update μ i (μ i + 1)) p q W
      = ∫ r₁, (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
          coulombMomentν (Function.update μ i (μ i + 1)) q (r₁ + W) := h_rep _ W
    _ = ∫ r₁, (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
          ((μ i : ℝ) / (2 * q) * coulombMomentν (Function.update μ i (μ i - 1)) q (r₁ + W) -
            (1 / (2 * q)) * deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z))
              ((r₁ + W) i)) := by
        refine integral_congr_ae ?_
        filter_upwards with r₁
        rw [h_pt r₁]
    _ = (μ i : ℝ) / (2 * q) * (∫ r₁, (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
            coulombMomentν (Function.update μ i (μ i - 1)) q (r₁ + W)) -
          (1 / (2 * q)) * (∫ r₁, (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
            deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z)) ((r₁ + W) i)) := by
        rw [show (∫ r₁, (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
              ((μ i : ℝ) / (2 * q) * coulombMomentν (Function.update μ i (μ i - 1)) q (r₁ + W) -
                (1 / (2 * q)) * deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z))
                  ((r₁ + W) i))) =
            (∫ r₁, ((μ i : ℝ) / (2 * q) * ((∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
                coulombMomentν (Function.update μ i (μ i - 1)) q (r₁ + W)) -
              (1 / (2 * q)) * ((∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
                deriv (fun z => coulombMomentν μ q (Function.update (r₁ + W) i z))
                  ((r₁ + W) i)))) from
          integral_congr_ae (Filter.Eventually.of_forall fun r₁ => by ring),
          integral_sub ((h_int_moment _ hκb hCb_le).const_mul _) (h_int_deriv.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = (μ i : ℝ) / (2 * q) * eriMomentν ν (Function.update μ i (μ i - 1)) p q W -
          (1 / (2 * q)) * deriv (fun x => eriMomentν ν μ p q (Function.update W i x)) (W i) := by
        rw [← h_rep (Function.update μ i (μ i - 1)) W, h_deriv_eq]

/-! ### Integrability of the ERI expansion terms -/

/-- One-dimensional polynomial-Gaussian bound: `|x|^k · exp(-c·x²) ≤ k! · exp(1/(4c))`
for `c > 0`, from `x^k/k! ≤ exp x` and completing the square. -/
private lemma abs_pow_mul_exp_neg_mul_sq_le (k : ℕ) (c : ℝ) (hc : 0 < c) (x : ℝ) :
    |x| ^ k * Real.exp (-c * x ^ 2) ≤ (k.factorial : ℝ) * Real.exp (1 / (4 * c)) := by
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hdiv : |x| ^ k / (k.factorial : ℝ) ≤ Real.exp |x| :=
    Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k
  have hexp : |x| - c * x ^ 2 ≤ 1 / (4 * c) := by
    have h1 : 0 ≤ (2 * c * |x| - 1) ^ 2 := sq_nonneg _
    have h2 : (2 * c * |x| - 1) ^ 2 = 4 * c ^ 2 * x ^ 2 - 4 * c * |x| + 1 := by
      rw [show (2 * c * |x| - 1) ^ 2 = 4 * c ^ 2 * |x| ^ 2 - 4 * c * |x| + 1 by ring,
        sq_abs]
    have h3 : 4 * c * (|x| - c * x ^ 2) ≤ 1 := by nlinarith [h1, h2]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * c)]
    nlinarith [h3]
  calc |x| ^ k * Real.exp (-c * x ^ 2)
      = (k.factorial : ℝ) * ((|x| ^ k / k.factorial) * Real.exp (-c * x ^ 2)) := by
        field_simp
    _ ≤ (k.factorial : ℝ) * (Real.exp |x| * Real.exp (-c * x ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)) hfact_pos.le
    _ = (k.factorial : ℝ) * Real.exp (|x| - c * x ^ 2) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ (k.factorial : ℝ) * Real.exp (1 / (4 * c)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hfact_pos.le

/-- Joint integrability on `ℝ³ × ℝ` of a polynomial-Gaussian factor in `r` times the
Coulomb–Gaussian indicator factor: dominated by `integrable_prod_gaussian_coulomb` with
exponent `γ/2`, the polynomial factor being bounded against the extra Gaussian decay. -/
private lemma integrable_prod_poly_gaussian_coulomb (ν : Fin 3 → ℕ) (γ : ℝ) (hγ : 0 < γ)
    (D : ℝ³) :
    Integrable (Function.uncurry (fun (r : ℝ³) (t : ℝ) =>
      (∏ i : Fin 3, |r i| ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
        ((Ioi (0 : ℝ)).indicator
          (fun t' : ℝ => Real.exp (-(∑ i, (r i - D i) ^ 2) * t' ^ 2)) t)))
      (volume.prod volume) := by
  set c : ℝ := γ / 2 with hc_def
  have hc : 0 < c := by rw [hc_def]; linarith
  have hγ_eq : γ = 2 * c := by rw [hc_def]; ring
  have hG := integrable_prod_gaussian_coulomb c hc D
  set B : ℝ := ∏ i : Fin 3, ((ν i).factorial : ℝ) * Real.exp (1 / (4 * c)) with hB_def
  have hbound : ∀ᵐ z ∂(volume.prod volume),
      ‖Function.uncurry (fun (r : ℝ³) (t : ℝ) =>
        (∏ i : Fin 3, |r i| ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
          ((Ioi (0 : ℝ)).indicator
            (fun t' : ℝ => Real.exp (-(∑ i, (r i - D i) ^ 2) * t' ^ 2)) t)) z‖ ≤
      B * Function.uncurry (fun (r : ℝ³) (t : ℝ) =>
        Real.exp (-c * ∑ i, (r i) ^ 2) *
          ((Ioi (0 : ℝ)).indicator
            (fun t' : ℝ => Real.exp (-(∑ i, (r i - D i) ^ 2) * t' ^ 2)) t)) z := by
    filter_upwards with z
    rcases z with ⟨r, t⟩
    simp only [Function.uncurry_apply_pair]
    set P : ℝ := (∏ i : Fin 3, |r i| ^ ν i) * Real.exp (-c * ∑ i, (r i) ^ 2) with hP_def
    have hP_le : P ≤ B := by
      rw [hP_def, hB_def]
      calc (∏ i : Fin 3, |r i| ^ ν i) * Real.exp (-c * ∑ i, (r i) ^ 2)
          = ∏ i : Fin 3, (|r i| ^ ν i * Real.exp (-c * (r i) ^ 2)) := by
            rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
        _ ≤ ∏ i : Fin 3, ((ν i).factorial : ℝ) * Real.exp (1 / (4 * c)) :=
            Finset.prod_le_prod (fun i _ => by positivity)
              (fun i _ => abs_pow_mul_exp_neg_mul_sq_le (ν i) c hc (r i))
    have hprod_nn : 0 ≤ ∏ i : Fin 3, |r i| ^ ν i := Finset.prod_nonneg fun _ _ => by positivity
    have hind_nn : 0 ≤ (Ioi (0 : ℝ)).indicator
        (fun t' : ℝ => Real.exp (-(∑ i, (r i - D i) ^ 2) * t' ^ 2)) t :=
      Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) t
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hprod_nn,
      abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hind_nn]
    calc (∏ i : Fin 3, |r i| ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
          (Ioi (0 : ℝ)).indicator
            (fun t' : ℝ => Real.exp (-(∑ i, (r i - D i) ^ 2) * t' ^ 2)) t
        = P * (Real.exp (-c * ∑ i, (r i) ^ 2) *
            (Ioi (0 : ℝ)).indicator
              (fun t' : ℝ => Real.exp (-(∑ i, (r i - D i) ^ 2) * t' ^ 2)) t) := by
          rw [hγ_eq, hP_def,
            show -(2 * c) * ∑ i, (r i) ^ 2 =
              -c * ∑ i, (r i) ^ 2 + -c * ∑ i, (r i) ^ 2 by ring, Real.exp_add]
          ring
      _ ≤ B * (Real.exp (-c * ∑ i, (r i) ^ 2) *
            (Ioi (0 : ℝ)).indicator
              (fun t' : ℝ => Real.exp (-(∑ i, (r i - D i) ^ 2) * t' ^ 2)) t) :=
          mul_le_mul_of_nonneg_right hP_le (by positivity)
  refine (hG.const_mul B).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    refine Measurable.mul ?_ ?_
    · fun_prop
    · exact Measurable.indicator (by fun_prop) (measurable_snd measurableSet_Ioi)
  · simpa only [smul_eq_mul] using hbound

/-- The polynomial–Gaussian–Coulomb integrand `∏ᵢ rᵢ^νᵢ · exp(-γ‖r‖²) · coulomb r D` is
integrable for `0 < γ`: its absolute value agrees almost everywhere with `(2/√π)` times the
`t`-partial integral of the jointly integrable function of
`integrable_prod_poly_gaussian_coulomb` (via `Integrable.integral_prod_left` and the AE Coulomb
representation `coulomb_eq_integral_ae`). -/
private lemma integrable_poly_gauss_coulomb (ν : Fin 3 → ℕ) (γ : ℝ) (hγ : 0 < γ) (D : ℝ³) :
    Integrable (fun r : ℝ³ => (∏ i : Fin 3, r i ^ ν i) *
      Real.exp (-γ * ∑ i, (r i) ^ 2) * coulomb r D) volume := by
  have hF := integrable_prod_poly_gaussian_coulomb ν γ hγ D
  set F : ℝ³ × ℝ → ℝ := Function.uncurry (fun (r : ℝ³) (t : ℝ) =>
      (∏ i : Fin 3, |r i| ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
        ((Ioi (0 : ℝ)).indicator
          (fun t' : ℝ => Real.exp (-(∑ i, (r i - D i) ^ 2) * t' ^ 2)) t)) with hF_def
  have hG_int : Integrable (fun r : ℝ³ => (2 / Real.sqrt π) * ∫ t : ℝ, F (r, t)) volume :=
    hF.integral_prod_left.const_mul _
  have hcoul_meas : Measurable fun r : ℝ³ => coulomb r D :=
    measurable_const.div (Real.continuous_sqrt.comp (by fun_prop)).measurable
  refine hG_int.mono' ((by fun_prop : Measurable fun r : ℝ³ => (∏ i : Fin 3, r i ^ ν i) *
    Real.exp (-γ * ∑ i, (r i) ^ 2)).mul hcoul_meas |>.aestronglyMeasurable) ?_
  filter_upwards [coulomb_eq_integral_ae D] with r hr
  rw [Real.norm_eq_abs]
  have hcoul_nn : (0 : ℝ) ≤ coulomb r D := by
    show (0 : ℝ) ≤ 1 / Real.sqrt _; positivity
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hcoul_nn,
    Finset.abs_prod]
  have hp : (∏ i : Fin 3, |(r i) ^ ν i|) = ∏ i : Fin 3, |r i| ^ ν i :=
    Finset.prod_congr rfl (fun i _ => abs_pow (r i) (ν i))
  rw [hp, hr]
  refine le_of_eq ?_
  calc (∏ i : Fin 3, |r i| ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
          ((2 / Real.sqrt π) *
            ∫ t in Ioi (0 : ℝ), Real.exp (-(∑ i, (r i - D i) ^ 2) * t ^ 2))
      = (2 / Real.sqrt π) * ((∏ i : Fin 3, |r i| ^ ν i) *
          Real.exp (-γ * ∑ i, (r i) ^ 2) *
            ∫ t in Ioi (0 : ℝ), Real.exp (-(∑ i, (r i - D i) ^ 2) * t ^ 2)) := by ring
    _ = (2 / Real.sqrt π) * ∫ t : ℝ, F (r, t) := by
        congr 1
        rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
        simp only [hF_def, Function.uncurry_apply_pair]
        by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [Set.indicator, ht]

/-- Integrability of `∏ᵢ rᵢ^νᵢ · exp(-p‖r‖²) · coulombMomentν μ q (r + W)`: the polynomial-Gaussian
is dominated coordinatewise by `(1+|rᵢ|)^(2M)·exp(-p·rᵢ²)` (integrable) and the moment grows at
most polynomially by `coulombMomentν_abs_le`. -/
private lemma integrable_poly_gauss_coulombMomentν (ν μ : Fin 3 → ℕ) (p q : ℝ)
    (hp : 0 < p) (hq : 0 < q) (W : ℝ³) :
    Integrable (fun r : ℝ³ => (∏ i, r i ^ ν i) * Real.exp (-p * ∑ i, (r i) ^ 2) *
      coulombMomentν μ q (r + W)) volume := by
  set M : ℕ := (∑ j : Fin 3, ν j) + (∑ j : Fin 3, μ j) + 1 with hM
  have hνM : ∀ j : Fin 3, ν j ≤ M := by
    intro j
    have h : ν j ≤ ∑ j : Fin 3, ν j :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [hM]; omega
  have hμM : ∀ j : Fin 3, μ j ≤ M := by
    intro j
    have h : μ j ≤ ∑ j : Fin 3, μ j :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [hM]; omega
  set KW : ℝ := (∏ j : Fin 3, (2 + |W j|) ^ M) * 2 ^ M with hKW
  have hKW_nn : 0 ≤ KW := by rw [hKW]; positivity
  set C : ℝ := coulombMomentνGrowth μ q * KW with hC
  set bnd : ℝ³ → ℝ := fun r => ∏ j : Fin 3, ((1 + |r j|) ^ (2 * M) * Real.exp (-p * (r j) ^ 2))
    with hbnd
  have hbnd_nn : ∀ r, 0 ≤ bnd r := fun r => by rw [hbnd]; positivity
  have h1d : Integrable (fun x : ℝ => (1 + |x|) ^ (2 * M) * Real.exp (-p * x ^ 2)) volume := by
    have h := integrable_one_add_abs_pow_mul_abs_pow_exp_1d (2 * M) 0 p hp
    simpa using h
  have hbnd_int : Integrable bnd volume := by
    rw [hbnd]
    exact MeasureTheory.Integrable.fintype_prod (ι := Fin 3) (𝕜 := ℝ) (E := ℝ)
      (μ := fun _ => volume) (fun _ => h1d)
  have hbnd_eq : ∀ r : ℝ³, bnd r = (∏ i : Fin 3, (1 + |r i|) ^ M) *
      ((∏ i : Fin 3, (1 + |r i|) ^ M) * Real.exp (-p * ∑ i, (r i) ^ 2)) := by
    intro r
    rw [hbnd]
    calc (∏ j : Fin 3, ((1 + |r j|) ^ (2 * M) * Real.exp (-p * (r j) ^ 2)))
        = ∏ j : Fin 3, ((1 + |r j|) ^ M *
            ((1 + |r j|) ^ M * Real.exp (-p * (r j) ^ 2))) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [show 2 * M = M + M from by ring, pow_add]
          ring
      _ = (∏ j : Fin 3, (1 + |r j|) ^ M) *
            ∏ j : Fin 3, ((1 + |r j|) ^ M * Real.exp (-p * (r j) ^ 2)) :=
          Finset.prod_mul_distrib
      _ = (∏ j : Fin 3, (1 + |r j|) ^ M) *
            ((∏ j : Fin 3, (1 + |r j|) ^ M) * ∏ j : Fin 3, Real.exp (-p * (r j) ^ 2)) := by
          rw [Finset.prod_mul_distrib]
      _ = (∏ j : Fin 3, (1 + |r j|) ^ M) *
            ((∏ j : Fin 3, (1 + |r j|) ^ M) * Real.exp (-p * ∑ j, (r j) ^ 2)) := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum]
  have hle (r : ℝ³) :
      ‖(∏ i, r i ^ ν i) * Real.exp (-p * ∑ i, (r i) ^ 2) *
        coulombMomentν μ q (r + W)‖ ≤ C * bnd r := by
    have hA := prod_abs_pow_le_prod_one_add_abs_pow ν M hνM r
    have hB := prod_one_add_abs_add_le μ M hμM r W
    have hg := coulombMomentν_abs_le μ q hq (r + W)
    have hgnn := coulombMomentνGrowth_nonneg μ q
    have hXnn : 0 ≤ ∏ i : Fin 3, (1 + |r i|) ^ M := Finset.prod_nonneg fun i _ => by positivity
    have hEnn : 0 ≤ Real.exp (-p * ∑ i, (r i) ^ 2) := Real.exp_nonneg _
    have hB' : (∏ j : Fin 3, (1 + |(r + W) j|) ^ (μ j)) ≤
        KW * ∏ j : Fin 3, (1 + |r j|) ^ M := by
      refine hB.trans ?_
      rw [hKW]
      refine mul_le_mul_of_nonneg_right ?_ hXnn
      exact le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => by positivity)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hEnn, Finset.abs_prod]
    simp only [abs_pow]
    calc (∏ i : Fin 3, |r i| ^ ν i) * Real.exp (-p * ∑ i, (r i) ^ 2) *
          |coulombMomentν μ q (r + W)|
        ≤ (∏ i : Fin 3, |r i| ^ ν i) * Real.exp (-p * ∑ i, (r i) ^ 2) *
            (coulombMomentνGrowth μ q * ∏ j : Fin 3, (1 + |(r + W) j|) ^ (μ j)) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ (∏ i : Fin 3, (1 + |r i|) ^ M) * Real.exp (-p * ∑ i, (r i) ^ 2) *
            (coulombMomentνGrowth μ q * (KW * ∏ i : Fin 3, (1 + |r i|) ^ M)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hA hEnn)
            (mul_le_mul_of_nonneg_left hB' hgnn) (by positivity) (by positivity)
      _ = C * bnd r := by
          rw [hbnd_eq r, hC]
          ring
  refine (hbnd_int.const_mul C).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact ((by fun_prop : Measurable fun r : ℝ³ =>
      (∏ i, r i ^ ν i) * Real.exp (-p * ∑ i, (r i) ^ 2)).mul
      ((measurable_coulombMomentν μ q).comp (by fun_prop : Measurable fun r : ℝ³ => r + W)))
  · filter_upwards with r
    exact hle r

/-- The two-electron moment as an outer integral of the one-electron Coulomb moment:
`eriMomentν ν μ p q W = ∫ r₁, ∏ᵢr₁ᵢ^νᵢ · exp(-p‖r₁‖²) · coulombMomentν μ q (r₁ + W)`,
by pulling the constants out of the inner integral (no integrability needed). -/
private lemma eriMomentν_eq_integral_coulombMomentν (ν μ : Fin 3 → ℕ) (p q : ℝ) (W : ℝ³) :
    eriMomentν ν μ p q W =
      ∫ r₁, (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        coulombMomentν μ q (r₁ + W) := by
  have h_coul : ∀ (r₁ r₂ : ℝ³), coulomb r₁ (r₂ - W) = coulomb r₂ (r₁ + W) := by
    intro r₁ r₂
    show 1 / √(∑ i, (r₁ i - (r₂ - W) i) ^ 2) = 1 / √(∑ i, (r₂ i - (r₁ + W) i) ^ 2)
    refine congr_arg (fun t => 1 / √t) ?_
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply, Pi.add_apply]; ring
  unfold eriMomentν coulombMomentν
  refine integral_congr_ae ?_
  filter_upwards with r₁
  rw [show (∫ r₂ : ℝ³, (∏ i, r₁ i ^ ν i) * (∏ i, r₂ i ^ μ i) *
        Real.exp (-p * ∑ i, (r₁ i) ^ 2) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) *
        coulomb r₁ (r₂ - W)) =
      (∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2) *
        (∫ r₂ : ℝ³, (∏ i, r₂ i ^ μ i) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) *
          coulomb r₁ (r₂ - W)) from by
    rw [show (∫ r₂ : ℝ³, (∏ i, r₁ i ^ ν i) * (∏ i, r₂ i ^ μ i) *
          Real.exp (-p * ∑ i, (r₁ i) ^ 2) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) *
          coulomb r₁ (r₂ - W)) =
        (∫ r₂ : ℝ³, ((∏ i, r₁ i ^ ν i) * Real.exp (-p * ∑ i, (r₁ i) ^ 2)) *
          ((∏ i, r₂ i ^ μ i) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) *
            coulomb r₁ (r₂ - W))) from
      integral_congr_ae (Filter.Eventually.of_forall fun r₂ => by ring),
      integral_const_mul]]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun r₂ => by
    show (∏ i, r₂ i ^ μ i) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) * coulomb r₁ (r₂ - W) =
      (∏ i, r₂ i ^ μ i) * Real.exp (-q * ∑ i, (r₂ i) ^ 2) * coulomb r₂ (r₁ + W)
    rw [h_coul r₁ r₂])

/-- Closed form of the two-electron repulsion integral for four primitive GTOs of general angular
momentum. Both bra and ket are localized by the Gaussian product theorem (centers `P`, `Q`), the
surviving polynomials binomial-expand into a finite sum of two-electron Coulomb moments
`eriMomentν` at separation `W = P - Q`, with prefactors `K₁·K₂`. At zero angular momentum the sum
collapses to the base moment and this reproduces `electronRepulsion_primitiveGTO_s`. -/
theorem electronRepulsion_primitiveGTO (α₁ α₂ α₃ α₄ : ℝ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    (R₁ R₂ R₃ R₄ : ℝ³) (l₁ l₂ l₃ l₄ : Fin 3 → ℕ) :
    let P : ℝ³ := gaussianProductCenter α₁ α₂ R₁ R₂
    let Q : ℝ³ := gaussianProductCenter α₃ α₄ R₃ R₄
    let pp : ℝ := α₁ + α₂
    let qq : ℝ := α₃ + α₄
    electronRepulsion (primitiveGTO α₁ R₁ l₁) (primitiveGTO α₂ R₂ l₂)
        (primitiveGTO α₃ R₃ l₃) (primitiveGTO α₄ R₄ l₄) =
      Real.exp (-(α₁ * α₂) / pp * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) *
        Real.exp (-(α₃ * α₄) / qq * ∑ i : Fin 3, (R₃ i - R₄ i) ^ 2) *
        (∑ a ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (l₁ i + 1)),
          ∑ b ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (l₂ i + 1)),
            ∑ c ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (l₃ i + 1)),
              ∑ d ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (l₄ i + 1)),
                (∏ i : Fin 3,
                  ((l₁ i).choose (a i) : ℝ) * ((l₂ i).choose (b i) : ℝ) *
                    ((l₃ i).choose (c i) : ℝ) * ((l₄ i).choose (d i) : ℝ) *
                    (P i - R₁ i) ^ (l₁ i - a i) * (Q i - R₃ i) ^ (l₃ i - c i) *
                    (P i - R₂ i) ^ (l₂ i - b i) * (Q i - R₄ i) ^ (l₄ i - d i)) *
                  eriMomentν (fun i : Fin 3 => a i + b i) (fun i : Fin 3 => c i + d i) pp qq (P - Q)) := by
  intro P Q pp qq
  have hpp_val : pp = α₁ + α₂ := rfl
  have hqq_val : qq = α₃ + α₄ := rfl
  have hP_val : P = fun i => (α₁ * R₁ i + α₂ * R₂ i) / (α₁ + α₂) := rfl
  have hQ_val : Q = fun i => (α₃ * R₃ i + α₄ * R₄ i) / (α₃ + α₄) := rfl
  have hpp_pos : 0 < pp := by rw [hpp_val]; linarith
  have hqq_pos : 0 < qq := by rw [hqq_val]; linarith
  -- Abbreviations
  set K₁ : ℝ := Real.exp (-(α₁ * α₂) / pp * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) with hK1
  set K₂ : ℝ := Real.exp (-(α₃ * α₄) / qq * ∑ i : Fin 3, (R₃ i - R₄ i) ^ 2) with hK2
  set poly₁ : ℝ³ → ℝ := fun r => ∏ i : Fin 3, (r i - R₁ i) ^ l₁ i * (r i - R₂ i) ^ l₂ i with hp1
  set poly₂ : ℝ³ → ℝ := fun r => ∏ i : Fin 3, (r i - R₃ i) ^ l₃ i * (r i - R₄ i) ^ l₄ i with hp2
  set e1 : ℝ³ → ℝ := fun r => Real.exp (-pp * ∑ i : Fin 3, (r i - P i) ^ 2) with he1
  set e2 : ℝ³ → ℝ := fun r => Real.exp (-qq * ∑ i : Fin 3, (r i - Q i) ^ 2) with he2
  set W : ℝ³ := P - Q with hW
  set bp : ℝ³ → ℝ :=
    fun x => ∏ i : Fin 3, (x i + (P i - R₁ i)) ^ l₁ i * (x i + (P i - R₂ i)) ^ l₂ i with hbp
  set kp : ℝ³ → ℝ :=
    fun y => ∏ i : Fin 3, (y i + (Q i - R₃ i)) ^ l₃ i * (y i + (Q i - R₄ i)) ^ l₄ i with hkp
  set E1 : ℝ³ → ℝ := fun x => Real.exp (-pp * ∑ i : Fin 3, (x i) ^ 2) with hE1
  set E2 : ℝ³ → ℝ := fun y => Real.exp (-qq * ∑ i : Fin 3, (y i) ^ 2) with hE2
  set D : ℝ := ∫ x : ℝ³, (bp x * E1 x) *
      (∫ y : ℝ³, coulomb (x + W) y * (kp y * E2 y)) with hD
  set S : ℝ := ∑ a ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (l₁ i + 1)),
          ∑ b ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (l₂ i + 1)),
            ∑ c ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (l₃ i + 1)),
              ∑ d ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (l₄ i + 1)),
                (∏ i : Fin 3,
                  ((l₁ i).choose (a i) : ℝ) * ((l₂ i).choose (b i) : ℝ) *
                    ((l₃ i).choose (c i) : ℝ) * ((l₄ i).choose (d i) : ℝ) *
                    (P i - R₁ i) ^ (l₁ i - a i) * (Q i - R₃ i) ^ (l₃ i - c i) *
                    (P i - R₂ i) ^ (l₂ i - b i) * (Q i - R₄ i) ^ (l₄ i - d i)) *
                  eriMomentν (fun i : Fin 3 => a i + b i) (fun i : Fin 3 => c i + d i)
                    pp qq (P - Q) with hS
  set sa : Finset (Fin 3 → ℕ) := Fintype.piFinset (fun i : Fin 3 => Finset.range (l₁ i + 1))
    with hsa
  set sb : Finset (Fin 3 → ℕ) := Fintype.piFinset (fun i : Fin 3 => Finset.range (l₂ i + 1))
    with hsb
  set sc : Finset (Fin 3 → ℕ) := Fintype.piFinset (fun i : Fin 3 => Finset.range (l₃ i + 1))
    with hsc
  set sd : Finset (Fin 3 → ℕ) := Fintype.piFinset (fun i : Fin 3 => Finset.range (l₄ i + 1))
    with hsd
  set coeffA : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℝ := fun a b =>
      ∏ i : Fin 3, (((l₁ i).choose (a i) : ℝ) * ((l₂ i).choose (b i) : ℝ) *
        (P i - R₁ i) ^ (l₁ i - a i) * (P i - R₂ i) ^ (l₂ i - b i)) with hcoeffA
  set A : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℝ³ → ℝ := fun a b x =>
      coeffA a b * ∏ i : Fin 3, (x i) ^ (a i + b i) with hA
  set coeffB : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℝ := fun c d =>
      ∏ i : Fin 3, (((l₃ i).choose (c i) : ℝ) * ((l₄ i).choose (d i) : ℝ) *
        (Q i - R₃ i) ^ (l₃ i - c i) * (Q i - R₄ i) ^ (l₄ i - d i)) with hcoeffB
  set B : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℝ³ → ℝ := fun c d y =>
      coeffB c d * ∏ i : Fin 3, (y i) ^ (c i + d i) with hB
  -- Coulomb symmetry and translation-rewrite identities
  have h_coul_sym (x y : ℝ³) : coulomb x y = coulomb y x := by
    show 1 / Real.sqrt (∑ i, (x i - y i) ^ 2) = 1 / Real.sqrt (∑ i, (y i - x i) ^ 2)
    refine congr_arg (fun t => 1 / Real.sqrt t) ?_
    refine Finset.sum_congr rfl (fun i _ => ?_); ring
  have hbp_eq (x : ℝ³) : bp x = poly₁ (x + P) := by
    dsimp only [bp, poly₁]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have h1 : x i + (P i - R₁ i) = (x + P) i - R₁ i := by simp only [Pi.add_apply]; ring
    have h2 : x i + (P i - R₂ i) = (x + P) i - R₂ i := by simp only [Pi.add_apply]; ring
    rw [h1, h2]
  have hkp_eq (y : ℝ³) : kp y = poly₂ (y + Q) := by
    dsimp only [kp, poly₂]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have h1 : y i + (Q i - R₃ i) = (y + Q) i - R₃ i := by simp only [Pi.add_apply]; ring
    have h2 : y i + (Q i - R₄ i) = (y + Q) i - R₄ i := by simp only [Pi.add_apply]; ring
    rw [h1, h2]
  have he1_eq (x : ℝ³) : e1 (x + P) = E1 x := by
    dsimp only [e1, E1]
    congr 1
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.add_apply]; ring
  have he2_eq (y : ℝ³) : e2 (y + Q) = E2 y := by
    dsimp only [e2, E2]
    congr 1
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.add_apply]; ring
  have hcoul_eq (x y : ℝ³) : coulomb (x + P) (y + Q) = coulomb (x + W) y := by
    show 1 / Real.sqrt (∑ i, ((x + P) i - (y + Q) i) ^ 2) =
      1 / Real.sqrt (∑ i, ((x + W) i - y i) ^ 2)
    refine congr_arg (fun t => 1 / Real.sqrt t) ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hW]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  -- Gaussian product theorem, coordinatewise
  have hsq12 : ∀ x a b : ℝ, -α₁ * (x - a) ^ 2 + -α₂ * (x - b) ^ 2 =
      -(α₁ * α₂) / (α₁ + α₂) * (a - b) ^ 2 +
        -(α₁ + α₂) * (x - (α₁ * a + α₂ * b) / (α₁ + α₂)) ^ 2 := by
    intro x a b
    field_simp [show α₁ + α₂ ≠ 0 from by linarith]
    ring
  have hsq34 : ∀ x a b : ℝ, -α₃ * (x - a) ^ 2 + -α₄ * (x - b) ^ 2 =
      -(α₃ * α₄) / (α₃ + α₄) * (a - b) ^ 2 +
        -(α₃ + α₄) * (x - (α₃ * a + α₄ * b) / (α₃ + α₄)) ^ 2 := by
    intro x a b
    field_simp [show α₃ + α₄ ≠ 0 from by linarith]
    ring
  have h_exp12 (r : ℝ³) :
      Real.exp (-α₁ * ∑ i : Fin 3, (r i - R₁ i) ^ 2) *
        Real.exp (-α₂ * ∑ i : Fin 3, (r i - R₂ i) ^ 2) = K₁ * e1 r := by
    rw [hK1, he1, ← Real.exp_add, ← Real.exp_add]
    congr 1
    calc -α₁ * ∑ i : Fin 3, (r i - R₁ i) ^ 2 + -α₂ * ∑ i : Fin 3, (r i - R₂ i) ^ 2
        = ∑ i : Fin 3, (-α₁ * (r i - R₁ i) ^ 2 + -α₂ * (r i - R₂ i) ^ 2) := by
          simp [Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ i : Fin 3,
            (-(α₁ * α₂) / (α₁ + α₂) * (R₁ i - R₂ i) ^ 2 +
              -(α₁ + α₂) * (r i - P i) ^ 2) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hi : P i = (α₁ * R₁ i + α₂ * R₂ i) / (α₁ + α₂) := by rw [hP_val]
          rw [hi]
          exact hsq12 (r i) (R₁ i) (R₂ i)
      _ = (-(α₁ * α₂) / (α₁ + α₂) * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) +
            (-(α₁ + α₂) * ∑ i : Fin 3, (r i - P i) ^ 2) := by
          simp [Finset.mul_sum, Finset.sum_add_distrib]
      _ = -(α₁ * α₂) / pp * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2 +
            -pp * ∑ i : Fin 3, (r i - P i) ^ 2 := by rw [hpp_val]
  have h_exp34 (r : ℝ³) :
      Real.exp (-α₃ * ∑ i : Fin 3, (r i - R₃ i) ^ 2) *
        Real.exp (-α₄ * ∑ i : Fin 3, (r i - R₄ i) ^ 2) = K₂ * e2 r := by
    rw [hK2, he2, ← Real.exp_add, ← Real.exp_add]
    congr 1
    calc -α₃ * ∑ i : Fin 3, (r i - R₃ i) ^ 2 + -α₄ * ∑ i : Fin 3, (r i - R₄ i) ^ 2
        = ∑ i : Fin 3, (-α₃ * (r i - R₃ i) ^ 2 + -α₄ * (r i - R₄ i) ^ 2) := by
          simp [Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ i : Fin 3,
            (-(α₃ * α₄) / (α₃ + α₄) * (R₃ i - R₄ i) ^ 2 +
              -(α₃ + α₄) * (r i - Q i) ^ 2) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hi : Q i = (α₃ * R₃ i + α₄ * R₄ i) / (α₃ + α₄) := by rw [hQ_val]
          rw [hi]
          exact hsq34 (r i) (R₃ i) (R₄ i)
      _ = (-(α₃ * α₄) / (α₃ + α₄) * ∑ i : Fin 3, (R₃ i - R₄ i) ^ 2) +
            (-(α₃ + α₄) * ∑ i : Fin 3, (r i - Q i) ^ 2) := by
          simp [Finset.mul_sum, Finset.sum_add_distrib]
      _ = -(α₃ * α₄) / qq * ∑ i : Fin 3, (R₃ i - R₄ i) ^ 2 +
            -qq * ∑ i : Fin 3, (r i - Q i) ^ 2 := by rw [hqq_val]
  have h_prod12 (r : ℝ³) :
      primitiveGTO α₁ R₁ l₁ r * primitiveGTO α₂ R₂ l₂ r = poly₁ r * (K₁ * e1 r) := by
    have h1 : primitiveGTO α₁ R₁ l₁ r * primitiveGTO α₂ R₂ l₂ r =
        ((∏ i : Fin 3, (r i - R₁ i) ^ l₁ i) * (∏ i : Fin 3, (r i - R₂ i) ^ l₂ i)) *
          (Real.exp (-α₁ * ∑ i : Fin 3, (r i - R₁ i) ^ 2) *
            Real.exp (-α₂ * ∑ i : Fin 3, (r i - R₂ i) ^ 2)) := by
      simp only [primitiveGTO]
      ring
    rw [h1, ← Finset.prod_mul_distrib, h_exp12 r]
  have h_prod34 (r : ℝ³) :
      primitiveGTO α₃ R₃ l₃ r * primitiveGTO α₄ R₄ l₄ r = poly₂ r * (K₂ * e2 r) := by
    have h1 : primitiveGTO α₃ R₃ l₃ r * primitiveGTO α₄ R₄ l₄ r =
        ((∏ i : Fin 3, (r i - R₃ i) ^ l₃ i) * (∏ i : Fin 3, (r i - R₄ i) ^ l₄ i)) *
          (Real.exp (-α₃ * ∑ i : Fin 3, (r i - R₃ i) ^ 2) *
            Real.exp (-α₄ * ∑ i : Fin 3, (r i - R₄ i) ^ 2)) := by
      simp only [primitiveGTO]
      ring
    rw [h1, ← Finset.prod_mul_distrib, h_exp34 r]
  -- Reduction to `K₁ · K₂ · D`
  have h_reduce :
      (∫ r₁ : ℝ³, ∫ r₂ : ℝ³,
        primitiveGTO α₁ R₁ l₁ r₁ * primitiveGTO α₂ R₂ l₂ r₁ *
          coulomb r₁ r₂ * primitiveGTO α₃ R₃ l₃ r₂ * primitiveGTO α₄ R₄ l₄ r₂)
      = K₁ * (K₂ * D) := by
    have h_reassoc :
        (∫ r₁ : ℝ³, ∫ r₂ : ℝ³,
          primitiveGTO α₁ R₁ l₁ r₁ * primitiveGTO α₂ R₂ l₂ r₁ *
            coulomb r₁ r₂ * primitiveGTO α₃ R₃ l₃ r₂ * primitiveGTO α₄ R₄ l₄ r₂)
        = ∫ r₁ : ℝ³,
            (primitiveGTO α₁ R₁ l₁ r₁ * primitiveGTO α₂ R₂ l₂ r₁) *
              (∫ r₂ : ℝ³, coulomb r₁ r₂ *
                (primitiveGTO α₃ R₃ l₃ r₂ * primitiveGTO α₄ R₄ l₄ r₂)) := by
      refine integral_congr_ae ?_
      filter_upwards with r₁
      rw [show (∫ r₂ : ℝ³, primitiveGTO α₁ R₁ l₁ r₁ * primitiveGTO α₂ R₂ l₂ r₁ *
            coulomb r₁ r₂ * primitiveGTO α₃ R₃ l₃ r₂ * primitiveGTO α₄ R₄ l₄ r₂) =
          (∫ r₂ : ℝ³,
            (primitiveGTO α₁ R₁ l₁ r₁ * primitiveGTO α₂ R₂ l₂ r₁) *
              (coulomb r₁ r₂ *
                (primitiveGTO α₃ R₃ l₃ r₂ * primitiveGTO α₄ R₄ l₄ r₂))) from
        integral_congr_ae (Filter.Eventually.of_forall fun r₂ => by ring),
        integral_const_mul]
    have ha :
        (∫ r₁ : ℝ³,
            (primitiveGTO α₁ R₁ l₁ r₁ * primitiveGTO α₂ R₂ l₂ r₁) *
              (∫ r₂ : ℝ³, coulomb r₁ r₂ *
                (primitiveGTO α₃ R₃ l₃ r₂ * primitiveGTO α₄ R₄ l₄ r₂)))
        = ∫ r₁ : ℝ³, (poly₁ r₁ * (K₁ * e1 r₁)) *
            (∫ r₂ : ℝ³, coulomb r₁ r₂ * (poly₂ r₂ * (K₂ * e2 r₂))) := by
      refine integral_congr_ae ?_
      filter_upwards with r₁
      rw [h_prod12 r₁]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards with r₂
      rw [h_prod34 r₂]
    have hb (r₁ : ℝ³) : (∫ r₂ : ℝ³, coulomb r₁ r₂ * (poly₂ r₂ * (K₂ * e2 r₂))) =
        K₂ * (∫ r₂ : ℝ³, coulomb r₁ r₂ * (poly₂ r₂ * e2 r₂)) := by
      rw [show (∫ r₂ : ℝ³, coulomb r₁ r₂ * (poly₂ r₂ * (K₂ * e2 r₂))) =
          (∫ r₂ : ℝ³, K₂ * (coulomb r₁ r₂ * (poly₂ r₂ * e2 r₂))) from
        integral_congr_ae (Filter.Eventually.of_forall fun r₂ => by ring),
        integral_const_mul]
    have hc :
        (∫ r₁ : ℝ³, (poly₁ r₁ * (K₁ * e1 r₁)) *
            (∫ r₂ : ℝ³, coulomb r₁ r₂ * (poly₂ r₂ * (K₂ * e2 r₂))))
        = ∫ r₁ : ℝ³, (poly₁ r₁ * (K₁ * e1 r₁)) *
            (K₂ * (∫ r₂ : ℝ³, coulomb r₁ r₂ * (poly₂ r₂ * e2 r₂))) := by
      refine integral_congr_ae ?_
      filter_upwards with r₁
      rw [hb r₁]
    have hd :
        (∫ r₁ : ℝ³, (poly₁ r₁ * (K₁ * e1 r₁)) *
            (K₂ * (∫ r₂ : ℝ³, coulomb r₁ r₂ * (poly₂ r₂ * e2 r₂))))
        = K₁ * (K₂ * (∫ r₁ : ℝ³, (poly₁ r₁ * e1 r₁) *
            (∫ r₂ : ℝ³, coulomb r₁ r₂ * (poly₂ r₂ * e2 r₂)))) := by
      rw [show (∫ r₁ : ℝ³, (poly₁ r₁ * (K₁ * e1 r₁)) *
            (K₂ * (∫ r₂ : ℝ³, coulomb r₁ r₂ * (poly₂ r₂ * e2 r₂)))) =
          (∫ r₁ : ℝ³, K₁ * (K₂ * ((poly₁ r₁ * e1 r₁) *
            (∫ r₂ : ℝ³, coulomb r₁ r₂ * (poly₂ r₂ * e2 r₂))))) from
        integral_congr_ae (Filter.Eventually.of_forall fun r₁ => by ring),
        integral_const_mul, integral_const_mul]
    have h_inner_trans (r₁ : ℝ³) :
        (∫ r₂ : ℝ³, coulomb r₁ r₂ * (poly₂ r₂ * e2 r₂)) =
          ∫ y : ℝ³, coulomb r₁ (y + Q) * (poly₂ (y + Q) * e2 (y + Q)) := by
      have h := integral_sub_right_eq_self (μ := volume)
        (f := fun z : ℝ³ => coulomb r₁ (z + Q) * (poly₂ (z + Q) * e2 (z + Q))) Q
      simpa only [sub_add_cancel] using h
    have he :
        (∫ r₁ : ℝ³, (poly₁ r₁ * e1 r₁) *
            (∫ r₂ : ℝ³, coulomb r₁ r₂ * (poly₂ r₂ * e2 r₂)))
        = ∫ r₁ : ℝ³, (poly₁ r₁ * e1 r₁) *
            (∫ y : ℝ³, coulomb r₁ (y + Q) * (poly₂ (y + Q) * e2 (y + Q))) := by
      refine integral_congr_ae ?_
      filter_upwards with r₁
      rw [h_inner_trans r₁]
    have hf :
        (∫ r₁ : ℝ³, (poly₁ r₁ * e1 r₁) *
            (∫ y : ℝ³, coulomb r₁ (y + Q) * (poly₂ (y + Q) * e2 (y + Q))))
        = ∫ x : ℝ³, (poly₁ (x + P) * e1 (x + P)) *
            (∫ y : ℝ³, coulomb (x + P) (y + Q) *
              (poly₂ (y + Q) * e2 (y + Q))) := by
      have h := integral_sub_right_eq_self (μ := volume)
        (f := fun z : ℝ³ => (poly₁ (z + P) * e1 (z + P)) *
          (∫ y : ℝ³, coulomb (z + P) (y + Q) * (poly₂ (y + Q) * e2 (y + Q)))) P
      simpa only [sub_add_cancel] using h
    have hg :
        (∫ x : ℝ³, (poly₁ (x + P) * e1 (x + P)) *
            (∫ y : ℝ³, coulomb (x + P) (y + Q) *
              (poly₂ (y + Q) * e2 (y + Q)))) = D := by
      rw [hD]
      refine integral_congr_ae ?_
      filter_upwards with x
      rw [← hbp_eq x, ← he1_eq x]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards with y
      rw [← hkp_eq y, ← he2_eq y, hcoul_eq x y]
    rw [h_reassoc, ha, hc, hd, he, hf, hg]
  -- Binomial expansion of the bra polynomial into the terms `A a b`
  have hexpand₁ : ∀ x : ℝ³, bp x = ∑ a ∈ sa, ∑ b ∈ sb, A a b x := by
    intro x
    have hraw : bp x = ∑ a ∈ sa, ∑ b ∈ sb,
        ∏ i : Fin 3,
          ((x i) ^ (a i) * (P i - R₁ i) ^ (l₁ i - a i) * ((l₁ i).choose (a i) : ℝ) *
            ((x i) ^ (b i) * (P i - R₂ i) ^ (l₂ i - b i) * ((l₂ i).choose (b i) : ℝ))) := by
      dsimp only [bp]
      calc ∏ i : Fin 3, (x i + (P i - R₁ i)) ^ l₁ i * (x i + (P i - R₂ i)) ^ l₂ i
          = ∏ i : Fin 3, ((∑ a ∈ Finset.range (l₁ i + 1),
                (x i) ^ a * (P i - R₁ i) ^ (l₁ i - a) * ((l₁ i).choose a : ℝ)) *
              (∑ b ∈ Finset.range (l₂ i + 1),
                (x i) ^ b * (P i - R₂ i) ^ (l₂ i - b) * ((l₂ i).choose b : ℝ))) := by
            refine Finset.prod_congr rfl (fun i _ => ?_)
            rw [add_pow, add_pow]
        _ = ∏ i : Fin 3, ∑ a ∈ Finset.range (l₁ i + 1), ∑ b ∈ Finset.range (l₂ i + 1),
              ((x i) ^ a * (P i - R₁ i) ^ (l₁ i - a) * ((l₁ i).choose a : ℝ) *
                ((x i) ^ b * (P i - R₂ i) ^ (l₂ i - b) * ((l₂ i).choose b : ℝ))) := by
            refine Finset.prod_congr rfl (fun i _ => ?_)
            rw [Finset.sum_mul_sum]
        _ = ∑ a ∈ sa, ∏ i : Fin 3, ∑ b ∈ Finset.range (l₂ i + 1),
              ((x i) ^ (a i) * (P i - R₁ i) ^ (l₁ i - a i) * ((l₁ i).choose (a i) : ℝ) *
                ((x i) ^ b * (P i - R₂ i) ^ (l₂ i - b) * ((l₂ i).choose b : ℝ))) :=
            Finset.prod_univ_sum _ _
        _ = ∑ a ∈ sa, ∑ b ∈ sb, ∏ i : Fin 3,
              ((x i) ^ (a i) * (P i - R₁ i) ^ (l₁ i - a i) * ((l₁ i).choose (a i) : ℝ) *
                ((x i) ^ (b i) * (P i - R₂ i) ^ (l₂ i - b i) * ((l₂ i).choose (b i) : ℝ))) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            exact Finset.prod_univ_sum _ _
    rw [hraw]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    dsimp only [A, coeffA]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [pow_add]
    ring
  -- Binomial expansion of the ket polynomial into the terms `B c d`
  have hexpand₂ : ∀ y : ℝ³, kp y = ∑ c ∈ sc, ∑ d ∈ sd, B c d y := by
    intro y
    have hraw : kp y = ∑ c ∈ sc, ∑ d ∈ sd,
        ∏ i : Fin 3,
          ((y i) ^ (c i) * (Q i - R₃ i) ^ (l₃ i - c i) * ((l₃ i).choose (c i) : ℝ) *
            ((y i) ^ (d i) * (Q i - R₄ i) ^ (l₄ i - d i) * ((l₄ i).choose (d i) : ℝ))) := by
      dsimp only [kp]
      calc ∏ i : Fin 3, (y i + (Q i - R₃ i)) ^ l₃ i * (y i + (Q i - R₄ i)) ^ l₄ i
          = ∏ i : Fin 3, ((∑ c ∈ Finset.range (l₃ i + 1),
                (y i) ^ c * (Q i - R₃ i) ^ (l₃ i - c) * ((l₃ i).choose c : ℝ)) *
              (∑ d ∈ Finset.range (l₄ i + 1),
                (y i) ^ d * (Q i - R₄ i) ^ (l₄ i - d) * ((l₄ i).choose d : ℝ))) := by
            refine Finset.prod_congr rfl (fun i _ => ?_)
            rw [add_pow, add_pow]
        _ = ∏ i : Fin 3, ∑ c ∈ Finset.range (l₃ i + 1), ∑ d ∈ Finset.range (l₄ i + 1),
              ((y i) ^ c * (Q i - R₃ i) ^ (l₃ i - c) * ((l₃ i).choose c : ℝ) *
                ((y i) ^ d * (Q i - R₄ i) ^ (l₄ i - d) * ((l₄ i).choose d : ℝ))) := by
            refine Finset.prod_congr rfl (fun i _ => ?_)
            rw [Finset.sum_mul_sum]
        _ = ∑ c ∈ sc, ∏ i : Fin 3, ∑ d ∈ Finset.range (l₄ i + 1),
              ((y i) ^ (c i) * (Q i - R₃ i) ^ (l₃ i - c i) * ((l₃ i).choose (c i) : ℝ) *
                ((y i) ^ d * (Q i - R₄ i) ^ (l₄ i - d) * ((l₄ i).choose d : ℝ))) :=
            Finset.prod_univ_sum _ _
        _ = ∑ c ∈ sc, ∑ d ∈ sd, ∏ i : Fin 3,
              ((y i) ^ (c i) * (Q i - R₃ i) ^ (l₃ i - c i) * ((l₃ i).choose (c i) : ℝ) *
                ((y i) ^ (d i) * (Q i - R₄ i) ^ (l₄ i - d i) * ((l₄ i).choose (d i) : ℝ))) := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            exact Finset.prod_univ_sum _ _
    rw [hraw]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
    dsimp only [B, coeffB]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [pow_add]
    ring
  -- Integrability of a single inner term
  have hint_cd (x : ℝ³) (c d : Fin 3 → ℕ) :
      Integrable (fun y : ℝ³ => coulomb (x + W) y * (B c d y * E2 y)) volume := by
    rw [show (fun y : ℝ³ => coulomb (x + W) y * (B c d y * E2 y)) =
        fun y : ℝ³ => coeffB c d *
          ((∏ i, (y i) ^ (c i + d i)) * E2 y * coulomb y (x + W)) from by
      funext y
      dsimp only [B]
      rw [h_coul_sym (x + W) y]
      ring]
    exact (integrable_poly_gauss_coulomb (fun i => c i + d i) qq hqq_pos (x + W)).const_mul _
  -- Evaluation of a single inner term
  have h_inner_cd (x : ℝ³) (c d : Fin 3 → ℕ) :
      (∫ y : ℝ³, coulomb (x + W) y * (B c d y * E2 y)) =
        coeffB c d * coulombMomentν (fun i => c i + d i) qq (x + W) := by
    rw [show (∫ y : ℝ³, coulomb (x + W) y * (B c d y * E2 y)) =
        (∫ y : ℝ³, coeffB c d *
          ((∏ i, (y i) ^ (c i + d i)) * E2 y * coulomb y (x + W))) from
      integral_congr_ae (Filter.Eventually.of_forall fun y => by
        dsimp only [B]
        rw [h_coul_sym (x + W) y]
        ring)]
    rw [integral_const_mul]
    rfl
  -- Expansion and evaluation of the full inner integral
  have h_inner_expand (x : ℝ³) :
      (∫ y : ℝ³, coulomb (x + W) y * ((∑ c ∈ sc, ∑ d ∈ sd, B c d y) * E2 y)) =
        ∑ c ∈ sc, ∑ d ∈ sd, coeffB c d * coulombMomentν (fun i => c i + d i) qq (x + W) := by
    rw [show (∫ y : ℝ³, coulomb (x + W) y * ((∑ c ∈ sc, ∑ d ∈ sd, B c d y) * E2 y)) =
        (∫ y : ℝ³, ∑ c ∈ sc, ∑ d ∈ sd, coulomb (x + W) y * (B c d y * E2 y)) from
      integral_congr_ae (Filter.Eventually.of_forall fun y => by
        simp only [Finset.sum_mul, Finset.mul_sum])]
    rw [integral_finsetSum sc (fun c _ => integrable_finsetSum sd (fun d _ => hint_cd x c d))]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [integral_finsetSum sd (fun d _ => hint_cd x c d)]
    exact Finset.sum_congr rfl (fun d _ => h_inner_cd x c d)
  -- Integrability of a single outer term
  have hint_outer (a b : Fin 3 → ℕ) :
      Integrable (fun x : ℝ³ => (A a b x * E1 x) *
        (∑ c ∈ sc, ∑ d ∈ sd, coeffB c d *
          coulombMomentν (fun i => c i + d i) qq (x + W))) volume := by
    rw [show (fun x : ℝ³ => (A a b x * E1 x) *
          (∑ c ∈ sc, ∑ d ∈ sd, coeffB c d *
            coulombMomentν (fun i => c i + d i) qq (x + W))) =
        fun x : ℝ³ => ∑ c ∈ sc, ∑ d ∈ sd, (coeffA a b * coeffB c d) *
          ((∏ i, (x i) ^ (a i + b i)) * E1 x *
            coulombMomentν (fun i => c i + d i) qq (x + W)) from by
      funext x
      dsimp only [A]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
      ring]
    exact integrable_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ =>
      (integrable_poly_gauss_coulombMomentν (fun i => a i + b i) (fun i => c i + d i)
        pp qq hpp_pos hqq_pos W).const_mul _))
  -- Evaluation of a single outer term
  have h_inner_term (a b : Fin 3 → ℕ) :
      (∫ x : ℝ³, (A a b x * E1 x) *
          (∑ c ∈ sc, ∑ d ∈ sd, coeffB c d *
            coulombMomentν (fun i => c i + d i) qq (x + W)))
      = ∑ c ∈ sc, ∑ d ∈ sd, coeffA a b * coeffB c d *
          eriMomentν (fun i => a i + b i) (fun i => c i + d i) pp qq W := by
    rw [show (∫ x : ℝ³, (A a b x * E1 x) *
          (∑ c ∈ sc, ∑ d ∈ sd, coeffB c d *
            coulombMomentν (fun i => c i + d i) qq (x + W))) =
        (∫ x : ℝ³, ∑ c ∈ sc, ∑ d ∈ sd, (coeffA a b * coeffB c d) *
          ((∏ i, (x i) ^ (a i + b i)) * E1 x *
            coulombMomentν (fun i => c i + d i) qq (x + W))) from
      integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only [A]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
        ring)]
    rw [integral_finsetSum sc (fun c _ => integrable_finsetSum sd (fun d _ =>
      (integrable_poly_gauss_coulombMomentν (fun i => a i + b i) (fun i => c i + d i)
        pp qq hpp_pos hqq_pos W).const_mul _))]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [integral_finsetSum sd (fun d _ =>
      (integrable_poly_gauss_coulombMomentν (fun i => a i + b i) (fun i => c i + d i)
        pp qq hpp_pos hqq_pos W).const_mul _)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [integral_const_mul, ← eriMomentν_eq_integral_coulombMomentν (fun i => a i + b i)
      (fun i => c i + d i) pp qq W]
  -- Push the bra sums out of the outer integral
  have h_outer_sum :
      (∫ x : ℝ³, ((∑ a ∈ sa, ∑ b ∈ sb, A a b x) * E1 x) *
          (∑ c ∈ sc, ∑ d ∈ sd, coeffB c d *
            coulombMomentν (fun i => c i + d i) qq (x + W)))
      = ∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc, ∑ d ∈ sd,
          coeffA a b * coeffB c d *
            eriMomentν (fun i => a i + b i) (fun i => c i + d i) pp qq W := by
    rw [show (∫ x : ℝ³, ((∑ a ∈ sa, ∑ b ∈ sb, A a b x) * E1 x) *
          (∑ c ∈ sc, ∑ d ∈ sd, coeffB c d *
            coulombMomentν (fun i => c i + d i) qq (x + W))) =
        (∫ x : ℝ³, ∑ a ∈ sa, ∑ b ∈ sb, (A a b x * E1 x) *
          (∑ c ∈ sc, ∑ d ∈ sd, coeffB c d *
            coulombMomentν (fun i => c i + d i) qq (x + W))) from
      integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simp only [Finset.sum_mul])]
    rw [integral_finsetSum sa (fun a _ => integrable_finsetSum sb (fun b _ => hint_outer a b))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [integral_finsetSum sb (fun b _ => hint_outer a b)]
    exact Finset.sum_congr rfl (fun b _ => h_inner_term a b)
  -- Expansion of `D` into the moment sum
  have hD_expand : D = S := by
    rw [hD]
    rw [show (∫ x : ℝ³, (bp x * E1 x) *
          (∫ y : ℝ³, coulomb (x + W) y * (kp y * E2 y))) =
        (∫ x : ℝ³, ((∑ a ∈ sa, ∑ b ∈ sb, A a b x) * E1 x) *
          (∫ y : ℝ³, coulomb (x + W) y * ((∑ c ∈ sc, ∑ d ∈ sd, B c d y) * E2 y))) from by
      refine integral_congr_ae ?_
      filter_upwards with x
      rw [hexpand₁ x]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards with y
      rw [hexpand₂ y]]
    rw [show (∫ x : ℝ³, ((∑ a ∈ sa, ∑ b ∈ sb, A a b x) * E1 x) *
          (∫ y : ℝ³, coulomb (x + W) y * ((∑ c ∈ sc, ∑ d ∈ sd, B c d y) * E2 y))) =
        (∫ x : ℝ³, ((∑ a ∈ sa, ∑ b ∈ sb, A a b x) * E1 x) *
          (∑ c ∈ sc, ∑ d ∈ sd, coeffB c d *
            coulombMomentν (fun i => c i + d i) qq (x + W))) from by
      refine integral_congr_ae ?_
      filter_upwards with x
      congr 1
      exact h_inner_expand x]
    rw [h_outer_sum]
    rw [hS]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
    congr 1
    rw [hcoeffA, hcoeffB, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    ring
  unfold electronRepulsion
  rw [h_reduce, hD_expand]
  ring
end GTO
