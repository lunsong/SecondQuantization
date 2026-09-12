import SecondQuantization.GTO.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Coulomb integrals and the Boys function

This file derives the closed forms of the s-type **nuclear-attraction** and
**electron-repulsion** (two-electron, ERI) integrals, expressing each in terms of the Boys
function `boys0 t = ∫₀¹ exp(-t u²) du`.

The route is the standard one. The Coulomb kernel `1/‖r - A‖` is rewritten almost-everywhere as
a Gaussian integral `1/‖r-A‖ = (2/√π) ∫_{Ioi 0} exp(-‖r-A‖² t²) dt` (section 6). Swapping this
against a Gaussian — justified by Tonelli/Fubini on a nonnegative integrand (section 8) — and
evaluating the resulting 3D Gaussian product integral (section 5) leaves a 1D integral that the
change of variables `u = t/√(γ+t²)`, mapping `(0,∞)` onto `(0,1)`, reduces exactly to `boys0`
(section 7). The nuclear-attraction result (section 9) is one such swap; the ERI (section 11) is
two nested swaps, with a second change of variables (section 10) handling the inner one.

## Main results

* `nuclearAttraction_primitiveGTO_s` — closed form of the one-electron nuclear attraction.
* `electronRepulsion_primitiveGTO_s` — closed form of the two-electron repulsion integral.
-/

namespace GTO

open Real MeasureTheory Set

set_option linter.style.longLine false

/-- The Boys function `boys0 t = ∫₀¹ exp(-t · u²) du`, the special function to which the
nuclear-attraction and electron-repulsion integrals reduce. This is the zeroth Boys function
`F₀(t)`; higher angular momenta would require `Fₖ(t) = ∫₀¹ u^(2k) exp(-t u²) du`. -/
noncomputable def boys0 (t : ℝ) : ℝ := ∫ u in (0:ℝ)..1, Real.exp (-t * u ^ 2)

/-- The `n`-th Boys function `boys n t = ∫₀¹ u^(2n) · exp(-t·u²) du`, so `boys 0 = boys0`.
Higher angular momenta in the nuclear-attraction and electron-repulsion integrals reduce to
finite linear combinations of `boys n` (via the recurrences `boys_succ_*` and the auxiliary
moment recurrences `coulombMomentν_succ`, `eriMomentν_succ_*` below). -/
noncomputable def boys (n : ℕ) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, u ^ (2 * n) * Real.exp (-t * u ^ 2)

/-- The zeroth Boys function is `boys0`. -/
lemma boys_eq_boys0 : boys 0 = boys0 := by
  unfold boys boys0
  simp

/-- Value at the origin: `boys n 0 = 1/(2n+1)`. -/
lemma boys_zero_val (n : ℕ) : boys n 0 = 1 / (2 * (n : ℝ) + 1) := by
  simp [boys]

set_option linter.flexible false in
/-- Vertical recurrence `boys (n+1) t = ((2n+1)·boys n t - exp(-t)) / (2t)` for `t ≠ 0`,
obtained by integrating `d(u^(2n+1)·exp(-t·u²))/du` over `[0,1]`. -/
lemma boys_succ (n : ℕ) (t : ℝ) (ht : t ≠ 0) :
    boys (n + 1) t = ((2 * (n : ℝ) + 1) * boys n t - Real.exp (-t)) / (2 * t) := by
  have h2t_ne : (2 * t : ℝ) ≠ 0 := mul_ne_zero two_ne_zero ht
  -- Antiderivative `F u = u^(2n+1) · exp(-t·u²)`, with derivative
  -- `F' u = (2n+1)·u^(2n)·exp(-t·u²) - 2t·u^(2n+2)·exp(-t·u²)`.
  set F := fun u : ℝ => u ^ (2 * n + 1) * Real.exp (-t * u ^ 2) with hF_def
  set g := fun u : ℝ =>
      (2 * (n : ℝ) + 1) * u ^ (2 * n) * Real.exp (-t * u ^ 2)
        - 2 * t * u ^ (2 * n + 2) * Real.exp (-t * u ^ 2) with hg_def
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (g u) u := by
    intro u
    have hd_pow : HasDerivAt (fun x => x ^ (2 * n + 1)) ((2 * (n : ℝ) + 1) * u ^ (2 * n)) u := by
      have := hasDerivAt_pow (2 * n + 1) u
      convert this using 1
      any_goals rfl
      push_cast; ring
    have hd_inner : HasDerivAt (fun x => -t * x ^ 2) (-t * (2 * u)) u := by
      have hd_sq : HasDerivAt (fun x => x ^ 2) (2 * u) u := by
        have := hasDerivAt_pow 2 u
        convert this using 1
        any_goals rfl
        ring
      convert hd_sq.const_mul (-t) using 1
    have hd_exp : HasDerivAt (fun x => Real.exp (-t * x ^ 2))
        (Real.exp (-t * u ^ 2) * (-t * (2 * u))) u := by
      convert hd_inner.exp using 1
    have := hd_pow.mul hd_exp
    convert this using 1
    any_goals rfl
    ring
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hint : IntervalIntegrable g volume 0 1 := by
    apply Continuous.intervalIntegrable
    rw [hg_def]
    continuity
  have hF1 : F 1 = Real.exp (-t) := by simp [F]
  have hF0 : F 0 = 0 := by simp [F]
  -- Fundamental theorem of calculus: `(2n+1)·boys n t - 2t·boys (n+1) t = exp(-t)`.
  have h_key : (2 * (n : ℝ) + 1) * boys n t - 2 * t * boys (n + 1) t = Real.exp (-t) := by
    have e1 : boys n t = ∫ u in (0:ℝ)..1, u ^ (2 * n) * Real.exp (-t * u ^ 2) := rfl
    have e2 : boys (n + 1) t = ∫ u in (0:ℝ)..1, u ^ (2 * (n + 1)) * Real.exp (-t * u ^ 2) := rfl
    rw [e1, e2]
    have hA : IntervalIntegrable (fun u : ℝ => (2 * (n : ℝ) + 1) * (u ^ (2 * n) * Real.exp (-t * u ^ 2)))
        volume 0 1 := by apply Continuous.intervalIntegrable; continuity
    have hB : IntervalIntegrable (fun u : ℝ => 2 * t * (u ^ (2 * (n + 1)) * Real.exp (-t * u ^ 2)))
        volume 0 1 := by apply Continuous.intervalIntegrable; continuity
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF_deriv u) hint
    simp [hF_def, hg_def] at this
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hA hB, ← this]
    congr; ext x; ring_nf
  field_simp
  linarith

/-- The `n`-th `t`-derivative of `boys0` is `(-1)^n · boys n`, since differentiating under the
integral brings down a factor `(-u²)^n`. -/
lemma boys_iteratedDeriv (n : ℕ) (t : ℝ) :
    (deriv^[n] boys0) t = (-1 : ℝ) ^ n * boys n t := by
  unfold boys boys0
  have (m : ℕ) (k : ℝ) : deriv^[m] (fun x ↦ rexp (-x * k ^ 2)) = fun t ↦ (-1) ^ m * k ^ (2 * m) * rexp (-t * k ^ 2) := by
    induction m with
    | zero =>
      simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp; grind
  trans ∫ (u : ℝ) in 0..1, deriv^[n] (fun t ↦ rexp (-t * u ^ 2)) t
  · revert t
    induction n with
    | zero => simp
    | succ n ih =>
      have ih' := funext ih
      apply funext_iff.mp
      rw [Function.iterate_succ_apply', ih']
      apply deriv_eq
      intro x
      conv =>
        arg 1; intro t; arg 1; intro u; fun
        rw [this]
      -- Differentiate under the (compact) interval integral: on `ball x 1` the integrand's
      -- `t`-derivative is uniformly bounded by the integrable constant `rexp (|x| + 1)`.
      have hmain : HasDerivAt
          (fun t ↦ ∫ u in (0:ℝ)..1, (-1 : ℝ) ^ n * u ^ (2 * n) * rexp (-t * u ^ 2))
          (∫ u in (0:ℝ)..1, (-1 : ℝ) ^ n * u ^ (2 * n) * rexp (-x * u ^ 2) * (-u ^ 2)) x := by
        refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (μ := volume) (a := (0:ℝ)) (b := 1)
          (F := fun t u : ℝ => (-1 : ℝ) ^ n * u ^ (2 * n) * rexp (-t * u ^ 2))
          (F' := fun t u : ℝ => (-1 : ℝ) ^ n * u ^ (2 * n) * rexp (-t * u ^ 2) * (-u ^ 2))
          (x₀ := x) (s := Metric.ball x 1) (bound := fun _ : ℝ => rexp (|x| + 1))
          (Metric.ball_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
        · filter_upwards with t
          exact (by fun_prop : Continuous fun u : ℝ =>
            (-1 : ℝ) ^ n * u ^ (2 * n) * rexp (-t * u ^ 2)).aestronglyMeasurable
        · have hcont : Continuous fun u : ℝ => (-1 : ℝ) ^ n * u ^ (2 * n) * rexp (-x * u ^ 2) := by
            fun_prop
          exact hcont.intervalIntegrable _ _
        · exact (by fun_prop : Continuous fun u : ℝ =>
            (-1 : ℝ) ^ n * u ^ (2 * n) * rexp (-x * u ^ 2) * (-u ^ 2)).aestronglyMeasurable
        · filter_upwards with u hu t ht
          have hu01 : 0 ≤ u ∧ u ≤ 1 := by
            rcases Set.mem_uIoc.mp hu with h | h
            · exact ⟨h.1.le, h.2⟩
            · linarith
          have ht_abs : |t| ≤ |x| + 1 := by
            have hdist := Metric.mem_ball.mp ht
            rw [Real.dist_eq] at hdist
            calc |t| = |t - x + x| := by congr 1; ring
              _ ≤ |t - x| + |x| := abs_add_le _ _
              _ ≤ 1 + |x| := by linarith [hdist.le]
              _ = |x| + 1 := by ring
          have hpow : u ^ (2 * n) ≤ 1 := by
            rw [← one_pow (2 * n)]
            exact pow_le_pow_left₀ hu01.1 hu01.2 _
          have hu2 : u ^ 2 ≤ 1 := by
            rw [← one_pow 2]
            exact pow_le_pow_left₀ hu01.1 hu01.2 _
          have hexp : rexp (-t * u ^ 2) ≤ rexp (|x| + 1) := by
            apply Real.exp_le_exp.mpr
            have hneg : -t ≤ |t| := neg_le_abs t
            calc -t * u ^ 2 ≤ |t| * u ^ 2 := mul_le_mul_of_nonneg_right hneg (sq_nonneg _)
              _ ≤ (|x| + 1) * 1 := by
                exact mul_le_mul ht_abs hu2 (sq_nonneg _) (by linarith [abs_nonneg x])
              _ = |x| + 1 := mul_one _
          have e1 : |(-1 : ℝ) ^ n| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
          have e2 : |u ^ (2 * n)| = u ^ (2 * n) := abs_of_nonneg (pow_nonneg hu01.1 _)
          have e3 : |rexp (-t * u ^ 2)| = rexp (-t * u ^ 2) := abs_of_nonneg (Real.exp_nonneg _)
          have e4 : |(-u ^ 2)| = u ^ 2 := by rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, e1, e2, e3, e4, one_mul]
          calc u ^ (2 * n) * rexp (-t * u ^ 2) * u ^ 2
              ≤ 1 * rexp (-t * u ^ 2) * 1 :=
                mul_le_mul (mul_le_mul hpow le_rfl (Real.exp_nonneg _) zero_le_one) hu2
                  (sq_nonneg _) (mul_nonneg zero_le_one (Real.exp_nonneg _))
            _ = rexp (-t * u ^ 2) := by ring
            _ ≤ rexp (|x| + 1) := hexp
        · exact intervalIntegrable_const
        · filter_upwards with u hu t ht
          have h1 : HasDerivAt (fun s : ℝ => -s * u ^ 2) (-u ^ 2) t := by
            have h := ((hasDerivAt_id t).neg).mul_const (u ^ 2)
            convert h using 1
            any_goals rfl
            ring
          have h2 := h1.exp
          have h3 := h2.const_mul ((-1 : ℝ) ^ n * u ^ (2 * n))
          convert h3 using 1
          any_goals rfl
          ring
      convert hmain using 1
      any_goals rfl
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [this (n + 1) u]
      show (-1) ^ (n + 1) * u ^ (2 * (n + 1)) * rexp (-x * u ^ 2) =
        (-1 : ℝ) ^ n * u ^ (2 * n) * rexp (-x * u ^ 2) * (-u ^ 2)
      rw [pow_succ' (-1 : ℝ) n, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
      ring
  · simp_rw [this]
    simp_rw [← intervalIntegral.integral_const_mul, ← mul_assoc]


/-! ## 1. Derivative of `u/√(γ+u²)` = `γ/(γ+u²)^(3/2)` -/

/-- Derivative of `x ↦ x / √(γ + x²)`: it is `γ / (γ + x²)^(3/2)`, which is positive for
`0 < γ`. This derivative is the Jacobian of the change of variables used in section 7. -/
lemma hasDerivAt_u_div_sqrt_add_sq (γ : ℝ) (hγ : 0 < γ) (u : ℝ) :
    HasDerivAt (fun x : ℝ => x / Real.sqrt (γ + x ^ 2)) (γ / ((γ + u ^ 2) ^ (3/2 : ℝ))) u := by
  have h_add_pos : 0 < γ + u ^ 2 := by nlinarith
  have h_sqrt_ne : Real.sqrt (γ + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h_add_pos).ne'
  have h_sq_deriv : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
    have h_mul := (hasDerivAt_id u).mul (hasDerivAt_id u)
    convert h_mul <;> try rfl
    · simp [pow_two]
    · simp [two_mul]
  have h_add_deriv : HasDerivAt (fun x : ℝ => γ + x ^ 2) (2 * u) u := h_sq_deriv.const_add γ
  have h_denom_deriv : HasDerivAt (fun x : ℝ => Real.sqrt (γ + x ^ 2)) (u / Real.sqrt (γ + u ^ 2)) u := by
    have h_sqrt_deriv : HasDerivAt Real.sqrt ((2 * Real.sqrt (γ + u ^ 2))⁻¹) (γ + u ^ 2) := by
      simpa [one_div] using hasDerivAt_sqrt (by nlinarith : γ + u ^ 2 ≠ 0)
    have h_comp := HasDerivAt.comp u h_sqrt_deriv h_add_deriv
    convert h_comp <;> try rfl
    ring
  have h_div := HasDerivAt.div (hasDerivAt_id u) h_denom_deriv h_sqrt_ne
  refine h_div.congr_deriv ?_
  field_simp [h_sqrt_ne, show γ + u ^ 2 ≠ 0 from by nlinarith]
  have h_sq_sqrt : Real.sqrt (γ + u ^ 2) ^ 2 = γ + u ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [h_sq_sqrt]
  -- Goal: (γ + u² - u*u) * (γ+u²)^(3/2) = γ * √(γ+u²)³
  have h_simp : γ + u ^ 2 - u * u = γ := by ring
  calc
    (γ + u ^ 2 - u * u) * (γ + u ^ 2) ^ (3/2 : ℝ) = γ * (γ + u ^ 2) ^ (3/2 : ℝ) := by rw [h_simp]
    _ = γ * (Real.sqrt (γ + u ^ 2)) ^ 3 := by
      rcases eq_or_ne γ 0 with (rfl | hγ_ne)
      · simp
      · rw [← mul_left_inj' hγ_ne]
        have h_pow_eq : (γ + u ^ 2) ^ (3/2 : ℝ) = (Real.sqrt (γ + u ^ 2)) ^ 3 := by
          calc
            (γ + u ^ 2) ^ (3/2 : ℝ) = (γ + u ^ 2) ^ ((1/2 : ℝ) * (3 : ℝ)) := by norm_num
            _ = ((γ + u ^ 2) ^ (1/2 : ℝ)) ^ (3 : ℝ) := by
              rw [rpow_mul (by nlinarith : 0 ≤ γ + u ^ 2) (1/2 : ℝ) (3 : ℝ)]
            _ = (Real.sqrt (γ + u ^ 2)) ^ (3 : ℝ) := by rw [Real.sqrt_eq_rpow]
            _ = (Real.sqrt (γ + u ^ 2)) ^ 3 := by norm_num
        rw [h_pow_eq]

/-! ## 2. Strict monotonicity on (0,∞) -/

/-- `x ↦ x / √(γ + x²)` is strictly increasing on `(0, ∞)` (its derivative is positive), so it
is a valid change-of-variables map. -/
lemma strictMonoOn_u_div_sqrt_add_sq (γ : ℝ) (hγ : 0 < γ) :
    StrictMonoOn (fun x : ℝ => x / Real.sqrt (γ + x ^ 2)) (Ioi 0) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := hx
  have hypos : 0 < y := hy
  have hsqrt_x_pos : 0 < Real.sqrt (γ + x ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hsqrt_y_pos : 0 < Real.sqrt (γ + y ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have h_cross_sq : (x * Real.sqrt (γ + y ^ 2)) ^ 2 < (y * Real.sqrt (γ + x ^ 2)) ^ 2 := by
    calc
      (x * Real.sqrt (γ + y ^ 2)) ^ 2 = x ^ 2 * (Real.sqrt (γ + y ^ 2)) ^ 2 := by ring
      _ = x ^ 2 * (γ + y ^ 2) := by rw [Real.sq_sqrt (show 0 ≤ γ + y ^ 2 from by nlinarith)]
      _ = x ^ 2 * γ + x ^ 2 * y ^ 2 := by ring
      _ < y ^ 2 * γ + x ^ 2 * y ^ 2 := by
        have h_sq : x ^ 2 < y ^ 2 := by nlinarith
        nlinarith
      _ = y ^ 2 * (γ + x ^ 2) := by ring
      _ = y ^ 2 * (Real.sqrt (γ + x ^ 2)) ^ 2 := by rw [Real.sq_sqrt (show 0 ≤ γ + x ^ 2 from by nlinarith)]
      _ = (y * Real.sqrt (γ + x ^ 2)) ^ 2 := by ring
  have h_nonneg_x : 0 ≤ x * Real.sqrt (γ + y ^ 2) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h_nonneg_y : 0 ≤ y * Real.sqrt (γ + x ^ 2) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h_cross : x * Real.sqrt (γ + y ^ 2) < y * Real.sqrt (γ + x ^ 2) := by
    have h_abs := (sq_lt_sq.mp h_cross_sq)
    rw [abs_of_nonneg h_nonneg_x, abs_of_nonneg h_nonneg_y] at h_abs
    exact h_abs
  set P := Real.sqrt (γ + x ^ 2) * Real.sqrt (γ + y ^ 2) with hP
  have hP_pos : 0 < P := mul_pos hsqrt_x_pos hsqrt_y_pos
  have h_invP_pos : 0 < P⁻¹ := inv_pos.mpr hP_pos
  have h_temp : (x * Real.sqrt (γ + y ^ 2)) / P < (y * Real.sqrt (γ + x ^ 2)) / P := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right h_cross h_invP_pos
  have h_simp_left : (x * Real.sqrt (γ + y ^ 2)) / P = x / Real.sqrt (γ + x ^ 2) := by
    dsimp [P]; field_simp [hsqrt_x_pos.ne', hsqrt_y_pos.ne']
  have h_simp_right : (y * Real.sqrt (γ + x ^ 2)) / P = y / Real.sqrt (γ + y ^ 2) := by
    dsimp [P]; field_simp [hsqrt_x_pos.ne', hsqrt_y_pos.ne']
  rw [h_simp_left, h_simp_right] at h_temp
  exact h_temp

/-! ## 3. Image of (0,∞) is (0,1) -/

/-- The map `x ↦ x / √(γ + x²)` sends `(0, ∞)` onto `(0, 1)`: the bound `x < √(γ + x²)` gives
the upper limit `< 1`, and `y ↦ y√γ/√(1-y²)` is an explicit inverse. -/
lemma image_Ioi_u_div_sqrt_add_sq (γ : ℝ) (hγ : 0 < γ) :
    (fun x : ℝ => x / Real.sqrt (γ + x ^ 2)) '' (Ioi (0 : ℝ)) = Ioo (0 : ℝ) 1 := by
  set f := fun x : ℝ => x / Real.sqrt (γ + x ^ 2) with hf
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have h_denom_pos : 0 < Real.sqrt (γ + x ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have h_lower : 0 < f x := by dsimp [f]; exact div_pos hx h_denom_pos
    have h_upper : f x < 1 := by
      dsimp [f]
      refine (div_lt_one ?_).mpr ?_
      · exact h_denom_pos
      · calc
          x = Real.sqrt (x ^ 2) := by rw [Real.sqrt_sq (hx.le)]
          _ < Real.sqrt (γ + x ^ 2) := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    exact ⟨h_lower, h_upper⟩
  · intro y hy
    rcases hy with ⟨hy_low, hy_high⟩
    set x := y * Real.sqrt γ / Real.sqrt (1 - y ^ 2) with hx_def
    have h_one_minus_y_sq_pos : 0 < 1 - y ^ 2 := by nlinarith
    have hx_pos : 0 < x := by
      refine div_pos (mul_pos hy_low (Real.sqrt_pos.mpr hγ)) (Real.sqrt_pos.mpr h_one_minus_y_sq_pos)
    have h_eq : f x = y := by
      dsimp [f, x]
      have h_sq_eq : ((y * Real.sqrt γ / Real.sqrt (1 - y ^ 2)) /
          Real.sqrt (γ + (y * Real.sqrt γ / Real.sqrt (1 - y ^ 2)) ^ 2)) ^ 2 = y ^ 2 := by
        set A := y * Real.sqrt γ / Real.sqrt (1 - y ^ 2) with hA
        have hA_sq : A ^ 2 = y ^ 2 * γ / (1 - y ^ 2) := by
          dsimp [A]
          calc
            (y * Real.sqrt γ / Real.sqrt (1 - y ^ 2)) ^ 2
                = (y * Real.sqrt γ) ^ 2 / (Real.sqrt (1 - y ^ 2)) ^ 2 := by ring
            _ = (y ^ 2 * ((Real.sqrt γ) ^ 2)) / (Real.sqrt (1 - y ^ 2)) ^ 2 := by ring
            _ = (y ^ 2 * γ) / (Real.sqrt (1 - y ^ 2)) ^ 2 := by rw [Real.sq_sqrt (show 0 ≤ γ from by linarith)]
            _ = (y ^ 2 * γ) / (1 - y ^ 2) := by rw [Real.sq_sqrt (show 0 ≤ 1 - y ^ 2 from by nlinarith)]
        have h_sum : γ + A ^ 2 = γ / (1 - y ^ 2) := by
          rw [hA_sq]
          field_simp [show 1 - y ^ 2 ≠ 0 from by nlinarith]
          ring
        calc
          (A / Real.sqrt (γ + A ^ 2)) ^ 2 = A ^ 2 / ((Real.sqrt (γ + A ^ 2)) ^ 2) := by ring
          _ = A ^ 2 / (γ + A ^ 2) := by rw [Real.sq_sqrt (show 0 ≤ γ + A ^ 2 from by nlinarith)]
          _ = (y ^ 2 * γ / (1 - y ^ 2)) / (γ + A ^ 2) := by rw [hA_sq]
          _ = (y ^ 2 * γ / (1 - y ^ 2)) / (γ / (1 - y ^ 2)) := by rw [h_sum]
          _ = y ^ 2 := by field_simp [show 1 - y ^ 2 ≠ 0 from by nlinarith]
      have h_nonneg_val : 0 ≤ (y * Real.sqrt γ / Real.sqrt (1 - y ^ 2)) /
          Real.sqrt (γ + (y * Real.sqrt γ / Real.sqrt (1 - y ^ 2)) ^ 2) := by
        refine div_nonneg ?_ (Real.sqrt_nonneg _)
        exact div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have h_nonneg_y : 0 ≤ y := by linarith
      nlinarith
    exact ⟨x, hx_pos, h_eq⟩

/-! ## 4. Integral representation of `1/√s` -/

/-- Gaussian integral representation of the inverse square root:
  `1/√s = (2/√π) ∫_{Ioi 0} exp(-s t²) dt` for `0 < s`. Applied to `s = ‖r-A‖²`, this rewrites
the Coulomb kernel `1/‖r-A‖` as a Gaussian integral, enabling a Fubini swap against a Gaussian
basis function. -/
lemma one_div_sqrt_eq_integral_Ioi (s : ℝ) (hs : 0 < s) :
    1 / Real.sqrt s = (2 / Real.sqrt π) * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t ^ 2) := by
  rw [integral_gaussian_Ioi s]
  calc
    1 / Real.sqrt s = Real.sqrt 1 / Real.sqrt s := by simp
    _ = Real.sqrt (1 / s) := by rw [← Real.sqrt_div (by norm_num : 0 ≤ (1 : ℝ)) s]
    _ = Real.sqrt ((π / s) / π) := by field_simp
    _ = Real.sqrt (π / s) / Real.sqrt π := by rw [Real.sqrt_div (by positivity) π]
    _ = (2 / Real.sqrt π) * (Real.sqrt (π / s) / 2) := by ring

/-! ## 5. 3D Gaussian product integral -/

/-- Product of two Gaussians as a single translated Gaussian (the 3D completing-the-square /
Gaussian-product identity):
  `∫ exp(-γ‖r‖² - t²‖r-A‖²) dr = (√(π/(γ+t²)))³ · exp(-γt²/(γ+t²) · ‖A‖²)`,
with product center `(t²·A)/(γ+t²)`. -/
lemma integral_exp_combined_3d (γ t : ℝ) (hγ : 0 < γ) (A : ℝ³) :
    (∫ r : ℝ³, Real.exp (-γ * ∑ i, (r i) ^ 2 - t ^ 2 * ∑ i, (r i - A i) ^ 2)) =
    (Real.sqrt (π / (γ + t ^ 2))) ^ 3 *
      Real.exp (-(γ * t ^ 2) / (γ + t ^ 2) * ∑ i : Fin 3, (A i) ^ 2) := by
  set p := γ + t ^ 2 with hp
  have hp_pos : 0 < p := by nlinarith
  have hp_ne_zero : p ≠ 0 := by nlinarith
  set P : ℝ³ := fun i => (t ^ 2 * A i) / p with hP
  have hsq : ∀ x a : ℝ,
      -γ * x ^ 2 + -(t ^ 2) * (x - a) ^ 2 = -(γ * t ^ 2) / p * a ^ 2 + -p * (x - (t ^ 2 * a) / p) ^ 2 := by
    intro x a; dsimp [p]; field_simp [hp_ne_zero]; ring
  have h_exp_sum_eq : ∀ r : ℝ³,
      -γ * ∑ i, (r i) ^ 2 + -(t ^ 2) * ∑ i, (r i - A i) ^ 2 =
        (-(γ * t ^ 2) / p * ∑ i, (A i) ^ 2) + (-p * ∑ i, (r i - P i) ^ 2) := by
    intro r
    have step : ∀ i : Fin 3,
        -γ * (r i) ^ 2 + -(t ^ 2) * (r i - A i) ^ 2 = -(γ * t ^ 2) / p * (A i) ^ 2 + -p * (r i - P i) ^ 2 := by
      intro i; rw [hP]; exact hsq (r i) (A i)
    calc
      -γ * ∑ i, (r i) ^ 2 + -(t ^ 2) * ∑ i, (r i - A i) ^ 2 = ∑ i, (-γ * (r i) ^ 2 + -(t ^ 2) * (r i - A i) ^ 2) := by
        simp [Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ i, (-(γ * t ^ 2) / p * (A i) ^ 2 + -p * (r i - P i) ^ 2) := Finset.sum_congr rfl (fun i _ => step i)
      _ = (-(γ * t ^ 2) / p * ∑ i, (A i) ^ 2) + (-p * ∑ i, (r i - P i) ^ 2) := by
        simp [Finset.mul_sum, Finset.sum_add_distrib]
  have h_integrand : ∀ r : ℝ³,
      Real.exp (-γ * ∑ i, (r i) ^ 2 - t ^ 2 * ∑ i, (r i - A i) ^ 2) =
      Real.exp (-(γ * t ^ 2) / p * ∑ i, (A i) ^ 2) * Real.exp (-p * ∑ i, (r i - P i) ^ 2) := by
    intro r
    calc
      Real.exp (-γ * ∑ i, (r i) ^ 2 - t ^ 2 * ∑ i, (r i - A i) ^ 2) = Real.exp ((-γ * ∑ i, (r i) ^ 2) + (-(t ^ 2) * ∑ i, (r i - A i) ^ 2)) := by ring_nf
      _ = Real.exp ((-(γ * t ^ 2) / p * ∑ i, (A i) ^ 2) + (-p * ∑ i, (r i - P i) ^ 2)) := by rw [h_exp_sum_eq r]
      _ = Real.exp (-(γ * t ^ 2) / p * ∑ i, (A i) ^ 2) * Real.exp (-p * ∑ i, (r i - P i) ^ 2) := by rw [Real.exp_add]
  set C := Real.exp (-(γ * t ^ 2) / p * ∑ i : Fin 3, (A i) ^ 2) with hC
  calc
    (∫ r : ℝ³, Real.exp (-γ * ∑ i, (r i) ^ 2 - t ^ 2 * ∑ i, (r i - A i) ^ 2))
        = (∫ r : ℝ³, C * Real.exp (-p * ∑ i, (r i - P i) ^ 2)) := by
          refine integral_congr_ae ?_; filter_upwards with r; rw [h_integrand r, hC]
    _ = C * (∫ r : ℝ³, Real.exp (-p * ∑ i, (r i - P i) ^ 2)) := by rw [integral_const_mul]
    _ = C * (∫ r : ℝ³, Real.exp (-p * ∑ i, (r i) ^ 2)) := by
      have h_trans := integral_sub_right_eq_self (μ := (volume : Measure ℝ³))
        (fun r : ℝ³ => Real.exp (-p * ∑ i, (r i) ^ 2)) P
      rw [← h_trans]; simp [Pi.sub_apply]
    _ = C * (Real.sqrt (π / p)) ^ 3 := by
      have h_gauss : (∫ r : ℝ³, Real.exp (-p * ∑ i, (r i) ^ 2)) = (Real.sqrt (π / p)) ^ 3 := by
        calc
          (∫ r : ℝ³, Real.exp (-p * ∑ i, (r i) ^ 2)) = (∫ r : ℝ³, ∏ i, Real.exp (-p * (r i) ^ 2)) := by
            refine integral_congr_ae ?_; filter_upwards with r; rw [Finset.mul_sum, ← Real.exp_sum]
          _ = (∫ x : ℝ, Real.exp (-p * x ^ 2)) ^ 3 := by
            rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => Real.exp (-p * x ^ 2))]
            simp [Fintype.card_fin]
          _ = (Real.sqrt (π / p)) ^ 3 := by rw [integral_gaussian p]
      rw [h_gauss]
    _ = (Real.sqrt (π / p)) ^ 3 * C := by ring
    _ = (Real.sqrt (π / (γ + t ^ 2))) ^ 3 * Real.exp (-(γ * t ^ 2) / (γ + t ^ 2) * ∑ i : Fin 3, (A i) ^ 2) := by rw [hC, hp]

/-! ## 6. Coulomb potential AE representation -/

/-- Almost-everywhere representation of the Coulomb kernel as a Gaussian integral:
  `1/‖r - A‖ = (2/√π) ∫_{Ioi 0} exp(-‖r-A‖² t²) dt`, valid away from the singular point `r = A`
(a null set). It is `one_div_sqrt_eq_integral_Ioi` applied to `s = ‖r-A‖²`. -/
lemma coulomb_eq_integral_ae (A : ℝ³) :
    (fun r => coulomb r A) =ᵐ[volume] fun r => (2 / Real.sqrt π) * ∫ t in Ioi (0 : ℝ), Real.exp (-(∑ i, (r i - A i) ^ 2) * t ^ 2) := by
  have h_ae_ne : ∀ᵐ r : (ℝ³), r ≠ A := by
    have h_null : volume ({A} : Set (ℝ³)) = 0 := measure_singleton A
    rw [ae_iff]; simp
  filter_upwards [h_ae_ne] with r hr
  dsimp [coulomb]
  have h_sq_pos : 0 < ∑ i : Fin 3, (r i - A i) ^ 2 := by
    by_contra! hle
    have h_sum_nonneg : 0 ≤ ∑ i : Fin 3, (r i - A i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have h_sum_zero : ∑ i : Fin 3, (r i - A i) ^ 2 = 0 := by linarith
    have h_zero := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _) |>.mp h_sum_zero
    have h_eq : ∀ i, r i = A i := by
      intro i; have hz := h_zero i (Finset.mem_univ i); nlinarith
    exact hr (funext h_eq)
  rw [one_div_sqrt_eq_integral_Ioi _ h_sq_pos]

/-! ## 7. Change of variables `u = t/√(γ+t²)` for the Boys-function integral -/

/-- The change of variables `u = t / √(γ + t²)`, which maps `Ioi 0` onto `Ioo 0 1`.
Applies to the 1D integral that results from the 3D Gaussian integration of the Coulomb identity:
`∫_{Ioi 0} (√(π/(γ+t²)))³ · exp(-γ·S·t²/(γ+t²)) dt = (√π)³/γ · boys₀(γ·S)`. -/
lemma integral_Ioi_gaussian_sqrt_to_boys0 (γ S : ℝ) (hγ : 0 < γ) :
    (∫ t in Ioi (0 : ℝ), ((Real.sqrt (π / (γ + t ^ 2))) ^ 3) *
      Real.exp (-(γ * t ^ 2) / (γ + t ^ 2) * S)) =
    ((Real.sqrt π) ^ 3 / γ) * boys0 (γ * S) := by
  set f := fun t : ℝ => t / Real.sqrt (γ + t ^ 2) with hf
  set f' := fun t : ℝ => γ / ((γ + t ^ 2) ^ (3/2 : ℝ)) with hf'
  have h_deriv (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : HasDerivWithinAt f (f' x) (Ioi (0 : ℝ)) x := by
    dsimp [f, f']
    exact (hasDerivAt_u_div_sqrt_add_sq γ hγ x).hasDerivWithinAt
  have h_mono : MonotoneOn f (Ioi (0 : ℝ)) := by
    intro a ha b hb hle
    rcases lt_or_eq_of_le hle with (hlt | heq)
    · exact ((strictMonoOn_u_div_sqrt_add_sq γ hγ) ha hb hlt).le
    · rw [heq]
  have h_image : f '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := image_Ioi_u_div_sqrt_add_sq γ hγ
  set g := fun u : ℝ => ((Real.sqrt π) ^ 3 / γ) * Real.exp (-(γ * S) * u ^ 2) with hg
  -- Key algebraic identity: the integrand equals f'(t) * g(f(t))
  have h_eq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : ((Real.sqrt (π / (γ + t ^ 2))) ^ 3) *
      Real.exp (-(γ * t ^ 2) / (γ + t ^ 2) * S) = f' t * g (f t) := by
    have hpos : 0 ≤ γ + t ^ 2 := by nlinarith
    -- (Real.sqrt (γ + t²))³ = (γ + t²)^(3/2)
    have h_sqrt_cube : (Real.sqrt (γ + t ^ 2)) ^ 3 = (γ + t ^ 2) ^ (3/2 : ℝ) := by
      calc
        (Real.sqrt (γ + t ^ 2)) ^ 3 = ((γ + t ^ 2) ^ (1/2 : ℝ)) ^ 3 := by rw [Real.sqrt_eq_rpow]
        _ = ((γ + t ^ 2) ^ (1/2 : ℝ)) ^ (3 : ℝ) := by norm_num
        _ = (γ + t ^ 2) ^ ((1/2 : ℝ) * (3 : ℝ)) := by rw [rpow_mul hpos (1/2 : ℝ) (3 : ℝ)]
        _ = (γ + t ^ 2) ^ (3/2 : ℝ) := by ring_nf
    -- (Real.sqrt (π/(γ+t²)))³ = (Real.sqrt π)³ / (γ+t²)^(3/2)
    have h_sqrt_pi_cube : (Real.sqrt (π / (γ + t ^ 2))) ^ 3 =
        ((Real.sqrt π) ^ 3) / ((γ + t ^ 2) ^ (3/2 : ℝ)) := by
      rw [Real.sqrt_div (by positivity : 0 ≤ π) _]
      calc
        ((Real.sqrt π) / Real.sqrt (γ + t ^ 2)) ^ 3 = (Real.sqrt π) ^ 3 / (Real.sqrt (γ + t ^ 2)) ^ 3 := by ring
        _ = (Real.sqrt π) ^ 3 / ((γ + t ^ 2) ^ (3/2 : ℝ)) := by rw [h_sqrt_cube]
    -- f(t)² = t²/(γ+t²)
    have h_sq : (f t) ^ 2 = t ^ 2 / (γ + t ^ 2) := by
      dsimp [f]
      calc
        (t / Real.sqrt (γ + t ^ 2)) ^ 2 = t ^ 2 / (Real.sqrt (γ + t ^ 2)) ^ 2 := by ring
        _ = t ^ 2 / (γ + t ^ 2) := by rw [Real.sq_sqrt hpos]
    rw [h_sqrt_pi_cube]
    rw [hg]
    dsimp
    rw [h_sq]
    dsimp [f', f]
    field_simp [hγ.ne']
  -- Apply the change-of-variables lemma
  calc
    (∫ t in Ioi (0 : ℝ), ((Real.sqrt (π / (γ + t ^ 2))) ^ 3) *
        Real.exp (-(γ * t ^ 2) / (γ + t ^ 2) * S))
      = (∫ t in Ioi (0 : ℝ), f' t * g (f t)) := by
        refine setIntegral_congr_ae measurableSet_Ioi ?_
        filter_upwards with t using h_eq t
    _ = (∫ t in Ioi (0 : ℝ), f' t • g (f t)) := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards with t; simp [smul_eq_mul]
    _ = (∫ u in f '' Ioi (0 : ℝ), g u) :=
      (integral_image_eq_integral_deriv_smul_of_monotoneOn
        measurableSet_Ioi h_deriv h_mono g).symm
    _ = (∫ u in Ioo (0 : ℝ) 1, g u) := by rw [h_image]
    _ = (∫ u in Ioc (0 : ℝ) 1, g u) := by rw [integral_Ioc_eq_integral_Ioo]
    _ = (∫ u in (0 : ℝ)..1, g u) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    _ = ((Real.sqrt π) ^ 3 / γ) * (∫ u in (0 : ℝ)..1, Real.exp (-(γ * S) * u ^ 2)) := by
      rw [hg]
      simp [intervalIntegral.integral_const_mul]
    _ = ((Real.sqrt π) ^ 3 / γ) * boys0 (γ * S) := rfl

/-! ## 8. Core Coulomb identity -/

/-- The cubed `√(π/(γ+t²))` is integrable on `Ioi 0`: bounded on `Ioc 0 1` (continuous) and
dominated by `π^(3/2) · t^(-3)` on `Ioi 1`, both integrable. -/
private lemma integrableOn_sqrt_pi_div_pow3 (γ : ℝ) (hγ : 0 < γ) :
    IntegrableOn (fun t : ℝ => (Real.sqrt (π / (γ + t ^ 2))) ^ 3) (Ioi (0 : ℝ)) volume := by
  set g : ℝ → ℝ := fun t => (Real.sqrt (π / (γ + t ^ 2))) ^ 3
  have hg_cont : Continuous g := by
    refine (Real.continuous_sqrt.comp (continuous_const.div
      (continuous_const.add (continuous_id.pow 2)) ?_)).pow 3
    intro x
    have : 0 < γ + x ^ 2 := by nlinarith
    exact this.ne'
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from
    (Ioc_union_Ioi_eq_Ioi (le_of_lt (by norm_num : (0 : ℝ) < 1))).symm]
  refine IntegrableOn.union ?_ ?_
  · exact (hg_cont.continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self
  · refine Integrable.mono' (g := fun t => π ^ ((3 : ℝ) / 2) * t ^ (-(3 : ℝ)))
      (Integrable.const_mul (integrableOn_Ioi_rpow_of_lt
        (by norm_num : (-(3 : ℝ)) < -1) (by norm_num : (0 : ℝ) < 1)) _)
      hg_cont.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
    filter_upwards with t (ht1 : (1 : ℝ) < t)
    have ht_pos : 0 < t := by linarith
    have h_t_sq : t ^ 2 ≤ γ + t ^ 2 := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h_le : (Real.sqrt (π / (γ + t ^ 2))) ^ 3 ≤ (Real.sqrt (π / t ^ 2)) ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_left (by positivity) (by positivity) h_t_sq)) 3
    have h_sqrt_pi : (Real.sqrt π) ^ 3 = π ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (π ^ ((1 : ℝ) / 2)) 3,
        ← Real.rpow_mul Real.pi_nonneg]
      norm_num
    have h_rhs : (Real.sqrt (π / t ^ 2)) ^ 3 = π ^ ((3 : ℝ) / 2) * t ^ (-(3 : ℝ)) := by
      rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq ht_pos.le, div_pow, h_sqrt_pi,
        show t ^ 3 = t ^ (3 : ℝ) by rw [← Real.rpow_natCast]; norm_num,
        div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
    linarith

/-- For each `t`, the 3D Gaussian `exp(-γ|r|² - t²|r-A|²)` is integrable in `r`,
since it is dominated by the integrable `exp(-γ|r|²)`. -/
private lemma integrable_gaussian_combined (γ t : ℝ) (hγ : 0 < γ) (A : ℝ³) :
    Integrable (fun r : ℝ³ =>
      Real.exp (-γ * ∑ i, (r i) ^ 2 - t ^ 2 * ∑ i, (r i - A i) ^ 2)) volume := by
  have h_dom_int : Integrable (fun r : ℝ³ => Real.exp (-γ * ∑ i, (r i) ^ 2)) volume := by
    have h_eq : (fun r : ℝ³ => Real.exp (-γ * ∑ i, (r i) ^ 2)) =
                (fun r : ℝ³ => ∏ i, Real.exp (-γ * (r i) ^ 2)) := by
      funext r; rw [Finset.mul_sum, ← Real.exp_sum]
    rw [h_eq]
    exact MeasureTheory.Integrable.fintype_prod (μ := fun _ => volume)
      (fun _ => integrable_exp_neg_mul_sq hγ)
  refine h_dom_int.mono' (by fun_prop) ?_
  · refine Filter.Eventually.of_forall (fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_exp.mpr ?_
    have h_t2_nn : 0 ≤ t ^ 2 := sq_nonneg _
    have h_S_nn : 0 ≤ ∑ i : Fin 3, (r i - A i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have := mul_nonneg h_t2_nn h_S_nn
    linarith

/-- Integrability of `exp(-γ|r|² - t²|r-A|²)` on `ℝ³ × Ioi(0)` with respect to the product
Lebesgue measure. This justifies the Fubini swap in the nuclear-attraction identity.
The integrand is nonnegative, measurable, and its iterated integral (inner t, outer r)
equals the nuclear-attraction integral `∫ exp(-γ|r|²)/|r-A| dr`, which converges in ℝ³. -/
lemma integrable_prod_gaussian_coulomb (γ : ℝ) (hγ : 0 < γ) (A : ℝ³) :
    Integrable (Function.uncurry (fun (r : ℝ³) (t : ℝ) =>
      Real.exp (-γ * ∑ i, (r i) ^ 2) *
      ((Ioi (0 : ℝ)).indicator (fun t' : ℝ => Real.exp (-(∑ i, (r i - A i) ^ 2) * t' ^ 2)) t)))
      (volume.prod volume) := by
  set f : ℝ³ × ℝ → ℝ := fun p =>
      Real.exp (-γ * ∑ i, (p.1 i) ^ 2) *
      ((Ioi (0 : ℝ)).indicator
        (fun t' : ℝ => Real.exp (-(∑ i, (p.1 i - A i) ^ 2) * t' ^ 2)) p.2)
    with hfdef
  change Integrable f (volume.prod volume)
  -- Rewrite `f` as a single indicator of a jointly continuous Gaussian.
  have hf_eq : f = ({p : ℝ³ × ℝ | p.2 ∈ Ioi (0 : ℝ)}).indicator
      (fun p => Real.exp (-γ * ∑ i, (p.1 i) ^ 2) *
                Real.exp (-(∑ i, (p.1 i - A i) ^ 2) * p.2 ^ 2)) := by
    funext p
    simp only [hfdef, Set.indicator_apply, mem_ofPred_eq, mem_Ioi]
    split_ifs <;> simp
  have hf_meas : Measurable f := by
    rw [hf_eq]
    refine Measurable.indicator ?_ (measurable_snd measurableSet_Ioi)
    fun_prop
  have hf_nonneg : ∀ p, 0 ≤ f p := by
    intro p
    change 0 ≤ Real.exp _ * _
    refine mul_nonneg (Real.exp_nonneg _) ?_
    by_cases ht : p.2 ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ht]; exact Real.exp_nonneg _
    · rw [Set.indicator_of_notMem ht]
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nonneg)]
  have h_aemeas : AEMeasurable (fun p => ENNReal.ofReal (f p)) (volume.prod volume) :=
    (ENNReal.continuous_ofReal.measurable.comp hf_meas).aemeasurable
  -- Tonelli (outer t, inner r), then bound the inner Gaussian integral via Lemma 5.
  rw [lintegral_prod_symm _ h_aemeas]
  have h_inner_le : ∀ t : ℝ, ∫⁻ r, ENNReal.ofReal (f (r, t)) ∂volume ≤
      (Ioi (0 : ℝ)).indicator
        (fun t : ℝ => ENNReal.ofReal ((Real.sqrt (π / (γ + t ^ 2))) ^ 3)) t := by
    intro t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have h_inner_eq : ∀ r : ℝ³, f (r, t) =
          Real.exp (-γ * ∑ i, (r i) ^ 2 - t ^ 2 * ∑ i, (r i - A i) ^ 2) := by
        intro r
        change Real.exp _ * _ = _
        rw [Set.indicator_of_mem ht, ← Real.exp_add]
        congr 1; ring
      have hcongr : (fun r => ENNReal.ofReal (f (r, t))) =
          (fun r => ENNReal.ofReal
            (Real.exp (-γ * ∑ i, (r i) ^ 2 - t ^ 2 * ∑ i, (r i - A i) ^ 2))) := by
        funext r; rw [h_inner_eq]
      rw [hcongr,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussian_combined γ t hγ A)
          (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)),
        integral_exp_combined_3d γ t hγ A, Set.indicator_of_mem ht]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_pow_nn : 0 ≤ (Real.sqrt (π / (γ + t ^ 2))) ^ 3 := by positivity
      have h_exp_le_one :
          Real.exp (-(γ * t ^ 2) / (γ + t ^ 2) * ∑ i : Fin 3, (A i) ^ 2) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have h_pos : 0 < γ + t ^ 2 := by nlinarith
        have h_S_nn : 0 ≤ ∑ i : Fin 3, (A i) ^ 2 :=
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        have h_factor_nn : 0 ≤ γ * t ^ 2 := by positivity
        have h_inside : 0 ≤ γ * t ^ 2 / (γ + t ^ 2) := div_nonneg h_factor_nn h_pos.le
        have h_neg : -(γ * t ^ 2) / (γ + t ^ 2) ≤ 0 := by rw [neg_div]; linarith
        exact mul_nonpos_of_nonpos_of_nonneg h_neg h_S_nn
      have hmul := mul_le_mul_of_nonneg_left h_exp_le_one h_pow_nn
      linarith
    · have h_zero : ∀ r, f (r, t) = 0 := by
        intro r; change Real.exp _ * _ = _
        rw [Set.indicator_of_notMem ht, mul_zero]
      simp only [h_zero, ENNReal.ofReal_zero, lintegral_zero]
      rw [Set.indicator_of_notMem ht]
  calc ∫⁻ t, ∫⁻ r, ENNReal.ofReal (f (r, t)) ∂volume ∂volume
      ≤ ∫⁻ t, (Ioi (0 : ℝ)).indicator
          (fun t : ℝ => ENNReal.ofReal ((Real.sqrt (π / (γ + t ^ 2))) ^ 3)) t ∂volume :=
        lintegral_mono h_inner_le
    _ = ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((Real.sqrt (π / (γ + t ^ 2))) ^ 3) ∂volume :=
        lintegral_indicator measurableSet_Ioi _
    _ < ⊤ := IntegrableOn.setLIntegral_lt_top (integrableOn_sqrt_pi_div_pow3 γ hγ)

/-- Core Coulomb–Gaussian identity: for `0 < γ`,
  `∫ exp(-γ‖r‖²) · (1/‖r-A‖) dr = (2π/γ) · boys0(γ · ‖A‖²)`.

This is the building block of both the nuclear-attraction and electron-repulsion integrals: the
Coulomb kernel is replaced by its AE Gaussian form, the integrals are swapped (Fubini, justified
by `integrable_prod_gaussian_coulomb`), the inner 3D Gaussian is evaluated
(`integral_exp_combined_3d`), and the remaining 1D integral is reduced to `boys0` by the change
of variables of section 7. -/
lemma integral_exp_neg_mul_sq_coulomb (γ : ℝ) (hγ : 0 < γ) (A : ℝ³) :
    (∫ r : ℝ³, Real.exp (-γ * ∑ i, (r i) ^ 2) * coulomb r A) = (2 * π / γ) * boys0 (γ * ∑ i, (A i) ^ 2) := by
  set S := ∑ i : Fin 3, (A i) ^ 2 with hS
  -- Step 1: Replace coulomb by its AE integral representation (Lemma 6)
  have h_coulomb_ae := coulomb_eq_integral_ae A
  have h_int_ae : (fun r => Real.exp (-γ * ∑ i, (r i) ^ 2) * coulomb r A) =ᵐ[volume]
      fun r => (2 / Real.sqrt π) * (Real.exp (-γ * ∑ i, (r i) ^ 2) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-(∑ i, (r i - A i) ^ 2) * t ^ 2))) := by
    filter_upwards [h_coulomb_ae] with r hr
    rw [hr]; ring
  rw [integral_congr_ae h_int_ae, integral_const_mul]
  -- Step 2: Swap the r and t integrals via Fubini
  have h_int := integrable_prod_gaussian_coulomb γ hγ A
  have h_swap : (∫ r : ℝ³, Real.exp (-γ * ∑ i, (r i) ^ 2) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-(∑ i, (r i - A i) ^ 2) * t ^ 2))) =
      (∫ t in Ioi (0 : ℝ), (∫ r : ℝ³,
        Real.exp (-γ * ∑ i, (r i) ^ 2 - t ^ 2 * ∑ i, (r i - A i) ^ 2))) := by
    set f := fun (r : ℝ³) => Real.exp (-γ * ∑ i, (r i) ^ 2) with hf
    set g := fun (r : ℝ³) (t : ℝ) => Real.exp (-(∑ i, (r i - A i) ^ 2) * t ^ 2) with hg
    calc
      (∫ r : ℝ³, f r * (∫ t in Ioi (0 : ℝ), g r t))
        = (∫ r : ℝ³, (∫ t : ℝ, f r *
            ((Ioi (0 : ℝ)).indicator (g r) t))) := by
          refine integral_congr_ae ?_
          filter_upwards with r
          rw [(integral_indicator measurableSet_Ioi (μ := volume) (f := g r)).symm, integral_const_mul]
      _ = (∫ t : ℝ, (∫ r : ℝ³, f r *
            ((Ioi (0 : ℝ)).indicator (g r) t))) :=
        integral_integral_swap h_int
      _ = (∫ t : ℝ, ((Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) *
            (∫ r : ℝ³, f r * g r t)) := by
          refine integral_congr_ae ?_
          filter_upwards with t
          have h_ind_mul (r : ℝ³) : ((Ioi (0 : ℝ)).indicator (g r) t) =
              ((Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) * g r t := by
            by_cases ht : t ∈ Ioi (0 : ℝ)
            · simp [Set.indicator, ht]
            · simp [Set.indicator, ht]
          calc
            (∫ r : ℝ³, f r * ((Ioi (0 : ℝ)).indicator (g r) t))
                = (∫ r : ℝ³, f r * (((Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) * g r t)) := by
              refine integral_congr_ae ?_
              filter_upwards with r
              rw [h_ind_mul r]
            _ = (∫ r : ℝ³, ((Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) * (f r * g r t)) := by
              refine integral_congr_ae ?_
              filter_upwards with r; ring
            _ = ((Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) *
                (∫ r : ℝ³, f r * g r t) := by
              rw [integral_const_mul]
      _ = (∫ t : ℝ, ((Ioi (0 : ℝ)).indicator (fun t' => (∫ r : ℝ³, f r * g r t'))) t) := by
          refine integral_congr_ae ?_
          filter_upwards with t
          simp [Set.indicator, Set.mem_Ioi]
      _ = (∫ t in Ioi (0 : ℝ), (∫ r : ℝ³, f r * g r t)) :=
        integral_indicator measurableSet_Ioi
      _ = (∫ t in Ioi (0 : ℝ), (∫ r : ℝ³,
            Real.exp (-γ * ∑ i, (r i) ^ 2 - t ^ 2 * ∑ i, (r i - A i) ^ 2))) := by
          refine setIntegral_congr_ae measurableSet_Ioi ?_
          filter_upwards with t ht
          refine integral_congr_ae ?_
          filter_upwards with r
          dsimp [f, g]
          rw [← Real.exp_add]
          ring_nf
  rw [h_swap]
  -- Step 3: Apply the 3D Gaussian integral formula (Lemma 5)
  have h_inner (t : ℝ) : (∫ r : ℝ³,
      Real.exp (-γ * ∑ i, (r i) ^ 2 - t ^ 2 * ∑ i, (r i - A i) ^ 2)) =
      ((Real.sqrt (π / (γ + t ^ 2))) ^ 3) *
        Real.exp (-(γ * t ^ 2) / (γ + t ^ 2) * S) := by
    rw [integral_exp_combined_3d γ t hγ A, hS]
  simp_rw [h_inner]
  -- Step 4: Change of variables in the remaining 1D integral
  rw [integral_Ioi_gaussian_sqrt_to_boys0 γ S hγ]
  -- Step 5: Simplify the constant factor
  calc
    (2 / Real.sqrt π) * (((Real.sqrt π) ^ 3 / γ) * boys0 (γ * S))
        = ((2 / Real.sqrt π) * ((Real.sqrt π) ^ 3 / γ)) * boys0 (γ * S) := by ring
    _ = (2 * π / γ) * boys0 (γ * S) := by
      have h_sqrt_sq : (Real.sqrt π) ^ 2 = π := Real.sq_sqrt (by positivity : 0 ≤ π)
      field_simp
      ring_nf
      rw [h_sqrt_sq]
      ring
    _ = (2 * π / γ) * boys0 (γ * ∑ i : Fin 3, (A i) ^ 2) := by rw [hS]

/-! ## 9. Nuclear attraction integral -/

/-- Closed form of the s-type nuclear-attraction integral. For `0 < α`, `0 < β`,
  `⟨φ_α^{R₁} | 1/‖r-C‖ | φ_β^{R₂}⟩ = (2π/(α+β)) · K · boys0((α+β) · ‖P - C‖²)`,
where `P = (αR₁+βR₂)/(α+β)` is the Gaussian product center and
`K = exp(-αβ/(α+β) · ‖R₁-R₂‖²)` is the product-theorem prefactor. The Gaussian product theorem
collapses the two-center bra-ket to a single Gaussian at `P` against the nucleus at `C`, after
which `integral_exp_neg_mul_sq_coulomb` applies. -/
theorem nuclearAttraction_primitiveGTO_s
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (R₁ R₂ C : ℝ³) :
    nuclearAttraction C (primitiveGTO_s α R₁) (primitiveGTO_s β R₂) =
      (2 * π / (α + β)) *
        Real.exp (-(α * β) / (α + β) * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) *
        boys0 ((α + β) * ∑ i : Fin 3, ((α * R₁ i + β * R₂ i) / (α + β) - C i) ^ 2) := by
  set γ := α + β with hγ
  have hγpos : 0 < γ := by linarith
  set K := Real.exp (-(α * β) / γ * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) with hK
  set P : ℝ³ := fun i => (α * R₁ i + β * R₂ i) / γ with hP
  have h_prod (r : ℝ³) : primitiveGTO_s α R₁ r * primitiveGTO_s β R₂ r = K * Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2) := by
    dsimp [K, P, γ]
    simp only [primitiveGTO_s, primitiveGTO, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsq : ∀ x a b : ℝ, -α * (x - a) ^ 2 + -β * (x - b) ^ 2 =
        -(α * β) / (α + β) * (a - b) ^ 2 + -(α + β) * (x - (α * a + β * b) / (α + β)) ^ 2 := by
      intro x a b; field_simp [show α + β ≠ 0 from by linarith]; ring
    calc
      -α * ∑ i : Fin 3, (r i - R₁ i) ^ 2 + -β * ∑ i : Fin 3, (r i - R₂ i) ^ 2
          = ∑ i : Fin 3, (-α * (r i - R₁ i) ^ 2 + -β * (r i - R₂ i) ^ 2) := by
            simp [Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ i : Fin 3, (-(α * β) / (α + β) * (R₁ i - R₂ i) ^ 2 + -(α + β) * (r i - P i) ^ 2) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            dsimp [P]; rw [hsq (r i) (R₁ i) (R₂ i)]
      _ = (-(α * β) / (α + β) * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) + (-(α + β) * ∑ i : Fin 3, (r i - P i) ^ 2) := by
        simp [Finset.mul_sum, Finset.sum_add_distrib]
  unfold nuclearAttraction
  calc
    (∫ r : ℝ³, primitiveGTO_s α R₁ r * coulomb r C * primitiveGTO_s β R₂ r)
        = (∫ r : ℝ³, (primitiveGTO_s α R₁ r * primitiveGTO_s β R₂ r) * coulomb r C) := by
          refine integral_congr_ae ?_; filter_upwards with r; ring
    _ = (∫ r : ℝ³, K * (Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2) * coulomb r C)) := by
      refine integral_congr_ae ?_
      filter_upwards with r; rw [h_prod r]; ring
    _ = K * (∫ r : ℝ³, Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2) * coulomb r C) := by
      rw [integral_const_mul]
    _ = K * (∫ r : ℝ³, Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2) * coulomb r (C - P)) := by
      have h_coulomb_sub : ∀ r, coulomb (r - P) (C - P) = coulomb r C := by
        intro r
        calc
          coulomb (r - P) (C - P) = 1 / Real.sqrt (∑ i, ((r - P) i - (C - P) i) ^ 2) := rfl
          _ = 1 / Real.sqrt (∑ i, (r i - C i) ^ 2) := by
            congr 1
            simp [Pi.sub_apply]
          _ = coulomb r C := rfl
      have h_int_eq : (∫ r : ℝ³, Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2) * coulomb r C) =
          (∫ r : ℝ³, Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2) * coulomb r (C - P)) := by
        have h_trans := integral_sub_right_eq_self (μ := (volume : Measure ℝ³))
          (fun r : ℝ³ => Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2) * coulomb r (C - P)) P
        calc
          (∫ r : ℝ³, Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2) * coulomb r C) =
              (∫ r : ℝ³, Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2) * coulomb (r - P) (C - P)) := by
            refine integral_congr_ae ?_
            filter_upwards with r; rw [h_coulomb_sub r]
          _ = (∫ r : ℝ³, Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2) * coulomb r (C - P)) := by
            simpa [Pi.sub_apply] using h_trans
      rw [h_int_eq]
    _ = K * ((2 * π / γ) * boys0 (γ * ∑ i : Fin 3, ((C - P) i) ^ 2)) := by
      rw [integral_exp_neg_mul_sq_coulomb γ hγpos (C - P)]
    _ = (2 * π / (α + β)) * Real.exp (-(α * β) / (α + β) * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) *
        boys0 ((α + β) * ∑ i : Fin 3, ((α * R₁ i + β * R₂ i) / (α + β) - C i) ^ 2) := by
      dsimp [K, P, γ]
      have h_sum_eq : (∑ i : Fin 3, ((C - fun i => (α * R₁ i + β * R₂ i) / (α + β)) i) ^ 2) =
          (∑ i : Fin 3, ((α * R₁ i + β * R₂ i) / (α + β) - C i) ^ 2) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [Pi.sub_apply]; ring
      calc
        Real.exp (-(α * β) / (α + β) * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) *
            ((2 * π / (α + β)) * boys0 ((α + β) * ∑ i : Fin 3, ((C - fun i => (α * R₁ i + β * R₂ i) / (α + β)) i) ^ 2))
            = (2 * π / (α + β)) * Real.exp (-(α * β) / (α + β) * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) *
              boys0 ((α + β) * ∑ i : Fin 3, ((C - fun i => (α * R₁ i + β * R₂ i) / (α + β)) i) ^ 2) := by ring
        _ = (2 * π / (α + β)) * Real.exp (-(α * β) / (α + β) * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) *
              boys0 ((α + β) * ∑ i : Fin 3, ((α * R₁ i + β * R₂ i) / (α + β) - C i) ^ 2) := by rw [h_sum_eq]

/-! ## 10. Change of variables for the ERI identity -/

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

/-! ## 11. Electron repulsion integral -/

/-- Closed form of the s-type two-electron repulsion integral (ERI). For positive exponents,
  `(φ₁ φ₂ | φ₃ φ₄) = (2 π^(5/2)) / (p · q · √(p+q)) · K₁ · K₂ · boys0(pq/(p+q) · ‖P-Q‖²)`,
where `p = α₁+α₂`, `q = α₃+α₄` are the pair exponents, `P = (α₁R₁+α₂R₂)/p`,
`Q = (α₃R₃+α₄R₄)/q` the pair product centers, and `K₁`, `K₂` the product-theorem prefactors.
The inner `r₂` integral is a nuclear-attraction-type integral yielding `boys0(q·‖r₁-Q‖²)`; the
outer `r₁` integral is then a second Coulomb–Gaussian identity (via the change of variables of
section 10) yielding `boys0(pq/(p+q)·‖P-Q‖²)`. -/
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
section 10), factored out for reuse in `eriMomentν_zero`. -/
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

/-! ## 12. Higher angular momentum: Coulomb moment auxiliaries and the Boys reduction

The s-type results above express the Coulomb integrals in terms of `boys0`. For general angular
momentum the Gaussian product theorem still localizes the bra/ket to a single Gaussian, but the
polynomial prefactor `∏ᵢ (rᵢ+Aᵢ)^lᵢ (rᵢ+Bᵢ)^mᵢ` survives. Expanding it by the binomial theorem
leaves a finite sum of **Coulomb moment integrals** — moments of a single Gaussian against the
Coulomb kernel — which reduce to the higher Boys functions `boys n`.

We isolate these moments as the auxiliaries `coulombMomentν` (one-electron) and `eriMomentν`
(two-electron). Their evaluation is governed by a base case (the s-type identity already proved
above) and the McMurchie–Davidson transfer recurrences, which raise a Cartesian moment by one unit
in a coordinate in exchange for a partial derivative of the moment with respect to the Coulomb
center. Iterating the recurrence expresses every moment as a derivative (in `D` or `W`) of the base
`boys0`, hence (via `boys_iteratedDeriv`) as a finite linear combination of `boys n`.

The statements below are asserted without proof; they are the scaffold for a future derivation.
Each main theorem specializes, at `l = m = 0`, to the corresponding s-type result of sections 9/11.
-/

/-- The one-electron Coulomb moment: the Gaussian-weighted integral of a monomial `∏ᵢ rᵢ^νᵢ`
against the Coulomb kernel `1/‖r - D‖`,
  `coulombMomentν ν γ D = ∫ ∏ᵢ rᵢ^νᵢ · exp(-γ·‖r‖²) · (1/‖r-D‖) dr`.
For `ν = 0` this is `integral_exp_neg_mul_sq_coulomb`, i.e. `(2π/γ)·boys0(γ·‖D‖²)`. -/
noncomputable def coulombMomentν (ν : Fin 3 → ℕ) (γ : ℝ) (D : ℝ³) : ℝ :=
  ∫ r : ℝ³, (∏ i : Fin 3, r i ^ ν i) * Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2) * coulomb r D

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

/-! ### Integrability infrastructure for the moment recurrences -/

/-- 1D polynomial-Gaussian integrability: `|x|^k · exp(-γ·x²)` is integrable for `0 < γ`
(from `integrable_rpow_mul_exp_neg_mul_sq` on `Ioi 0` and negation invariance). -/
private lemma integrable_abs_pow_mul_exp_1d (k : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    Integrable (fun x : ℝ => |x| ^ k * Real.exp (-γ * x ^ 2)) volume := by
  set f : ℝ → ℝ := fun x => |x| ^ k * Real.exp (-γ * x ^ 2) with hf
  have hIoi : IntegrableOn f (Ioi (0:ℝ)) volume := by
    have h := (@integrable_rpow_mul_exp_neg_mul_sq γ hγ (k : ℝ)
      (by have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)).integrableOn (s := Ioi (0:ℝ))
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    simp only [hf, abs_of_pos hx, Real.rpow_natCast]
  have hIio : IntegrableOn f (Iio (0:ℝ)) volume := by
    have hneg := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2 hIoi
    rw [show (fun x : ℝ => -x) ⁻¹' (Ioi (0:ℝ)) = Iio (0:ℝ) from by ext x; simp] at hneg
    have hev : ((fun x : ℝ => |x| ^ k * Real.exp (-γ * x ^ 2)) ∘ (fun x => -x)) = f := by
      funext x; simp [hf, abs_neg]
    rw [hev] at hneg
    exact hneg
  have hIic : IntegrableOn f (Iic (0:ℝ)) volume := by
    rw [← Iio_union_right]
    exact hIio.union (integrableOn_singleton (by finiteness) (by simp))
  have hIci : IntegrableOn f (Ici (0:ℝ)) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hIoi
  rw [← integrableOn_univ, ← Iic_union_Ici (a := (0:ℝ))]
  exact hIic.union hIci

/-- Polynomial-Gaussian integrability on `ℝ³`: `∏ᵢ |rᵢ|^νᵢ · exp(-γ‖r‖²)` is integrable
for `0 < γ` (a product of 1D integrable functions). -/
private lemma integrable_poly_abs_mul_exp_3d (ν : Fin 3 → ℕ) (γ : ℝ) (hγ : 0 < γ) :
    Integrable (fun r : ℝ³ => (∏ i : Fin 3, |r i| ^ ν i) *
      Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) volume := by
  have h_eq : (fun r : ℝ³ => (∏ i : Fin 3, |r i| ^ ν i) *
      Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) =
      fun r : ℝ³ => ∏ i : Fin 3, (|r i| ^ ν i * Real.exp (-γ * (r i) ^ 2)) := by
    funext r
    rw [show -γ * ∑ i : Fin 3, (r i) ^ 2 = ∑ i : Fin 3, -γ * (r i) ^ 2 by simp [Finset.mul_sum],
      Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [h_eq]
  exact MeasureTheory.Integrable.fintype_prod (μ := fun _ => volume)
    (fun i => integrable_abs_pow_mul_exp_1d (ν i) γ hγ)

/-- Elementary sup bound: `|x|^k · exp(-γx²) ≤ exp(k²/(4γ))`, from `|x|^k ≤ exp(k|x|)`
(using `u ≤ e^u`) and completing the square in the exponent. -/
private lemma abs_pow_mul_exp_le (k : ℕ) (γ : ℝ) (hγ : 0 < γ) (x : ℝ) :
    |x| ^ k * Real.exp (-γ * x ^ 2) ≤ Real.exp ((k : ℝ) ^ 2 / (4 * γ)) := by
  have h1 : |x| ^ k ≤ Real.exp ((k : ℝ) * |x|) := by
    have h : |x| ≤ Real.exp |x| := by
      have h0 := add_one_le_exp |x|
      have : 0 ≤ |x| := abs_nonneg x
      linarith
    calc |x| ^ k ≤ (Real.exp |x|) ^ k := pow_le_pow_left₀ (abs_nonneg _) h _
      _ = Real.exp ((k : ℝ) * |x|) := by
          rw [← Real.exp_nat_mul]
  have h2 : (k : ℝ) * |x| - γ * x ^ 2 ≤ (k : ℝ) ^ 2 / (4 * γ) := by
    have hsq : (0:ℝ) ≤ γ * (|x| - (k : ℝ) / (2 * γ)) ^ 2 := by positivity
    have hsq_abs : x ^ 2 = |x| ^ 2 := by rw [sq_abs]
    have hexp : γ * (|x| - (k : ℝ) / (2 * γ)) ^ 2 =
        γ * |x| ^ 2 - (k : ℝ) * |x| + (k : ℝ) ^ 2 / (4 * γ) := by
      field_simp [hγ.ne']; ring
    rw [hsq_abs]
    linarith
  calc |x| ^ k * Real.exp (-γ * x ^ 2)
      ≤ Real.exp ((k : ℝ) * |x|) * Real.exp (-γ * x ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = Real.exp ((k : ℝ) * |x| - γ * x ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((k : ℝ) ^ 2 / (4 * γ)) := Real.exp_le_exp.mpr h2

/-- The 3D polynomial-Gaussian is bounded by the explicit constant `∏ᵢ exp((νᵢ)²/(4γ))`. -/
private lemma poly_gauss_le (ν : Fin 3 → ℕ) (γ : ℝ) (hγ : 0 < γ) (r : ℝ³) :
    (∏ i : Fin 3, |r i| ^ ν i) * Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2) ≤
      ∏ i : Fin 3, Real.exp ((ν i : ℝ) ^ 2 / (4 * γ)) := by
  have h_eq : (∏ i : Fin 3, |r i| ^ ν i) * Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2) =
      ∏ i : Fin 3, (|r i| ^ ν i * Real.exp (-γ * (r i) ^ 2)) := by
    rw [show -γ * ∑ i : Fin 3, (r i) ^ 2 = ∑ i : Fin 3, -γ * (r i) ^ 2 by simp [Finset.mul_sum],
      Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [h_eq]
  exact Finset.prod_le_prod (fun i _ => by positivity)
    (fun i _ => abs_pow_mul_exp_le (ν i) γ hγ (r i))

/-- The shifted 3D Gaussian integral `∫ exp(-t²‖r-D‖²) dr = (√(π/t²))³` for `0 < t`. -/
private lemma integral_exp_sq_shift (t : ℝ) (_ht : 0 < t) (D : ℝ³) :
    (∫ r : ℝ³, Real.exp (-t ^ 2 * ∑ i, (r i - D i) ^ 2)) = (Real.sqrt (π / t ^ 2)) ^ 3 := by
  calc (∫ r : ℝ³, Real.exp (-t ^ 2 * ∑ i, (r i - D i) ^ 2))
      = ∫ r : ℝ³, ∏ i, Real.exp (-t ^ 2 * (r i - D i) ^ 2) := by
        refine integral_congr_ae ?_; filter_upwards with r
        rw [Finset.mul_sum, ← Real.exp_sum]
    _ = ∏ i : Fin 3, (∫ x : ℝ, Real.exp (-t ^ 2 * (x - D i) ^ 2)) :=
        integral_fintype_prod_volume_eq_prod (fun i x => Real.exp (-t ^ 2 * (x - D i) ^ 2))
    _ = ∏ _i : Fin 3, (∫ x : ℝ, Real.exp (-t ^ 2 * x ^ 2)) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        exact integral_sub_right_eq_self (μ := (volume : Measure ℝ))
          (fun x => Real.exp (-t ^ 2 * x ^ 2)) (D i)
    _ = (∫ x : ℝ, Real.exp (-t ^ 2 * x ^ 2)) ^ 3 := by
        simp [Finset.prod_const, Fintype.card_fin]
    _ = (Real.sqrt (π / t ^ 2)) ^ 3 := by
        rw [integral_gaussian (t ^ 2)]

/-- The shifted 3D Gaussian `exp(-t²‖r-D‖²)` is integrable for `0 < t`. -/
private lemma integrable_exp_sq_shift (t : ℝ) (ht : 0 < t) (D : ℝ³) :
    Integrable (fun r : ℝ³ => Real.exp (-t ^ 2 * ∑ i, (r i - D i) ^ 2)) volume := by
  have h_eq : (fun r : ℝ³ => Real.exp (-t ^ 2 * ∑ i, (r i - D i) ^ 2)) =
      fun r : ℝ³ => ∏ i, Real.exp (-t ^ 2 * (r i - D i) ^ 2) := by
    funext r; rw [Finset.mul_sum, ← Real.exp_sum]
  rw [h_eq]
  exact MeasureTheory.Integrable.fintype_prod (μ := fun _ => volume)
    (fun i => (integrable_exp_neg_mul_sq (by positivity : (0:ℝ) < t ^ 2)).comp_sub_right (D i))

/-- `(√(π/t²))³ = π^(3/2) · t^(-3)` for `0 < t` (rpow form, for integrability bounds). -/
private lemma sqrt_pi_div_sq_cube (t : ℝ) (ht : 0 < t) :
    (Real.sqrt (π / t ^ 2)) ^ 3 = π ^ ((3 : ℝ) / 2) * t ^ (-(3 : ℝ)) := by
  have h_sqrt_pi : (Real.sqrt π) ^ 3 = π ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (π ^ ((1 : ℝ) / 2)) 3,
      ← Real.rpow_mul Real.pi_nonneg]
    norm_num
  rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq ht.le, div_pow, h_sqrt_pi,
    show t ^ 3 = t ^ (3 : ℝ) by rw [← Real.rpow_natCast]; norm_num,
    div_eq_mul_inv, ← Real.rpow_neg ht.le]

/-- Joint integrability of the polynomial–Gaussian–Coulomb integrand on `ℝ³ × Ioi 0`:
  `(r, t) ↦ ∏ᵢ|rᵢ|^νᵢ · exp(-γ‖r‖²) · 1_{t>0}·exp(-‖r-D‖²t²)`
is integrable for the product measure. Tonelli with the `t`-integral outer: the inner
`r`-integral is bounded by `∫g` near `t = 0` and by `C·(π/t²)^{3/2}` for `t ≥ 1` (since the
polynomial-Gaussian is bounded), both integrable over their domains. -/
private lemma integrable_prod_poly_gaussian_coulomb (ν : Fin 3 → ℕ) (γ : ℝ) (hγ : 0 < γ) (D : ℝ³) :
    Integrable (Function.uncurry (fun (r : ℝ³) (t : ℝ) =>
      (∏ i : Fin 3, |r i| ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
        ((Ioi (0 : ℝ)).indicator
          (fun t' : ℝ => Real.exp (-(∑ i, (r i - D i) ^ 2) * t' ^ 2)) t)))
      (volume.prod volume) := by
  set g : ℝ³ → ℝ := fun r => (∏ i : Fin 3, |r i| ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2)
    with hg_def
  set S : ℝ³ → ℝ := fun r => ∑ i, (r i - D i) ^ 2 with hS_def
  set C₀ : ℝ := ∏ i : Fin 3, Real.exp ((ν i : ℝ) ^ 2 / (4 * γ)) with hC₀_def
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hg_le : ∀ r, g r ≤ C₀ := fun r => poly_gauss_le ν γ hγ r
  have hg_int : Integrable g volume := integrable_poly_abs_mul_exp_3d ν γ hγ
  have hg_nn : ∀ r, 0 ≤ g r := fun r => by dsimp [g]; positivity
  set f : ℝ³ × ℝ → ℝ := Function.uncurry (fun (r : ℝ³) (t : ℝ) =>
    g r * ((Ioi (0 : ℝ)).indicator (fun t' : ℝ => Real.exp (-(S r) * t' ^ 2)) t)) with hf_def
  change Integrable f (volume.prod volume)
  have hf_eq : f = ({p : ℝ³ × ℝ | p.2 ∈ Ioi (0 : ℝ)}).indicator
      (fun p => g p.1 * Real.exp (-(S p.1) * p.2 ^ 2)) := by
    funext p
    rcases p with ⟨r, t⟩
    by_cases ht : (0:ℝ) < t
    · simp only [hf_def, Function.uncurry_apply_pair, Set.indicator_apply, mem_ofPred_eq,
        mem_Ioi, ht, if_true]
    · simp only [hf_def, Function.uncurry_apply_pair, Set.indicator_apply, mem_ofPred_eq,
        mem_Ioi, ht, if_false, mul_zero]
  have hf_meas : Measurable f := by
    rw [hf_eq]
    exact Measurable.indicator (by fun_prop) (measurable_snd measurableSet_Ioi)
  have hf_nonneg : ∀ p, 0 ≤ f p := by
    intro p
    rw [hf_eq]
    by_cases ht : p ∈ {q : ℝ³ × ℝ | q.2 ∈ Ioi (0 : ℝ)}
    · rw [Set.indicator_of_mem ht]; positivity
    · rw [Set.indicator_of_notMem ht]
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nonneg)]
  have h_aemeas : AEMeasurable (fun p => ENNReal.ofReal (f p)) (volume.prod volume) :=
    (ENNReal.continuous_ofReal.measurable.comp hf_meas).aemeasurable
  -- Tonelli with `t` outer; the inner `r`-lintegral as a function of `t`.
  rw [lintegral_prod_symm _ h_aemeas]
  set inner : ℝ → ENNReal := fun t =>
    (Ioi (0 : ℝ)).indicator (fun t => ∫⁻ r, ENNReal.ofReal (g r * Real.exp (-t ^ 2 * S r)))
      t with hinner_def
  have h_inner_eq : ∀ t, (∫⁻ r, ENNReal.ofReal (f (r, t))) = inner t := by
    intro t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [hinner_def, Set.indicator_of_mem ht]
      refine lintegral_congr (fun r => ?_)
      have h1 : f (r, t) = g r * Real.exp (-t ^ 2 * S r) := by
        simp only [hf_def, Function.uncurry_apply_pair, Set.indicator_of_mem ht]
        ring_nf
      rw [h1]
    · simp only [hinner_def, Set.indicator_of_notMem ht]
      have h1 : ∀ r, f (r, t) = 0 := fun r => by
        simp only [hf_def, Function.uncurry_apply_pair, Set.indicator_of_notMem ht, mul_zero]
      simp only [h1, ENNReal.ofReal_zero, lintegral_zero]
  rw [show (∫⁻ t, ∫⁻ r, ENNReal.ofReal (f (r, t)) ∂volume) = ∫⁻ t, inner t from
    lintegral_congr (fun t => h_inner_eq t)]
  -- Split the `t`-domain: `Ioi 0 = Ioc 0 1 ∪ Ioi 1`.
  have h_split : (∫⁻ t, inner t ∂volume) =
      (∫⁻ t in Ioc (0:ℝ) 1, inner t) + (∫⁻ t in Ioi (1:ℝ), inner t) := by
    have h0 : (∫⁻ t, inner t ∂volume) = ∫⁻ t in Ioi (0:ℝ), inner t := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr (fun t => ?_)
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        simp only [hinner_def, Set.indicator_of_notMem ht]
    rw [h0, show Ioi (0:ℝ) = Ioc (0:ℝ) 1 ∪ Ioi (1:ℝ) from
      (Ioc_union_Ioi_eq_Ioi (le_of_lt (by norm_num : (0:ℝ) < 1))).symm]
    exact lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr
      (fun x hx1 hx2 => absurd (mem_Ioi.mp hx2) (not_lt.mpr (mem_Ioc.mp hx1).2)))
  rw [h_split]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · -- Bound A: on `Ioc 0 1`, `inner t ≤ ofReal (∫ g)`, a finite constant.
    have hA : (∫⁻ t in Ioc (0:ℝ) 1, inner t) ≤ ENNReal.ofReal (∫ r, g r) := by
      calc (∫⁻ t in Ioc (0:ℝ) 1, inner t)
          ≤ ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (∫ r, g r) := by
            refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
            refine Filter.Eventually.of_forall (fun t ht => ?_)
            simp only [hinner_def, Set.indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht.1)]
            have h_le : (∫⁻ r, ENNReal.ofReal (g r * Real.exp (-t ^ 2 * S r))) ≤
                ∫⁻ r, ENNReal.ofReal (g r) := by
              refine lintegral_mono (fun r => ?_)
              refine ENNReal.ofReal_le_ofReal ?_
              have h_exp_le : Real.exp (-t ^ 2 * S r) ≤ 1 := by
                apply Real.exp_le_one_iff.mpr
                have hS_nn : 0 ≤ S r := by
                  dsimp [S]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
                exact mul_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg t]) hS_nn
              calc g r * Real.exp (-t ^ 2 * S r) ≤ g r * 1 :=
                    mul_le_mul_of_nonneg_left h_exp_le (hg_nn r)
                _ = g r := mul_one _
            exact h_le.trans
              (ofReal_integral_eq_lintegral_ofReal hg_int
                (Filter.Eventually.of_forall hg_nn)).symm.le
      _ = ENNReal.ofReal (∫ r, g r) * volume (Ioc (0:ℝ) 1) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ = ENNReal.ofReal (∫ r, g r) := by
          rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    exact hA.trans_lt ENNReal.ofReal_lt_top
  · -- Bound B: on `Ioi 1`, `inner t ≤ ofReal (C₀·π^(3/2)·t^(-3))`, integrable there.
    have hB_le : (∫⁻ t in Ioi (1:ℝ), inner t) ≤
        ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (C₀ * π ^ ((3 : ℝ) / 2) * t ^ (-(3 : ℝ))) := by
      refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr ?_)
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      have ht1 : 0 < t := by linarith [mem_Ioi.mp ht]
      simp only [hinner_def, Set.indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht1)]
      calc (∫⁻ r, ENNReal.ofReal (g r * Real.exp (-t ^ 2 * S r)))
          ≤ ∫⁻ r, ENNReal.ofReal (C₀ * Real.exp (-t ^ 2 * S r)) := by
            refine lintegral_mono (fun r => ?_)
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (hg_le r) (Real.exp_nonneg _))
        _ = ENNReal.ofReal (∫ r, C₀ * Real.exp (-t ^ 2 * S r)) :=
            (ofReal_integral_eq_lintegral_ofReal
              ((integrable_exp_sq_shift t ht1 D).const_mul C₀)
              (Filter.Eventually.of_forall (fun r => by positivity))).symm
        _ = ENNReal.ofReal (C₀ * (∫ r, Real.exp (-t ^ 2 * S r))) := by
            rw [integral_const_mul]
        _ = ENNReal.ofReal (C₀ * (Real.sqrt (π / t ^ 2)) ^ 3) := by
            rw [show (∫ r, Real.exp (-t ^ 2 * S r)) = (Real.sqrt (π / t ^ 2)) ^ 3 from
              integral_exp_sq_shift t ht1 D]
        _ = ENNReal.ofReal (C₀ * π ^ ((3 : ℝ) / 2) * t ^ (-(3 : ℝ))) := by
            rw [sqrt_pi_div_sq_cube t ht1]; congr 1; ring
    have hB_fin : (∫⁻ t in Ioi (1:ℝ),
        ENNReal.ofReal (C₀ * π ^ ((3 : ℝ) / 2) * t ^ (-(3 : ℝ)))) < ⊤ := by
      have h_int : IntegrableOn (fun t : ℝ => C₀ * π ^ ((3 : ℝ) / 2) * t ^ (-(3 : ℝ)))
          (Ioi (1:ℝ)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 : ℝ)) < -1)
          (by norm_num : (0:ℝ) < 1)).const_mul _
      have h_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi (1:ℝ))]
          (fun t : ℝ => C₀ * π ^ ((3 : ℝ) / 2) * t ^ (-(3 : ℝ))) := by
        refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
        refine Filter.Eventually.of_forall (fun t ht => ?_)
        have ht0 : (0:ℝ) ≤ t := by linarith [mem_Ioi.mp ht]
        exact mul_nonneg (mul_nonneg hC₀_nn (Real.rpow_nonneg Real.pi_pos.le _))
          (Real.rpow_nonneg ht0 _)
      rw [← hasFiniteIntegral_iff_ofReal h_nn]
      exact h_int.hasFiniteIntegral
    exact hB_le.trans_lt hB_fin


/-! ### The 1D moments `m₁D` and the transfer recurrence -/

/-- The 1D moment `m₁D k γ t d = ∫ x^k · exp(-γx² - t²(x-d)²) dx`. -/
private noncomputable def m₁D (k : ℕ) (γ t d : ℝ) : ℝ :=
  ∫ x : ℝ, x ^ k * Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2)

/-- The 1D moment integrand is integrable for `0 < γ`. -/
private lemma integrable_pow_mul_exp_sub_sq (k : ℕ) (γ : ℝ) (hγ : 0 < γ) (t d : ℝ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2)) volume := by
  refine (integrable_abs_pow_mul_exp_1d k γ hγ).mono' (by fun_prop) ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  rw [Real.norm_eq_abs]
  have h2 : Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2) ≤ Real.exp (-γ * x ^ 2) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ t ^ 2 * (x - d) ^ 2 := by positivity
    linarith
  rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_pow]
  exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (abs_nonneg x) k)

/-- Transfer recurrence for the 1D moments. -/
private lemma m₁D_succ (k : ℕ) (γ : ℝ) (hγ : 0 < γ) (t d : ℝ) :
    m₁D (k + 1) γ t d =
      (t ^ 2 * d / (γ + t ^ 2)) * m₁D k γ t d +
        (k : ℝ) / (2 * (γ + t ^ 2)) * m₁D (k - 1) γ t d := by
  have ha : (0:ℝ) < γ + t ^ 2 := by nlinarith [hγ, sq_nonneg t]
  have ha_ne : γ + t ^ 2 ≠ 0 := ha.ne'
  -- Derivative of the exponentiated quadratic.
  have he_deriv : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ => Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2))
      ((-2 * (γ + t ^ 2) * x + 2 * t ^ 2 * d) *
        Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2)) x := by
    intro x
    have hq : HasDerivAt (fun y : ℝ => -γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)
        (-2 * γ * x - 2 * t ^ 2 * (x - d)) x := by
      have hA : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
      have hB : HasDerivAt (fun y : ℝ => (y - d) ^ 2) (2 * (x - d) ^ (2 - 1) * 1) x :=
        ((hasDerivAt_id x).sub_const d).pow 2
      refine ((hA.const_mul (-γ)).sub (hB.const_mul (t ^ 2))).congr_deriv ?_
      simp only [mul_one]; ring
    refine hq.exp.congr_deriv ?_
    ring
  -- Integration by parts: `∫ x^k · (exp∘q)' = -k ∫ x^(k-1) · exp∘q`.
  have h_ibp : (∫ x : ℝ, x ^ k *
        ((-2 * (γ + t ^ 2) * x + 2 * t ^ 2 * d) *
          Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2))) =
      -(k : ℝ) * m₁D (k - 1) γ t d := by
    have hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ k) ((k : ℝ) * x ^ (k - 1)) x :=
      fun x => hasDerivAt_pow k x
    have hu'v : Integrable
        ((fun x : ℝ => (k : ℝ) * x ^ (k - 1)) *
          (fun y : ℝ => Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2))) volume := by
      refine ((integrable_pow_mul_exp_sub_sq (k - 1) γ hγ t d).const_mul (k : ℝ)).congr ?_
      filter_upwards with x; simp only [Pi.mul_apply]; ring
    have huv : Integrable
        ((fun x : ℝ => x ^ k) *
          (fun y : ℝ => Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2))) volume := by
      refine (integrable_pow_mul_exp_sub_sq k γ hγ t d).congr ?_
      filter_upwards with x; simp only [Pi.mul_apply]
    have huv' : Integrable
        ((fun x : ℝ => x ^ k) *
          (fun x : ℝ => (-2 * (γ + t ^ 2) * x + 2 * t ^ 2 * d) *
            Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2))) volume := by
      have h1 := (integrable_pow_mul_exp_sub_sq (k + 1) γ hγ t d).const_mul (-2 * (γ + t ^ 2))
      have h2 := (integrable_pow_mul_exp_sub_sq k γ hγ t d).const_mul (2 * t ^ 2 * d)
      refine (h1.add h2).congr ?_
      filter_upwards with x; simp only [Pi.mul_apply, Pi.add_apply]; ring
    rw [integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun x : ℝ => x ^ k) (u' := fun x : ℝ => (k : ℝ) * x ^ (k - 1))
      (v := fun y : ℝ => Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2))
      (v' := fun x : ℝ => (-2 * (γ + t ^ 2) * x + 2 * t ^ 2 * d) *
        Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2))
      (fun x _ => hu x) (fun x _ => he_deriv x) huv' hu'v huv]
    dsimp [m₁D]
    rw [← integral_neg, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards with x; ring
  -- Assemble.
  have h_int1 : Integrable (fun x : ℝ => x ^ k *
      Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2)) volume :=
    integrable_pow_mul_exp_sub_sq k γ hγ t d
  have h_int2 : Integrable (fun x : ℝ => x ^ k *
      ((-2 * (γ + t ^ 2) * x + 2 * t ^ 2 * d) *
        Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2))) volume := by
    have h1 := (integrable_pow_mul_exp_sub_sq (k + 1) γ hγ t d).const_mul (-2 * (γ + t ^ 2))
    have h2 := (integrable_pow_mul_exp_sub_sq k γ hγ t d).const_mul (2 * t ^ 2 * d)
    refine (h1.add h2).congr ?_
    filter_upwards with x; simp only [Pi.add_apply]; ring
  have h_pw : ∀ x : ℝ, x ^ (k + 1) * Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2) =
      ((2 * t ^ 2 * d) / (2 * (γ + t ^ 2))) * (x ^ k *
          Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2)) -
        (1 / (2 * (γ + t ^ 2))) * (x ^ k * ((-2 * (γ + t ^ 2) * x + 2 * t ^ 2 * d) *
          Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2))) := by
    intro x
    field_simp [ha_ne]
    ring
  calc m₁D (k + 1) γ t d
      = ∫ x : ℝ, ((2 * t ^ 2 * d) / (2 * (γ + t ^ 2))) * (x ^ k *
            Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2)) -
          (1 / (2 * (γ + t ^ 2))) * (x ^ k * ((-2 * (γ + t ^ 2) * x + 2 * t ^ 2 * d) *
            Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2))) := by
        dsimp [m₁D]
        refine integral_congr_ae ?_
        filter_upwards with x
        rw [h_pw x]
    _ = ((2 * t ^ 2 * d) / (2 * (γ + t ^ 2))) * m₁D k γ t d -
          (1 / (2 * (γ + t ^ 2))) * (∫ x : ℝ, x ^ k *
            ((-2 * (γ + t ^ 2) * x + 2 * t ^ 2 * d) *
              Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2))) := by
        rw [integral_sub (h_int1.const_mul _) (h_int2.const_mul _), integral_const_mul,
          integral_const_mul]
        congr 1
    _ = (t ^ 2 * d / (γ + t ^ 2)) * m₁D k γ t d +
          (k : ℝ) / (2 * (γ + t ^ 2)) * m₁D (k - 1) γ t d := by
        rw [h_ibp]
        field_simp [ha_ne]
        try ring

/-! ### Regularity of the 1D moments -/

/-- `m₁D k γ t d` is continuous in `t` (dominated by `|y|^k exp(-γy²)`), giving measurability
of the `t`-integrands in the moment representations. -/
private lemma m₁D_continuous_t (k : ℕ) (γ : ℝ) (hγ : 0 < γ) (d : ℝ) :
    Continuous (fun t => m₁D k γ t d) := by
  have h := continuous_of_dominated
    (F := fun t y : ℝ => y ^ k * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2))
    (bound := fun y : ℝ => |y| ^ k * Real.exp (-γ * y ^ 2))
    (μ := (volume : Measure ℝ)) ?_ ?_ (integrable_abs_pow_mul_exp_1d k γ hγ) ?_
  · exact h
  · intro t
    exact (by fun_prop : Continuous fun y : ℝ => y ^ k *
      Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)).aestronglyMeasurable
  · intro t
    refine Filter.Eventually.of_forall (fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_pow]
    have h2 : Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2) ≤ Real.exp (-γ * y ^ 2) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ t ^ 2 * (y - d) ^ 2 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (abs_nonneg y) k)
  · refine Filter.Eventually.of_forall (fun y => ?_)
    fun_prop

/-- The `d`-derivative of `m₁D`: `∂_d m₁D k γ t d = 2t²·(m₁D (k+1) γ t d - d·m₁D k γ t d)`,
from `∂_d exp(-t²(y-d)²) = 2t²(y-d)·exp(-t²(y-d)²)` under the integral sign (dominated by
`2t²(|y|^{k+1} + (|d|+1)|y|^k)·exp(-γy²)` on `ball d 1`). -/
private lemma hasDerivAt_m₁D_d (k : ℕ) (γ : ℝ) (hγ : 0 < γ) (t d : ℝ) :
    HasDerivAt (fun d' => m₁D k γ t d')
      (2 * t ^ 2 * (m₁D (k + 1) γ t d - d * m₁D k γ t d)) d := by
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ)) (x₀ := d) (s := Metric.ball d 1)
    (F := fun d' y : ℝ => y ^ k * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d') ^ 2))
    (F' := fun d' y : ℝ => y ^ k * (2 * t ^ 2 * (y - d')) *
      Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d') ^ 2))
    (bound := fun y : ℝ => 2 * t ^ 2 * (|y| ^ (k + 1) + (|d| + 1) * |y| ^ k) *
      Real.exp (-γ * y ^ 2))
    (Metric.ball_mem_nhds d one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · -- Reduce the `F'`-integral to the `m₁D` form.
    have key2 : HasDerivAt (fun d' => m₁D k γ t d') (∫ y : ℝ, y ^ k * (2 * t ^ 2 * (y - d)) *
        Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) d := key
    have h_eq : (∫ y : ℝ, y ^ k * (2 * t ^ 2 * (y - d)) *
        Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) =
        2 * t ^ 2 * (m₁D (k + 1) γ t d - d * m₁D k γ t d) := by
      have h1 := integrable_pow_mul_exp_sub_sq (k + 1) γ hγ t d
      have h2 := integrable_pow_mul_exp_sub_sq k γ hγ t d
      have h2d : Integrable (fun y : ℝ => (d * y ^ k) *
          Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) volume := by
        refine (h2.const_mul d).congr ?_
        filter_upwards with y; ring
      calc (∫ y : ℝ, y ^ k * (2 * t ^ 2 * (y - d)) *
              Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2))
          = (2 * t ^ 2) * (∫ y : ℝ, (y ^ (k + 1) - d * y ^ k) *
              Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) := by
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards with y; ring
        _ = (2 * t ^ 2) * ((∫ y : ℝ, y ^ (k + 1) *
                Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) -
              (∫ y : ℝ, (d * y ^ k) * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2))) := by
            rw [show (∫ y : ℝ, (y ^ (k + 1) - d * y ^ k) *
                  Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) =
                (∫ y : ℝ, y ^ (k + 1) * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2) -
                  (d * y ^ k) * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) by
              refine integral_congr_ae ?_; filter_upwards with y; ring,
              integral_sub h1 h2d]
        _ = (2 * t ^ 2) * (m₁D (k + 1) γ t d - d * m₁D k γ t d) := by
            rw [show (∫ y : ℝ, (d * y ^ k) * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) =
                d * (∫ y : ℝ, y ^ k * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) by
              rw [show (∫ y : ℝ, (d * y ^ k) * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) =
                  (∫ y : ℝ, d * (y ^ k * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2))) by
                refine integral_congr_ae ?_; filter_upwards with y; ring,
                integral_const_mul]]
            dsimp [m₁D]
    rw [h_eq] at key2
    exact key2
  · -- `hF_meas`
    refine Filter.Eventually.of_forall (fun d' => ?_)
    exact (by fun_prop : Continuous fun y : ℝ => y ^ k *
      Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d') ^ 2)).aestronglyMeasurable
  · -- `hF_int`
    exact integrable_pow_mul_exp_sub_sq k γ hγ t d
  · -- `hF'_meas`
    exact (by fun_prop : Continuous fun y : ℝ => y ^ k * (2 * t ^ 2 * (y - d)) *
      Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)).aestronglyMeasurable
  · -- `h_bound`
    refine Filter.Eventually.of_forall (fun y d' hd' => ?_)
    have hd'abs : |d'| ≤ |d| + 1 := by
      have := Metric.mem_ball.mp hd'
      rw [Real.dist_eq] at this
      calc |d'| = |d' - d + d| := by congr 1; ring
        _ ≤ |d' - d| + |d| := abs_add_le _ _
        _ ≤ 1 + |d| := by linarith [this.le]
        _ = |d| + 1 := by ring
    have h_exp_le : Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d') ^ 2) ≤ Real.exp (-γ * y ^ 2) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ t ^ 2 * (y - d') ^ 2 := by positivity
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_pow]
    calc |y| ^ k * |(2 * t ^ 2 * (y - d'))| * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d') ^ 2)
        ≤ |y| ^ k * (2 * t ^ 2 * (|y| + (|d| + 1))) * Real.exp (-γ * y ^ 2) := by
          have h1 : |(2 * t ^ 2 * (y - d'))| = 2 * t ^ 2 * |y - d'| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * t ^ 2)]
          have h2 : |y - d'| ≤ |y| + |d'| := by
            simpa [sub_eq_add_neg, abs_neg] using abs_add_le y (-d')
          have h3 : 2 * t ^ 2 * |y - d'| ≤ 2 * t ^ 2 * (|y| + (|d| + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 2 * t ^ 2)
            exact h2.trans (by linarith [abs_nonneg y] : |y| + |d'| ≤ |y| + (|d| + 1))
          rw [h1]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (pow_nonneg (abs_nonneg y) k))
            h_exp_le (Real.exp_nonneg _)
            (mul_nonneg (pow_nonneg (abs_nonneg y) k)
              (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * t ^ 2)
                (by positivity : (0:ℝ) ≤ |y| + (|d| + 1))))
      _ = 2 * t ^ 2 * (|y| ^ (k + 1) + (|d| + 1) * |y| ^ k) * Real.exp (-γ * y ^ 2) := by
          rw [pow_succ]; ring
  · -- `bound_integrable`
    have h1 := (integrable_abs_pow_mul_exp_1d (k + 1) γ hγ).const_mul (2 * t ^ 2)
    have h2 := ((integrable_abs_pow_mul_exp_1d k γ hγ).const_mul (|d| + 1)).const_mul (2 * t ^ 2)
    refine (h1.add h2).congr ?_
    filter_upwards with y
    simp only [Pi.add_apply]; ring
  · -- `h_diff`
    refine Filter.Eventually.of_forall (fun y d' _ => ?_)
    have hq : HasDerivAt (fun s : ℝ => -γ * y ^ 2 - t ^ 2 * (y - s) ^ 2)
        (2 * t ^ 2 * (y - d')) d' := by
      have hs : HasDerivAt (fun s : ℝ => y - s) (-1) d' := by
        simpa using HasDerivAt.const_sub y (hasDerivAt_id d')
      refine ((hs.pow 2).const_mul (t ^ 2)).const_sub (-γ * y ^ 2) |>.congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    refine (hq.exp.const_mul (y ^ k)).congr_deriv ?_
    ring

/-! ### The moment representation `coulombMomentν = (2/√π) ∫_{t>0} ∏ m₁D` -/

/-- The moment representation: the Coulomb moment factors, coordinatewise, into the 1D
Gaussian moments `m₁D` integrated against the Coulomb kernel's Gaussian `t`-representation:
  `coulombMomentν ν γ D = (2/√π) ∫_{t>0} ∏ⱼ m₁D(νⱼ, γ, t, Dⱼ) dt`.
The swap is Fubini, justified by `integrable_prod_poly_gaussian_coulomb`; the 3D factorization
is `integral_fintype_prod_volume_eq_prod`. -/
private lemma coulombMomentν_eq_integral_m₁D (ν : Fin 3 → ℕ) (γ : ℝ) (hγ : 0 < γ) (D : ℝ³) :
    coulombMomentν ν γ D =
      (2 / Real.sqrt π) * ∫ t in Ioi (0:ℝ), ∏ j : Fin 3, m₁D (ν j) γ t (D j) := by
  set S : ℝ³ → ℝ := fun r => ∑ i, (r i - D i) ^ 2 with hS_def
  -- Step 1: replace coulomb by its AE Gaussian representation.
  have h_coulomb_ae := coulomb_eq_integral_ae D
  have h_int_ae : (fun r => (∏ i, (r i) ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
        coulomb r D) =ᵐ[volume]
      fun r => (2 / Real.sqrt π) * ((∏ i, (r i) ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
        (∫ t in Ioi (0:ℝ), Real.exp (-(S r) * t ^ 2))) := by
    filter_upwards [h_coulomb_ae] with r hr
    dsimp [S]
    rw [hr]; ring
  unfold coulombMomentν
  rw [integral_congr_ae h_int_ae, integral_const_mul]
  -- Step 2: Fubini swap (justified by `integrable_prod_poly_gaussian_coulomb`).
  have h_int_abs := integrable_prod_poly_gaussian_coulomb ν γ hγ D
  have h_int : Integrable (Function.uncurry (fun (r : ℝ³) (t : ℝ) =>
      (∏ i, (r i) ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
        ((Ioi (0:ℝ)).indicator (fun t' : ℝ => Real.exp (-(S r) * t' ^ 2)) t)))
      (volume.prod volume) := by
    have hmeas : Measurable (Function.uncurry (fun (r : ℝ³) (t : ℝ) =>
        (∏ i, (r i) ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
          ((Ioi (0:ℝ)).indicator (fun t' : ℝ => Real.exp (-(S r) * t' ^ 2)) t))) := by
      have h_eq : (Function.uncurry (fun (r : ℝ³) (t : ℝ) =>
          (∏ i, (r i) ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
            ((Ioi (0:ℝ)).indicator (fun t' : ℝ => Real.exp (-(S r) * t' ^ 2)) t))) =
          ({p : ℝ³ × ℝ | p.2 ∈ Ioi (0:ℝ)}).indicator (fun p =>
            (∏ i, (p.1 i) ^ ν i) * Real.exp (-γ * ∑ i, (p.1 i) ^ 2) *
              Real.exp (-(S p.1) * p.2 ^ 2)) := by
        funext p
        rcases p with ⟨r, t⟩
        by_cases ht : (0:ℝ) < t
        · simp only [Function.uncurry_apply_pair, Set.indicator_apply, mem_ofPred_eq,
            mem_Ioi, ht, if_true]
        · simp only [Function.uncurry_apply_pair, Set.indicator_apply, mem_ofPred_eq,
            mem_Ioi, ht, if_false, mul_zero]
      rw [h_eq]
      exact Measurable.indicator (by fun_prop) (measurable_snd measurableSet_Ioi)
    refine h_int_abs.mono' hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun p => ?_)
    rcases p with ⟨r, t⟩
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs]
    by_cases ht : t ∈ Ioi (0:ℝ)
    · rw [Set.indicator_of_mem ht]
      have h_norm : |(∏ i, (r i) ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
            Real.exp (-(S r) * t ^ 2)| =
          (∏ i, |r i| ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
            Real.exp (-(S r) * t ^ 2) := by
        have hp : (∏ i, |(r i) ^ ν i|) = ∏ i, |r i| ^ ν i := by
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [abs_pow]
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
          abs_of_nonneg (Real.exp_nonneg _), Finset.abs_prod, hp]
      exact le_of_eq h_norm
    · rw [Set.indicator_of_notMem ht, mul_zero, abs_zero]
      positivity
  have h_swap : (∫ r : ℝ³, (∏ i, (r i) ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
      (∫ t in Ioi (0:ℝ), Real.exp (-(S r) * t ^ 2))) =
      (∫ t in Ioi (0:ℝ), (∫ r : ℝ³, (∏ i, (r i) ^ ν i) *
        Real.exp (-γ * ∑ i, (r i) ^ 2 - t ^ 2 * S r))) := by
    set f : ℝ³ → ℝ := fun r => (∏ i, (r i) ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) with hf
    set g : ℝ³ → ℝ → ℝ := fun r t => Real.exp (-(S r) * t ^ 2) with hg
    calc (∫ r : ℝ³, (∏ i, (r i) ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
          (∫ t in Ioi (0:ℝ), Real.exp (-(S r) * t ^ 2)))
        = (∫ r : ℝ³, (∫ t : ℝ, f r *
            ((Ioi (0:ℝ)).indicator (g r) t))) := by
          refine integral_congr_ae ?_
          filter_upwards with r
          rw [(integral_indicator measurableSet_Ioi (μ := volume) (f := g r)).symm,
            integral_const_mul]
      _ = (∫ t : ℝ, (∫ r : ℝ³, f r *
            ((Ioi (0:ℝ)).indicator (g r) t))) :=
        integral_integral_swap h_int
      _ = (∫ t : ℝ, ((Ioi (0:ℝ)).indicator (fun _ => (1 : ℝ)) t) *
            (∫ r : ℝ³, f r * g r t)) := by
          refine integral_congr_ae ?_
          filter_upwards with t
          have h_ind_mul (r : ℝ³) : ((Ioi (0:ℝ)).indicator (g r) t) =
              ((Ioi (0:ℝ)).indicator (fun _ => (1 : ℝ)) t) * g r t := by
            by_cases ht : t ∈ Ioi (0:ℝ)
            · simp [Set.indicator, ht]
            · simp [Set.indicator, ht]
          calc (∫ r : ℝ³, f r * ((Ioi (0:ℝ)).indicator (g r) t))
              = (∫ r : ℝ³, f r * (((Ioi (0:ℝ)).indicator (fun _ => (1 : ℝ)) t) * g r t)) := by
                refine integral_congr_ae ?_
                filter_upwards with r
                rw [h_ind_mul r]
            _ = (∫ r : ℝ³, ((Ioi (0:ℝ)).indicator (fun _ => (1 : ℝ)) t) * (f r * g r t)) := by
                refine integral_congr_ae ?_
                filter_upwards with r; ring
            _ = ((Ioi (0:ℝ)).indicator (fun _ => (1 : ℝ)) t) *
                (∫ r : ℝ³, f r * g r t) := by
                rw [integral_const_mul]
      _ = (∫ t : ℝ, ((Ioi (0:ℝ)).indicator (fun t' => (∫ r : ℝ³, f r * g r t'))) t) := by
          refine integral_congr_ae ?_
          filter_upwards with t
          simp [Set.indicator, Set.mem_Ioi]
      _ = (∫ t in Ioi (0:ℝ), (∫ r : ℝ³, f r * g r t)) :=
        integral_indicator measurableSet_Ioi
      _ = (∫ t in Ioi (0:ℝ), (∫ r : ℝ³, (∏ i, (r i) ^ ν i) *
            Real.exp (-γ * ∑ i, (r i) ^ 2 - t ^ 2 * S r))) := by
          refine setIntegral_congr_ae measurableSet_Ioi ?_
          filter_upwards with t ht
          refine integral_congr_ae ?_
          filter_upwards with r
          dsimp [f, g]
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
  rw [h_swap]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards with t _
  -- Step 3: factor the 3D integral into a product of 1D moments.
  have h_eq : (fun r : ℝ³ => (∏ i, (r i) ^ ν i) *
        Real.exp (-γ * ∑ i, (r i) ^ 2 - t ^ 2 * S r)) =
      fun r : ℝ³ => ∏ j : Fin 3, ((r j) ^ ν j *
        Real.exp (-γ * (r j) ^ 2 - t ^ 2 * (r j - D j) ^ 2)) := by
    funext r
    dsimp [S]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Real.exp_sum,
      ← Finset.prod_mul_distrib]
  rw [h_eq, integral_fintype_prod_volume_eq_prod
    (f := fun j y => y ^ ν j * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - D j) ^ 2))]
  rfl

/-! ### Bounds on `m₁D` -/

/-- The `t`-uniform bound `|m₁D k γ t d| ≤ ∫ |x|^k exp(-γx²)` (dropping the second,
nonpositive Gaussian factor). -/
private lemma m₁D_abs_le (k : ℕ) (γ : ℝ) (hγ : 0 < γ) (t d : ℝ) :
    |m₁D k γ t d| ≤ ∫ x : ℝ, |x| ^ k * Real.exp (-γ * x ^ 2) := by
  dsimp [m₁D]
  calc |(∫ x : ℝ, x ^ k * Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2))|
      _ ≤ ∫ x : ℝ, |x ^ k * Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2)| :=
        by simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun x : ℝ => x ^ k * Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2))
      _ ≤ ∫ x : ℝ, |x| ^ k * Real.exp (-γ * x ^ 2) := by
        refine integral_mono_ae ?_ (integrable_abs_pow_mul_exp_1d k γ hγ) ?_
        · exact (integrable_pow_mul_exp_sub_sq k γ hγ t d).norm
        · refine Filter.Eventually.of_forall (fun x => ?_)
          show |x ^ k * Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2)| ≤
            |x| ^ k * Real.exp (-γ * x ^ 2)
          rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_pow]
          have h2 : Real.exp (-γ * x ^ 2 - t ^ 2 * (x - d) ^ 2) ≤ Real.exp (-γ * x ^ 2) := by
            apply Real.exp_le_exp.mpr
            have : 0 ≤ t ^ 2 * (x - d) ^ 2 := by positivity
            linarith
          exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (abs_nonneg x) k)

/-- The `E`-type integrand `(|d|+|z|)^k · exp(-z²)` is integrable (binomial expansion into
integrable monomials). -/
private lemma integrable_abs_add_pow_mul_exp (k : ℕ) (d : ℝ) :
    Integrable (fun z : ℝ => (|d| + |z|) ^ k * Real.exp (-z ^ 2)) volume := by
  have h_eq : (fun z : ℝ => (|d| + |z|) ^ k * Real.exp (-z ^ 2)) =
      fun z : ℝ => ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * |d| ^ j) * (|z| ^ (k - j) * Real.exp (-z ^ 2)) := by
    funext z
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    ring
  rw [h_eq]
  refine integrable_finsetSum _ (fun j hj => ?_)
  have h := (integrable_abs_pow_mul_exp_1d (k - j) 1 (by norm_num : (0:ℝ) < 1)).const_mul
    ((k.choose j : ℝ) * |d| ^ j)
  refine h.congr ?_
  filter_upwards with z
  ring_nf

/-- The `E'`-type integrand `|z| · (|d|+|z|)^k · exp(-z²)` is integrable. -/
private lemma integrable_abs_mul_abs_add_pow_mul_exp (k : ℕ) (d : ℝ) :
    Integrable (fun z : ℝ => |z| * (|d| + |z|) ^ k * Real.exp (-z ^ 2)) volume := by
  have h_eq : (fun z : ℝ => |z| * (|d| + |z|) ^ k * Real.exp (-z ^ 2)) =
      fun z : ℝ => ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * |d| ^ j) * (|z| ^ (k - j + 1) * Real.exp (-z ^ 2)) := by
    funext z
    rw [add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    ring
  rw [h_eq]
  refine integrable_finsetSum _ (fun j hj => ?_)
  have h := (integrable_abs_pow_mul_exp_1d (k - j + 1) 1 (by norm_num : (0:ℝ) < 1)).const_mul
    ((k.choose j : ℝ) * |d| ^ j)
  refine h.congr ?_
  filter_upwards with z
  ring_nf

/-- The `t ≥ 1` decay bound `|m₁D k γ t d| ≤ t⁻¹ · E_k(d)` with
`E_k(d) = ∫ (|d|+|z|)^k exp(-z²) dz`, from the substitutions `y = w + d`, `z = t·w`. -/
private lemma m₁D_abs_le_div (k : ℕ) (γ : ℝ) (hγ : 0 < γ) (t d : ℝ) (ht : 1 ≤ t) :
    |m₁D k γ t d| ≤ t⁻¹ * ∫ z : ℝ, (|d| + |z|) ^ k * Real.exp (-z ^ 2) := by
  have ht0 : (0:ℝ) < t := by linarith
  have htne : t ≠ 0 := ht0.ne'
  have hE := integrable_abs_add_pow_mul_exp k d
  -- Pointwise bound for the scaled integrand.
  have hpw : ∀ z : ℝ, ‖(z / t + d) ^ k * Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2)‖ ≤
      (|d| + |z|) ^ k * Real.exp (-z ^ 2) := by
    intro z
    have h1 : |z / t + d| ≤ |d| + |z| := by
      have hz : |z| / t ≤ |z| := by
        rw [div_le_iff₀ ht0]
        calc |z| = |z| * 1 := by rw [mul_one]
          _ ≤ |z| * t := mul_le_mul_of_nonneg_left ht (abs_nonneg z)
      calc |z / t + d| ≤ |z / t| + |d| := abs_add_le _ _
        _ = |z| / t + |d| := by rw [abs_div, abs_of_nonneg ht0.le]
        _ ≤ |z| + |d| := by linarith [hz]
        _ = |d| + |z| := add_comm _ _
    have h2 : Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2) ≤ Real.exp (-z ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hγ' : 0 ≤ γ * (z / t + d) ^ 2 := mul_nonneg hγ.le (sq_nonneg _)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_pow]
    calc |z / t + d| ^ k * Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2)
        _ ≤ (|d| + |z|) ^ k * Real.exp (-z ^ 2) := by
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 k) h2 (Real.exp_nonneg _)
            (pow_nonneg (by positivity : (0:ℝ) ≤ |d| + |z|) k)
  -- Translate to center `d`, then scale by `t`.
  have h1 : m₁D k γ t d =
      ∫ y : ℝ, (y + d) ^ k * Real.exp (-γ * (y + d) ^ 2 - t ^ 2 * y ^ 2) := by
    dsimp [m₁D]
    rw [← integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun y => y ^ k * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) d]
    refine integral_congr_ae ?_
    filter_upwards with y
    have hy : y + d - d = y := by ring
    rw [hy]
  have h2 : (∫ y : ℝ, (y + d) ^ k * Real.exp (-γ * (y + d) ^ 2 - t ^ 2 * y ^ 2)) =
      |t⁻¹| * ∫ z : ℝ, (z / t + d) ^ k * Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2) := by
    have hpt : ∀ y : ℝ, (fun z : ℝ => (z / t + d) ^ k *
          Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2)) (t * y) =
        (y + d) ^ k * Real.exp (-γ * (y + d) ^ 2 - t ^ 2 * y ^ 2) := by
      intro y
      have hty : t * y / t = y := by field_simp [htne]
      have hexp : (t * y) ^ 2 = t ^ 2 * y ^ 2 := by ring
      show (t * y / t + d) ^ k * Real.exp (-γ * (t * y / t + d) ^ 2 - (t * y) ^ 2) =
        (y + d) ^ k * Real.exp (-γ * (y + d) ^ 2 - t ^ 2 * y ^ 2)
      rw [hty, hexp]
    rw [show (∫ y : ℝ, (y + d) ^ k * Real.exp (-γ * (y + d) ^ 2 - t ^ 2 * y ^ 2)) =
        (∫ y : ℝ, (fun z : ℝ => (z / t + d) ^ k *
          Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2)) (t * y)) from
      integral_congr_ae (Filter.Eventually.of_forall (fun y => (hpt y).symm))]
    exact MeasureTheory.Measure.integral_comp_mul_left
      (fun z : ℝ => (z / t + d) ^ k * Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2)) t
  rw [h1, h2, abs_of_pos (by positivity : (0:ℝ) < t⁻¹)]
  have h3 : |(∫ z : ℝ, (z / t + d) ^ k * Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2))| ≤
      ∫ z : ℝ, (|d| + |z|) ^ k * Real.exp (-z ^ 2) := by
    have hF_int : Integrable (fun z : ℝ => (z / t + d) ^ k *
        Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2)) volume :=
      hE.mono' (by fun_prop) (Filter.Eventually.of_forall hpw)
    calc |(∫ z : ℝ, (z / t + d) ^ k * Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2))|
        ≤ ∫ z : ℝ, |(z / t + d) ^ k * Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2)| :=
          by simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun z : ℝ => (z / t + d) ^ k * Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2))
        _ ≤ ∫ z : ℝ, (|d| + |z|) ^ k * Real.exp (-z ^ 2) :=
          integral_mono_ae hF_int.norm hE (Filter.Eventually.of_forall hpw)
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ t⁻¹)]
  exact mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ t⁻¹)

/-- The `t ≥ 1` decay bound `|m₁D (k+1) γ t d - d·m₁D k γ t d| ≤ t⁻² · E'_k(d)` with
`E'_k(d) = ∫ |z|·(|d|+|z|)^k exp(-z²) dz`: the cancellation `y - d` supplies one extra
factor of `t⁻¹`. -/
private lemma m₁D_sub_abs_le_div_sq (k : ℕ) (γ : ℝ) (hγ : 0 < γ) (t d : ℝ) (ht : 1 ≤ t) :
    |m₁D (k + 1) γ t d - d * m₁D k γ t d| ≤
      t⁻¹ ^ 2 * ∫ z : ℝ, |z| * (|d| + |z|) ^ k * Real.exp (-z ^ 2) := by
  have ht0 : (0:ℝ) < t := by linarith
  have htne : t ≠ 0 := ht0.ne'
  have hE := integrable_abs_mul_abs_add_pow_mul_exp k d
  -- Pointwise bound.
  have hpw : ∀ z : ℝ, ‖(z / t) * ((z / t + d) ^ k *
        Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2))‖ ≤
      t⁻¹ * (|z| * (|d| + |z|) ^ k * Real.exp (-z ^ 2)) := by
    intro z
    have h1 : |z / t + d| ≤ |d| + |z| := by
      have hz : |z| / t ≤ |z| := by
        rw [div_le_iff₀ ht0]
        calc |z| = |z| * 1 := by rw [mul_one]
          _ ≤ |z| * t := mul_le_mul_of_nonneg_left ht (abs_nonneg z)
      calc |z / t + d| ≤ |z / t| + |d| := abs_add_le _ _
        _ = |z| / t + |d| := by rw [abs_div, abs_of_nonneg ht0.le]
        _ ≤ |z| + |d| := by linarith [hz]
        _ = |d| + |z| := add_comm _ _
    have h2 : Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2) ≤ Real.exp (-z ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hγ' : 0 ≤ γ * (z / t + d) ^ 2 := mul_nonneg hγ.le (sq_nonneg _)
      linarith
    have h3 : |z / t| = t⁻¹ * |z| := by
      rw [abs_div, abs_of_nonneg ht0.le, div_eq_mul_inv, mul_comm]
    rw [Real.norm_eq_abs, abs_mul, h3, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_pow]
    calc t⁻¹ * |z| * (|z / t + d| ^ k * Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2))
        _ ≤ t⁻¹ * |z| * ((|d| + |z|) ^ k * Real.exp (-z ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (inv_nonneg.mpr ht0.le) (abs_nonneg z))
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 k) h2 (Real.exp_nonneg _)
            (pow_nonneg (by positivity : (0:ℝ) ≤ |d| + |z|) k)
        _ = t⁻¹ * (|z| * (|d| + |z|) ^ k * Real.exp (-z ^ 2)) := by ring
  -- The difference as a single integral.
  have hdiff : m₁D (k + 1) γ t d - d * m₁D k γ t d =
      ∫ y : ℝ, (y - d) * y ^ k * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2) := by
    have h1 := integrable_pow_mul_exp_sub_sq (k + 1) γ hγ t d
    have h2 := integrable_pow_mul_exp_sub_sq k γ hγ t d
    have h2d : Integrable (fun y : ℝ => (d * y ^ k) *
        Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) volume := by
      refine (h2.const_mul d).congr ?_
      filter_upwards with y; ring
    dsimp [m₁D]
    rw [show (∫ y : ℝ, (y - d) * y ^ k * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) =
        (∫ y : ℝ, y ^ (k + 1) * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) -
          (∫ y : ℝ, (d * y ^ k) * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) by
      rw [← integral_sub h1 h2d]
      refine integral_congr_ae ?_; filter_upwards with y; ring]
    rw [show (∫ y : ℝ, (d * y ^ k) * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) =
        d * (∫ y : ℝ, y ^ k * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) by
      rw [show (∫ y : ℝ, (d * y ^ k) * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) =
          (∫ y : ℝ, d * (y ^ k * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2))) by
        refine integral_congr_ae ?_; filter_upwards with y; ring,
        integral_const_mul]]
  -- Translate to center `d`, then scale by `t`.
  have h1 : (∫ y : ℝ, (y - d) * y ^ k * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) =
      ∫ y : ℝ, y * (y + d) ^ k * Real.exp (-γ * (y + d) ^ 2 - t ^ 2 * y ^ 2) := by
    rw [← integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun y => (y - d) * y ^ k * Real.exp (-γ * y ^ 2 - t ^ 2 * (y - d) ^ 2)) d]
    refine integral_congr_ae ?_
    filter_upwards with y
    have hy : y + d - d = y := by ring
    rw [hy]
  have h2 : (∫ y : ℝ, y * (y + d) ^ k * Real.exp (-γ * (y + d) ^ 2 - t ^ 2 * y ^ 2)) =
      |t⁻¹| * ∫ z : ℝ, (z / t) * ((z / t + d) ^ k *
        Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2)) := by
    have hpt : ∀ y : ℝ, (fun z : ℝ => (z / t) * ((z / t + d) ^ k *
          Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2))) (t * y) =
        y * (y + d) ^ k * Real.exp (-γ * (y + d) ^ 2 - t ^ 2 * y ^ 2) := by
      intro y
      have hty : t * y / t = y := by field_simp [htne]
      have hexp : (t * y) ^ 2 = t ^ 2 * y ^ 2 := by ring
      show (t * y / t) * ((t * y / t + d) ^ k * Real.exp (-γ * (t * y / t + d) ^ 2 - (t * y) ^ 2)) =
        y * (y + d) ^ k * Real.exp (-γ * (y + d) ^ 2 - t ^ 2 * y ^ 2)
      rw [hty, hexp]
      ring
    rw [show (∫ y : ℝ, y * (y + d) ^ k * Real.exp (-γ * (y + d) ^ 2 - t ^ 2 * y ^ 2)) =
        (∫ y : ℝ, (fun z : ℝ => (z / t) * ((z / t + d) ^ k *
          Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2))) (t * y)) from
      integral_congr_ae (Filter.Eventually.of_forall (fun y => (hpt y).symm))]
    exact MeasureTheory.Measure.integral_comp_mul_left
      (fun z : ℝ => (z / t) * ((z / t + d) ^ k *
        Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2))) t
  rw [hdiff, h1, h2, abs_of_pos (by positivity : (0:ℝ) < t⁻¹)]
  have h3 : |(∫ z : ℝ, (z / t) * ((z / t + d) ^ k *
        Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2)))| ≤
      t⁻¹ * ∫ z : ℝ, |z| * (|d| + |z|) ^ k * Real.exp (-z ^ 2) := by
    have hF_int : Integrable (fun z : ℝ => (z / t) * ((z / t + d) ^ k *
        Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2))) volume :=
      (hE.const_mul t⁻¹).mono' (by fun_prop) (Filter.Eventually.of_forall hpw)
    calc |(∫ z : ℝ, (z / t) * ((z / t + d) ^ k *
          Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2)))|
        ≤ ∫ z : ℝ, |(z / t) * ((z / t + d) ^ k *
            Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2))| :=
          by simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun z : ℝ => (z / t) * ((z / t + d) ^ k *
                Real.exp (-γ * (z / t + d) ^ 2 - z ^ 2)))
        _ ≤ ∫ z : ℝ, t⁻¹ * (|z| * (|d| + |z|) ^ k * Real.exp (-z ^ 2)) :=
          integral_mono_ae hF_int.norm (hE.const_mul t⁻¹) (Filter.Eventually.of_forall hpw)
        _ = t⁻¹ * ∫ z : ℝ, |z| * (|d| + |z|) ^ k * Real.exp (-z ^ 2) :=
          integral_const_mul _ _
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ t⁻¹), pow_two t⁻¹, mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ t⁻¹)

/-! ### Integrability and differentiation of `t ↦ ∏ m₁D` on `Ioi 0` -/

/-- Products `t ↦ ∏ⱼ m₁D(κⱼ, γ, t, Eⱼ)` are integrable on `Ioi 0`: continuous on `Ioc 0 1`,
and for `t ≥ 1` dominated by `C·t⁻³` (each factor contributes `t⁻¹` by `m₁D_abs_le_div`). -/
private lemma integrableOn_m₁D_prod (κ : Fin 3 → ℕ) (γ : ℝ) (hγ : 0 < γ) (E : ℝ³) :
    IntegrableOn (fun t => ∏ j : Fin 3, m₁D (κ j) γ t (E j)) (Ioi (0:ℝ)) volume := by
  have hcont : Continuous (fun t => ∏ j : Fin 3, m₁D (κ j) γ t (E j)) :=
    continuous_finsetProd _ (fun j _ => m₁D_continuous_t (κ j) γ hγ (E j))
  rw [show Ioi (0:ℝ) = Ioc (0:ℝ) 1 ∪ Ioi (1:ℝ) from
    (Ioc_union_Ioi_eq_Ioi (le_of_lt (by norm_num : (0:ℝ) < 1))).symm]
  refine IntegrableOn.union ?_ ?_
  · exact (hcont.continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set
      Set.Ioc_subset_Icc_self
  · set C : ℝ := ∏ j : Fin 3, (∫ z : ℝ, (|E j| + |z|) ^ (κ j) * Real.exp (-z ^ 2)) with hC_def
    refine Integrable.mono' (g := fun t => C * t ^ (-(3:ℝ)))
      (Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3:ℝ)) < -1)
        (by norm_num : (0:ℝ) < 1)) _)
      hcont.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have ht1 : (1:ℝ) ≤ t := (mem_Ioi.mp ht).le
    have ht0 : (0:ℝ) < t := by linarith [mem_Ioi.mp ht]
    rw [Real.norm_eq_abs]
    calc |∏ j : Fin 3, m₁D (κ j) γ t (E j)|
        _ = ∏ j : Fin 3, |m₁D (κ j) γ t (E j)| := Finset.abs_prod _ _
        _ ≤ ∏ j : Fin 3, (t⁻¹ * (∫ z : ℝ, (|E j| + |z|) ^ (κ j) *
              Real.exp (-z ^ 2))) := by
          refine Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => ?_)
          exact m₁D_abs_le_div (κ j) γ hγ t (E j) ht1
        _ = t⁻¹ ^ 3 * C := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            hC_def]
        _ = C * t ^ (-(3:ℝ)) := by
          have h : (t⁻¹ : ℝ) ^ 3 = t ^ (-(3:ℝ)) := by
            rw [inv_pow, ← Real.rpow_natCast t 3, ← Real.rpow_neg ht0.le]
            norm_num
          rw [h]; ring

/-- Pointwise `min` of continuous-on-a-set functions is continuous on that set. -/
private lemma continuousOn_min' {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x => min (f x) (g x)) s :=
  fun x hx => Filter.Tendsto.min (hf x hx) (hg x hx)

/-- `t ^ (-(2:ℝ)) = (t²)⁻¹` for `0 ≤ t`. -/
private lemma rpow_neg_two (t : ℝ) (ht : 0 ≤ t) : t ^ (-(2:ℝ)) = (t ^ 2)⁻¹ := by
  have h : t ^ (2:ℝ) = t ^ 2 := Real.rpow_natCast t 2
  rw [Real.rpow_neg ht, h]

/-- Differentiation of `x ↦ ∫_{t>0} ∏ⱼ m₁D(νⱼ, γ, t, (D[i:=x])ⱼ) dt` under the integral sign:
only the `i`-th factor depends on `x` (with derivative given by `hasDerivAt_m₁D_d`), and the
domination `2K·min(t², t⁻²)` is integrable on `Ioi 0`. -/
private lemma hasDerivAt_integral_m₁D_prod (ν : Fin 3 → ℕ) (γ : ℝ) (hγ : 0 < γ)
    (i : Fin 3) (D : ℝ³) :
    IntegrableOn (fun t => (2 * t ^ 2 * (m₁D (ν i + 1) γ t (D i) - (D i) * m₁D (ν i) γ t (D i))) *
        ∏ j ∈ Finset.univ.erase i, m₁D (ν j) γ t (D j)) (Ioi (0:ℝ)) volume ∧
    HasDerivAt (fun x => ∫ t in Ioi (0:ℝ), ∏ j : Fin 3, m₁D (ν j) γ t ((Function.update D i x) j))
      (∫ t in Ioi (0:ℝ), (2 * t ^ 2 * (m₁D (ν i + 1) γ t (D i) - (D i) * m₁D (ν i) γ t (D i))) *
        ∏ j ∈ Finset.univ.erase i, m₁D (ν j) γ t (D j)) (D i) := by
  -- Abbreviations
  set Bnd : ℕ → ℝ := fun k => ∫ y : ℝ, |y| ^ k * Real.exp (-γ * y ^ 2) with hBnd_def
  have hBnd_nn : ∀ k, 0 ≤ Bnd k := fun k => by
    dsimp [Bnd]
    exact integral_nonneg (fun y => by positivity)
  set B : ℝ → ℝ := fun t => ∏ j ∈ Finset.univ.erase i, m₁D (ν j) γ t (D j) with hB_def
  set ED : ℕ → ℝ := fun k => ∫ z : ℝ, (|D i| + 1 + |z|) ^ k * Real.exp (-z ^ 2) with hED_def
  set E'D : ℕ → ℝ := fun k => ∫ z : ℝ, |z| * (|D i| + 1 + |z|) ^ k * Real.exp (-z ^ 2)
    with hE'D_def
  set EB : ℝ := ∏ j ∈ Finset.univ.erase i, (∫ z : ℝ, (|D j| + |z|) ^ (ν j) *
    Real.exp (-z ^ 2)) with hEB_def
  have hEB_nn : 0 ≤ EB := by
    dsimp [EB]
    refine Finset.prod_nonneg (fun j _ => ?_)
    exact integral_nonneg (fun z => by positivity)
  set K₁ : ℝ := (Bnd (ν i + 1) + (|D i| + 1) * Bnd (ν i)) *
    ∏ j ∈ Finset.univ.erase i, Bnd (ν j) with hK1_def
  have hK1_nn : 0 ≤ K₁ := by
    dsimp [K₁]
    exact mul_nonneg (add_nonneg (hBnd_nn _) (mul_nonneg (by positivity) (hBnd_nn _)))
      (Finset.prod_nonneg (fun j _ => hBnd_nn _))
  set K₂ : ℝ := (2 * E'D (ν i)) * EB with hK2_def
  have hK2_nn : 0 ≤ K₂ := by
    dsimp [K₂]
    refine mul_nonneg (mul_nonneg (by norm_num) ?_) hEB_nn
    dsimp [E'D]
    exact integral_nonneg (fun z => by positivity)
  set K : ℝ := max K₁ K₂ with hK_def
  have hK_nn : 0 ≤ K := by dsimp [K]; exact le_max_of_le_left hK1_nn
  set bd : ℝ → ℝ := fun t => 2 * K * min (t ^ 2) (t ^ (-(2:ℝ))) with hbd_def
  -- The product splits off the `i`-th factor.
  have h_prod_eq : ∀ x t : ℝ, (∏ j : Fin 3, m₁D (ν j) γ t ((Function.update D i x) j)) =
      m₁D (ν i) γ t x * B t := by
    intro x t
    rw [← Finset.mul_prod_erase Finset.univ (fun j => m₁D (ν j) γ t ((Function.update D i x) j))
      (Finset.mem_univ i), Function.update_self]
    refine congr_arg (m₁D (ν i) γ t x * ·) ?_
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Finset.mem_erase] at hj
    rw [Function.update_of_ne hj.1]
  -- `rpow_neg_two`-based `min` simplifications.
  have hmin_small : ∀ t : ℝ, 0 < t → t ≤ 1 → min (t ^ 2) (t ^ (-(2:ℝ))) = t ^ 2 := by
    intro t ht0 ht1
    apply min_eq_left
    rw [rpow_neg_two t ht0.le]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht0, ht1]
    exact ((one_le_inv₀ (pow_pos ht0 2)).mpr ht2).trans' (pow_le_one₀ ht0.le ht1)
  have hmin_large : ∀ t : ℝ, 1 ≤ t → min (t ^ 2) (t ^ (-(2:ℝ))) = t ^ (-(2:ℝ)) := by
    intro t ht1
    apply min_eq_right
    rw [rpow_neg_two t (by linarith)]
    have ht2 : (1:ℝ) ≤ t ^ 2 := by nlinarith
    exact inv_le_one_of_one_le₀ ht2 |>.trans ht2
  -- Apply the dominated-differentiation lemma.
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))) (x₀ := D i) (s := Metric.ball (D i) 1)
    (F := fun x t : ℝ => ∏ j : Fin 3, m₁D (ν j) γ t ((Function.update D i x) j))
    (F' := fun x t : ℝ => (2 * t ^ 2 * (m₁D (ν i + 1) γ t x - x * m₁D (ν i) γ t x)) * B t)
    (bound := bd)
    (Metric.ball_mem_nhds (D i) one_pos) ?_ ?_ ?_ ?_ ?_ ?_)
  · exact key
  · -- `hF_meas`
    refine Filter.Eventually.of_forall (fun x => ?_)
    exact (continuous_finsetProd _ (fun j _ =>
      m₁D_continuous_t (ν j) γ hγ ((Function.update D i x) j))).aestronglyMeasurable
  · -- `hF_int`
    have hEq : (fun t => ∏ j : Fin 3, m₁D (ν j) γ t ((Function.update D i (D i)) j)) =
        fun t => ∏ j : Fin 3, m₁D (ν j) γ t (D j) := by
      rw [Function.update_eq_self]
    rw [hEq]
    exact integrableOn_m₁D_prod ν γ hγ D
  · -- `hF'_meas`
    have hc1 : Continuous fun t => 2 * t ^ 2 *
        (m₁D (ν i + 1) γ t (D i) - (D i) * m₁D (ν i) γ t (D i)) :=
      ((continuous_pow 2).const_mul 2).mul
        ((m₁D_continuous_t (ν i + 1) γ hγ (D i)).sub
          ((m₁D_continuous_t (ν i) γ hγ (D i)).const_mul (D i)))
    have hcB : Continuous B :=
      continuous_finsetProd _ (fun j _ => m₁D_continuous_t (ν j) γ hγ (D j))
    exact (hc1.mul hcB).aestronglyMeasurable
  · -- `h_bound`
    refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    intro x hx
    have ht0 : (0:ℝ) < t := ht
    have hx_abs : |x| ≤ |D i| + 1 := by
      have hxx := Metric.mem_ball.mp hx
      rw [Real.dist_eq] at hxx
      calc |x| = |x - D i + D i| := by congr 1; ring
        _ ≤ |x - D i| + |D i| := abs_add_le _ _
        _ ≤ 1 + |D i| := by linarith [hxx.le]
        _ = |D i| + 1 := by ring
    have h_norm : ‖(2 * t ^ 2 * (m₁D (ν i + 1) γ t x - x * m₁D (ν i) γ t x)) * B t‖ =
        2 * t ^ 2 * |m₁D (ν i + 1) γ t x - x * m₁D (ν i) γ t x| * |B t| := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * t ^ 2)]
    have hB_abs : |B t| = ∏ j ∈ Finset.univ.erase i, |m₁D (ν j) γ t (D j)| := by
      dsimp [B]
      rw [Finset.abs_prod]
    by_cases ht1 : t ≤ 1
    · -- Small `t`: `‖F'‖ ≤ 2t²·K₁ ≤ 2K·t² = bd t`.
      have hB_le : |B t| ≤ ∏ j ∈ Finset.univ.erase i, Bnd (ν j) := by
        rw [hB_abs]
        exact Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ =>
          m₁D_abs_le (ν j) γ hγ t (D j))
      have hdiff_le : |m₁D (ν i + 1) γ t x - x * m₁D (ν i) γ t x| ≤
          Bnd (ν i + 1) + |x| * Bnd (ν i) := by
        calc |m₁D (ν i + 1) γ t x - x * m₁D (ν i) γ t x|
            _ ≤ |m₁D (ν i + 1) γ t x| + |x * m₁D (ν i) γ t x| := by
              simpa [sub_zero, zero_sub, abs_neg] using
                abs_sub_le (m₁D (ν i + 1) γ t x) 0 (x * m₁D (ν i) γ t x)
            _ = |m₁D (ν i + 1) γ t x| + |x| * |m₁D (ν i) γ t x| := by rw [abs_mul]
            _ ≤ Bnd (ν i + 1) + |x| * Bnd (ν i) :=
              add_le_add (m₁D_abs_le (ν i + 1) γ hγ t x)
                (mul_le_mul_of_nonneg_left (m₁D_abs_le (ν i) γ hγ t x) (abs_nonneg x))
      rw [h_norm]
      calc 2 * t ^ 2 * |m₁D (ν i + 1) γ t x - x * m₁D (ν i) γ t x| * |B t|
          _ ≤ 2 * t ^ 2 * (Bnd (ν i + 1) + |x| * Bnd (ν i)) *
              (∏ j ∈ Finset.univ.erase i, Bnd (ν j)) := by
            have h1 : 2 * t ^ 2 * |m₁D (ν i + 1) γ t x - x * m₁D (ν i) γ t x| ≤
                2 * t ^ 2 * (Bnd (ν i + 1) + |x| * Bnd (ν i)) :=
              mul_le_mul_of_nonneg_left hdiff_le (by positivity : (0:ℝ) ≤ 2 * t ^ 2)
            exact mul_le_mul h1 hB_le (abs_nonneg _)
              (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * t ^ 2)
                (add_nonneg (hBnd_nn _) (mul_nonneg (abs_nonneg x) (hBnd_nn _))))
          _ ≤ 2 * t ^ 2 * (Bnd (ν i + 1) + (|D i| + 1) * Bnd (ν i)) *
              (∏ j ∈ Finset.univ.erase i, Bnd (ν j)) := by
            have h1 : 2 * t ^ 2 * (Bnd (ν i + 1) + |x| * Bnd (ν i)) ≤
                2 * t ^ 2 * (Bnd (ν i + 1) + (|D i| + 1) * Bnd (ν i)) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hx_abs (hBnd_nn _)))
                (by positivity : (0:ℝ) ≤ 2 * t ^ 2)
            exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg (fun j _ => hBnd_nn _))
          _ = 2 * K₁ * t ^ 2 := by dsimp [K₁]; ring
          _ ≤ 2 * K * min (t ^ 2) (t ^ (-(2:ℝ))) := by
            rw [hmin_small t ht0 ht1]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 2))
              (sq_nonneg t)
          _ = bd t := rfl
    · -- Large `t`: `‖F'‖ ≤ t⁻²·K₂ ≤ 2K·t⁻² = bd t`.
      have ht1' : (1:ℝ) ≤ t := le_of_not_ge ht1
      have hB_le : |B t| ≤ t⁻¹ ^ 2 * EB := by
        rw [hB_abs]
        calc ∏ j ∈ Finset.univ.erase i, |m₁D (ν j) γ t (D j)|
            _ ≤ ∏ j ∈ Finset.univ.erase i, (t⁻¹ * (∫ z : ℝ, (|D j| + |z|) ^ (ν j) *
                  Real.exp (-z ^ 2))) := by
              refine Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => ?_)
              exact m₁D_abs_le_div (ν j) γ hγ t (D j) ht1'
            _ = t⁻¹ ^ 2 * EB := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
              refine congr_arg (· * EB) ?_
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                Fintype.card_fin]
      have hdiff_le : |m₁D (ν i + 1) γ t x - x * m₁D (ν i) γ t x| ≤
          t⁻¹ ^ 2 * E'D (ν i) := by
        refine (m₁D_sub_abs_le_div_sq (ν i) γ hγ t x ht1').trans ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ t⁻¹ ^ 2)
        have h_abs : (|(|D i| + 1)| : ℝ) = |D i| + 1 := abs_of_nonneg (by positivity)
        have h_int_r : Integrable (fun z : ℝ => |z| * (|D i| + 1 + |z|) ^ (ν i) *
            Real.exp (-z ^ 2)) volume := by
          have h := integrable_abs_mul_abs_add_pow_mul_exp (ν i) (|D i| + 1)
          rw [h_abs] at h
          exact h
        have h_mono : (∫ z : ℝ, |z| * (|x| + |z|) ^ (ν i) * Real.exp (-z ^ 2)) ≤
            ∫ z : ℝ, |z| * (|D i| + 1 + |z|) ^ (ν i) * Real.exp (-z ^ 2) := by
          refine integral_mono_ae (integrable_abs_mul_abs_add_pow_mul_exp (ν i) x) h_int_r ?_
          refine Filter.Eventually.of_forall (fun z => ?_)
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg z)
          exact pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ |x| + |z|)
            (add_le_add_left hx_abs |z|) (ν i)
        exact h_mono
      rw [h_norm]
      calc 2 * t ^ 2 * |m₁D (ν i + 1) γ t x - x * m₁D (ν i) γ t x| * |B t|
          _ ≤ 2 * t ^ 2 * (t⁻¹ ^ 2 * E'D (ν i)) * (t⁻¹ ^ 2 * EB) := by
            have h1 : 2 * t ^ 2 * |m₁D (ν i + 1) γ t x - x * m₁D (ν i) γ t x| ≤
                2 * t ^ 2 * (t⁻¹ ^ 2 * E'D (ν i)) :=
              mul_le_mul_of_nonneg_left hdiff_le (by positivity : (0:ℝ) ≤ 2 * t ^ 2)
            exact mul_le_mul h1 hB_le (abs_nonneg _)
              (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * t ^ 2)
                (mul_nonneg (by positivity : (0:ℝ) ≤ t⁻¹ ^ 2)
                  (by dsimp [E'D]; exact integral_nonneg (fun z => by positivity))))
          _ = t⁻¹ ^ 2 * K₂ := by
            dsimp [K₂]
            field_simp [ht0.ne']
            try ring
          _ ≤ 2 * K * min (t ^ 2) (t ^ (-(2:ℝ))) := by
            rw [hmin_large t ht1', rpow_neg_two t ht0.le]
            have h1 : t⁻¹ ^ 2 * K₂ ≤ t⁻¹ ^ 2 * K :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity : (0:ℝ) ≤ t⁻¹ ^ 2)
            have h2 : t⁻¹ ^ 2 * K ≤ 2 * K * (t ^ 2)⁻¹ := by
              rw [inv_pow]
              nlinarith [hK_nn, inv_nonneg.mpr (sq_nonneg t)]
            exact h1.trans h2
          _ = bd t := rfl
  · -- `bound_integrable`
    rw [hbd_def]
    rw [show Ioi (0:ℝ) = Ioc (0:ℝ) 1 ∪ Ioi (1:ℝ) from
      (Ioc_union_Ioi_eq_Ioi (le_of_lt (by norm_num : (0:ℝ) < 1))).symm]
    refine IntegrableOn.union ?_ ?_
    · -- On `Ioc 0 1`: `bd ≤ 2K` (constant).
      refine Integrable.mono' (g := fun _ => 2 * K)
        (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (hC := enorm_ne_top)) ?_ ?_
      · have hcont : ContinuousOn bd (Ioc (0:ℝ) 1) := by
          have h1 : ContinuousOn (fun t => t ^ (-(2:ℝ))) (Ioc (0:ℝ) 1) := by
            have h2 : ContinuousOn (fun t => (t ^ 2)⁻¹) (Ioc (0:ℝ) 1) :=
              (continuous_pow 2).continuousOn.inv₀ (fun t ht => pow_ne_zero 2 (ne_of_gt ht.1))
            exact h2.congr (fun t ht => rpow_neg_two t ht.1.le)
          exact (continuousOn_min' (continuous_pow 2).continuousOn h1).const_mul _
        exact hcont.aestronglyMeasurable measurableSet_Ioc
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
        refine Filter.Eventually.of_forall (fun t ht => ?_)
        have ht0 : 0 < t := ht.1
        have ht1 : t ≤ 1 := ht.2
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * K *
          min (t ^ 2) (t ^ (-(2:ℝ))))]
        have hmin_nn : 0 ≤ min (t ^ 2) (t ^ (-(2:ℝ))) := by
          refine le_min (sq_nonneg t) ?_
          rw [rpow_neg_two t ht0.le]
          positivity
        calc 2 * K * min (t ^ 2) (t ^ (-(2:ℝ)))
            _ ≤ 2 * K * t ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 2 * K)
              exact min_le_left _ _
            _ ≤ 2 * K * 1 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 2 * K)
              nlinarith [ht0, ht1]
            _ = 2 * K := mul_one _
    · -- On `Ioi 1`: `bd = 2K·t^(-2)` since `min (t², t⁻²) ≤ t⁻²`, integrable.
      refine Integrable.mono' (g := fun t => 2 * K * t ^ (-(2:ℝ)))
        (Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(2:ℝ)) < -1)
          (by norm_num : (0:ℝ) < 1)) _) ?_ ?_
      · have hcont : ContinuousOn bd (Ioi (1:ℝ)) := by
          have h1 : ContinuousOn (fun t => t ^ (-(2:ℝ))) (Ioi (1:ℝ)) := by
            have h2 : ContinuousOn (fun t => (t ^ 2)⁻¹) (Ioi (1:ℝ)) :=
              (continuous_pow 2).continuousOn.inv₀ (fun t ht =>
                pow_ne_zero 2 (ne_of_gt (by linarith [mem_Ioi.mp ht])))
            exact h2.congr (fun t ht => rpow_neg_two t (by linarith [mem_Ioi.mp ht]))
          exact (continuousOn_min' (continuous_pow 2).continuousOn h1).const_mul _
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
        refine Filter.Eventually.of_forall (fun t ht => ?_)
        have ht1 : (1:ℝ) ≤ t := (mem_Ioi.mp ht).le
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * K *
          min (t ^ 2) (t ^ (-(2:ℝ))))]
        apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 2 * K)
        exact min_le_right _ _
  · -- `h_diff`
    refine Filter.Eventually.of_forall (fun t x _ => ?_)
    have hfun : (fun x' => ∏ j : Fin 3, m₁D (ν j) γ t ((Function.update D i x') j)) =
        fun x' => m₁D (ν i) γ t x' * B t := funext (fun x' => h_prod_eq x' t)
    rw [hfun]
    exact (hasDerivAt_m₁D_d (ν i) γ hγ t x).mul_const (B t)

/-- Base case of the Coulomb moment: the s-type (zero-moment) identity `integral_exp_neg_mul_sq_coulomb`. -/
lemma coulombMomentν_zero (γ : ℝ) (hγ : 0 < γ) (D : ℝ³) :
    coulombMomentν 0 γ D = (2 * π / γ) * boys0 (γ * ∑ i : Fin 3, (D i) ^ 2) := by
  simp only [coulombMomentν, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
  exact integral_exp_neg_mul_sq_coulomb γ hγ D

/-- McMurchie–Davidson transfer recurrence (one-electron). Raising the `i`-th Cartesian moment by
one costs a `Dᵢ`-derivative of the lower moment (from `rᵢ·exp(-γ‖r‖²) = -(2γ)⁻¹·∂_{rᵢ}exp(-γ‖r‖²)`
and integration by parts, using `∂_{rᵢ} coulomb(r,D) = -∂_{Dᵢ} coulomb(r,D)`), plus a
`(νᵢ/(2γ))·coulombMomentν(ν-eᵢ)` term from differentiating the polynomial prefactor. -/
lemma coulombMomentν_succ (ν : Fin 3 → ℕ) (γ : ℝ) (hγ : 0 < γ) (i : Fin 3) (D : ℝ³) :
    coulombMomentν (Function.update ν i (ν i + 1)) γ D =
      (ν i : ℝ) / (2 * γ) * coulombMomentν (Function.update ν i (ν i - 1)) γ D
        - (1 / (2 * γ))
            * deriv (fun x => coulombMomentν ν γ (Function.update D i x)) (D i) := by
  set B : ℝ → ℝ := fun t => ∏ j ∈ Finset.univ.erase i, m₁D (ν j) γ t (D j) with hB_def
  -- Representations of the three moments as `t`-integrals.
  have hrep1 := coulombMomentν_eq_integral_m₁D (Function.update ν i (ν i + 1)) γ hγ D
  have hrep2 := coulombMomentν_eq_integral_m₁D (Function.update ν i (ν i - 1)) γ hγ D
  -- Product splits isolating the `i`-th factor.
  have hsplit1 : ∀ t : ℝ, (∏ j : Fin 3, m₁D ((Function.update ν i (ν i + 1)) j) γ t (D j)) =
      m₁D (ν i + 1) γ t (D i) * B t := by
    intro t
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    refine congr_arg (m₁D (ν i + 1) γ t (D i) * ·) ?_
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Finset.mem_erase] at hj
    rw [Function.update_of_ne hj.1]
  have hsplit2 : ∀ t : ℝ, (∏ j : Fin 3, m₁D ((Function.update ν i (ν i - 1)) j) γ t (D j)) =
      m₁D (ν i - 1) γ t (D i) * B t := by
    intro t
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    refine congr_arg (m₁D (ν i - 1) γ t (D i) * ·) ?_
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Finset.mem_erase] at hj
    rw [Function.update_of_ne hj.1]
  -- The `Dᵢ`-derivative of the moment.
  have hderiv : deriv (fun x => coulombMomentν ν γ (Function.update D i x)) (D i) =
      (2 / Real.sqrt π) * ∫ t in Ioi (0:ℝ), (2 * t ^ 2 *
        (m₁D (ν i + 1) γ t (D i) - (D i) * m₁D (ν i) γ t (D i))) * B t := by
    have hfun : (fun x => coulombMomentν ν γ (Function.update D i x)) =
        fun x => (2 / Real.sqrt π) * ∫ t in Ioi (0:ℝ),
          ∏ j : Fin 3, m₁D (ν j) γ t ((Function.update D i x) j) :=
      funext (fun x => coulombMomentν_eq_integral_m₁D ν γ hγ (Function.update D i x))
    rw [hfun, deriv_const_mul _ (hasDerivAt_integral_m₁D_prod ν γ hγ i D).2.differentiableAt]
    refine congr_arg ((2 / Real.sqrt π) * ·) ?_
    exact (hasDerivAt_integral_m₁D_prod ν γ hγ i D).2.deriv
  -- Integrability of the pieces.
  have hint1 : IntegrableOn (fun t => m₁D (ν i + 1) γ t (D i) * B t) (Ioi (0:ℝ)) volume := by
    rw [show (fun t => m₁D (ν i + 1) γ t (D i) * B t) =
        fun t => ∏ j : Fin 3, m₁D ((Function.update ν i (ν i + 1)) j) γ t (D j) from
      funext (fun t => (hsplit1 t).symm)]
    exact integrableOn_m₁D_prod _ γ hγ D
  have hint2 : IntegrableOn (fun t => m₁D (ν i - 1) γ t (D i) * B t) (Ioi (0:ℝ)) volume := by
    rw [show (fun t => m₁D (ν i - 1) γ t (D i) * B t) =
        fun t => ∏ j : Fin 3, m₁D ((Function.update ν i (ν i - 1)) j) γ t (D j) from
      funext (fun t => (hsplit2 t).symm)]
    exact integrableOn_m₁D_prod _ γ hγ D
  have hint3 := (hasDerivAt_integral_m₁D_prod ν γ hγ i D).1
  -- The pointwise integrand identity from `m₁D_succ`.
  have hpt : ∀ t : ℝ, m₁D (ν i + 1) γ t (D i) * B t =
      ((ν i : ℝ) / (2 * γ)) * (m₁D (ν i - 1) γ t (D i) * B t) -
        (1 / (2 * γ)) * ((2 * t ^ 2 *
          (m₁D (ν i + 1) γ t (D i) - (D i) * m₁D (ν i) γ t (D i))) * B t) := by
    intro t
    have key := m₁D_succ (ν i) γ hγ t (D i)
    have ha_pos : (0:ℝ) < γ + t ^ 2 := by nlinarith [hγ, sq_nonneg t]
    rw [key]
    field_simp [hγ.ne', ha_pos.ne']
    ring
  -- Assemble.
  rw [hrep1, hrep2, hderiv]
  rw [show (∫ t in Ioi (0:ℝ), ∏ j : Fin 3, m₁D ((Function.update ν i (ν i + 1)) j) γ t (D j)) =
      (∫ t in Ioi (0:ℝ), m₁D (ν i + 1) γ t (D i) * B t) from
    setIntegral_congr_ae measurableSet_Ioi (Filter.Eventually.of_forall (fun t _ => hsplit1 t))]
  rw [show (∫ t in Ioi (0:ℝ), ∏ j : Fin 3, m₁D ((Function.update ν i (ν i - 1)) j) γ t (D j)) =
      (∫ t in Ioi (0:ℝ), m₁D (ν i - 1) γ t (D i) * B t) from
    setIntegral_congr_ae measurableSet_Ioi (Filter.Eventually.of_forall (fun t _ => hsplit2 t))]
  rw [show (∫ t in Ioi (0:ℝ), m₁D (ν i + 1) γ t (D i) * B t) =
      (∫ t in Ioi (0:ℝ), ((ν i : ℝ) / (2 * γ)) * (m₁D (ν i - 1) γ t (D i) * B t) -
        (1 / (2 * γ)) * ((2 * t ^ 2 *
          (m₁D (ν i + 1) γ t (D i) - (D i) * m₁D (ν i) γ t (D i))) * B t)) from
    setIntegral_congr_ae measurableSet_Ioi (Filter.Eventually.of_forall (fun t _ => hpt t))]
  rw [integral_sub (hint2.const_mul _) (hint3.const_mul _), integral_const_mul,
    integral_const_mul]
  ring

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

/-! ### Growth bounds for the one-electron Coulomb moment

The transfer recurrences are proved by differentiating `eriMomentν` with respect to the Coulomb
center `W`. The dominating functions required by the dominated-differentiation theorem are obtained
from a polynomial growth bound on `coulombMomentν` (in its center), which in turn follows from the
`m₁D` representation: each `m₁D` factor decays like `t⁻¹` for large `t`, so the residual
`t`-integral is bounded by a constant depending only polynomially on the center. -/

/-- Explicit constant in the polynomial growth bound for `coulombMomentν`:
`|coulombMomentν ν γ D| ≤ coulombMomentνGrowth ν γ · ∏ᵢ (1 + |Dᵢ|)^(νᵢ)`. The two terms come from
splitting the `t`-integral at `t = 1`: on `(0,1]` the `m₁D` factors are uniformly bounded by
`∫|y|^(νᵢ) e^(-γy²)`, while for `t ≥ 1` they decay like `t⁻¹` and the residual `t⁻³` is
integrated over `(1,∞)`. -/
private noncomputable def coulombMomentνGrowth (ν : Fin 3 → ℕ) (γ : ℝ) : ℝ :=
  (2 / Real.sqrt π) *
    ((∏ j : Fin 3, ∫ y : ℝ, |y| ^ (ν j) * Real.exp (-γ * y ^ 2)) +
      (∫ t in Ioi (1 : ℝ), t⁻¹ ^ 3) *
        ∏ j : Fin 3, ∫ z : ℝ, (1 + |z|) ^ (ν j) * Real.exp (-z ^ 2))

private lemma coulombMomentνGrowth_nonneg (ν : Fin 3 → ℕ) (γ : ℝ) :
    0 ≤ coulombMomentνGrowth ν γ := by
  refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
  · exact Finset.prod_nonneg fun j _ => integral_nonneg fun y => by positivity
  · refine mul_nonneg ?_ (Finset.prod_nonneg fun j _ => integral_nonneg fun z => by positivity)
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := by linarith [Set.mem_Ioi.mp ht]
    positivity

/-- 1D polynomial-Gaussian integrability with a shifted factor: `(1+|x|)^K · |x|^N · e^{-γx²}`
is integrable for `0 < γ` (binomial expansion into `integrable_abs_pow_mul_exp_1d` monomials). -/
private lemma integrable_one_add_abs_pow_mul_abs_pow_exp_1d (K N : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    Integrable (fun x : ℝ => (1 + |x|) ^ K * |x| ^ N * Real.exp (-γ * x ^ 2)) volume := by
  rw [show (fun x : ℝ => (1 + |x|) ^ K * |x| ^ N * Real.exp (-γ * x ^ 2)) =
      fun x : ℝ => ∑ m ∈ Finset.range (K + 1),
        (K.choose m : ℝ) * (|x| ^ (K - m + N) * Real.exp (-γ * x ^ 2)) from ?_]
  · refine integrable_finsetSum _ fun m _ => ?_
    exact (integrable_abs_pow_mul_exp_1d (K - m + N) γ hγ).const_mul _
  · funext x
    rw [add_pow]
    simp only [one_pow, one_mul]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : |x| ^ (K - m) * |x| ^ N = |x| ^ (K - m + N) := by rw [← pow_add]
    calc |x| ^ (K - m) * ↑(K.choose m) * |x| ^ N * Real.exp (-γ * x ^ 2)
        = ↑(K.choose m) * ((|x| ^ (K - m) * |x| ^ N) * Real.exp (-γ * x ^ 2)) := by ring
      _ = ↑(K.choose m) * (|x| ^ (K - m + N) * Real.exp (-γ * x ^ 2)) := by rw [h1]

/-- Pointwise bound on the product of `m₁D` factors: on `t ≤ 1` by the uniform bounds
`∫|y|^(νᵢ)e^(-γy²)`, and on `t ≥ 1` by the decay `t⁻¹` of each factor (three factors give
`t⁻³`), with the residual `z`-integrals bounded by `(1+|Dᵢ|)^(νᵢ) · ∫(1+|z|)^(νᵢ)e^(-z²)`. -/
private lemma m₁D_prod_abs_le (ν : Fin 3 → ℕ) (γ : ℝ) (hγ : 0 < γ) (D : ℝ³) (t : ℝ) :
    |∏ j : Fin 3, m₁D (ν j) γ t (D j)| ≤
      (if t ≤ 1 then ∏ j : Fin 3, ∫ y : ℝ, |y| ^ (ν j) * Real.exp (-γ * y ^ 2)
        else t⁻¹ ^ 3 * ∏ j : Fin 3,
          ((1 + |D j|) ^ (ν j) * ∫ z : ℝ, (1 + |z|) ^ (ν j) * Real.exp (-z ^ 2))) := by
  rw [Finset.abs_prod]
  by_cases ht1 : t ≤ 1
  · rw [if_pos ht1]
    exact Finset.prod_le_prod (fun j _ => abs_nonneg _) fun j _ => m₁D_abs_le (ν j) γ hγ t (D j)
  · rw [if_neg ht1]
    have ht1' : (1 : ℝ) ≤ t := le_of_not_ge ht1
    have hE : ∀ j : Fin 3, (∫ z : ℝ, (|D j| + |z|) ^ (ν j) * Real.exp (-z ^ 2)) ≤
        (1 + |D j|) ^ (ν j) * ∫ z : ℝ, (1 + |z|) ^ (ν j) * Real.exp (-z ^ 2) := by
      intro j
      rw [← integral_const_mul]
      refine integral_mono_ae (integrable_abs_add_pow_mul_exp (ν j) (D j)) ?_ ?_
      · simpa using (integrable_abs_add_pow_mul_exp (ν j) (1 : ℝ)).const_mul ((1 + |D j|) ^ (ν j))
      · filter_upwards with z
        have hpow : (|D j| + |z|) ^ (ν j) ≤ (1 + |D j|) ^ (ν j) * (1 + |z|) ^ (ν j) := by
          calc (|D j| + |z|) ^ (ν j) ≤ ((1 + |D j|) * (1 + |z|)) ^ (ν j) := by
                refine pow_le_pow_left₀ (by positivity) ?_ _
                have h1 := abs_nonneg (D j); have h2 := abs_nonneg z; nlinarith
            _ = (1 + |D j|) ^ (ν j) * (1 + |z|) ^ (ν j) := mul_pow _ _ _
        calc (|D j| + |z|) ^ (ν j) * Real.exp (-z ^ 2)
            ≤ ((1 + |D j|) ^ (ν j) * (1 + |z|) ^ (ν j)) * Real.exp (-z ^ 2) :=
              mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
          _ = (1 + |D j|) ^ (ν j) * ((1 + |z|) ^ (ν j) * Real.exp (-z ^ 2)) := by ring
    calc ∏ j : Fin 3, |m₁D (ν j) γ t (D j)|
        ≤ ∏ j : Fin 3, (t⁻¹ * ∫ z : ℝ, (|D j| + |z|) ^ (ν j) * Real.exp (-z ^ 2)) :=
          Finset.prod_le_prod (fun j _ => abs_nonneg _) fun j _ =>
            m₁D_abs_le_div (ν j) γ hγ t (D j) ht1'
      _ = t⁻¹ ^ 3 * ∏ j : Fin 3, ∫ z : ℝ, (|D j| + |z|) ^ (ν j) * Real.exp (-z ^ 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ t⁻¹ ^ 3 * ∏ j : Fin 3,
            ((1 + |D j|) ^ (ν j) * ∫ z : ℝ, (1 + |z|) ^ (ν j) * Real.exp (-z ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun j _ => ?_) fun j _ => hE j)
            (by positivity)
          exact integral_nonneg fun z => by positivity

/-- Polynomial growth of the one-electron Coulomb moment in its center:
`|coulombMomentν ν γ D| ≤ coulombMomentνGrowth ν γ · ∏ᵢ (1 + |Dᵢ|)^(νᵢ)`. Composing the `m₁D`
representation with `m₁D_prod_abs_le` and integrating. -/
private lemma coulombMomentν_abs_le (ν : Fin 3 → ℕ) (γ : ℝ) (hγ : 0 < γ) (D : ℝ³) :
    |coulombMomentν ν γ D| ≤ coulombMomentνGrowth ν γ * ∏ j : Fin 3, (1 + |D j|) ^ (ν j) := by
  set B : ℝ := ∏ j : Fin 3, ∫ y : ℝ, |y| ^ (ν j) * Real.exp (-γ * y ^ 2) with hB
  set G : ℝ := ∏ j : Fin 3, ∫ z : ℝ, (1 + |z|) ^ (ν j) * Real.exp (-z ^ 2) with hG
  set Ki : ℝ := ∫ t in Ioi (1 : ℝ), t⁻¹ ^ 3 with hKi
  set P : ℝ := ∏ j : Fin 3, (1 + |D j|) ^ (ν j) with hP
  have hB_nn : 0 ≤ B := Finset.prod_nonneg fun j _ => integral_nonneg fun y => by positivity
  have hG_nn : 0 ≤ G := Finset.prod_nonneg fun j _ => integral_nonneg fun z => by positivity
  have hKi_nn : 0 ≤ Ki := by
    rw [hKi]
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := by linarith [Set.mem_Ioi.mp ht]
    positivity
  have hP_ge : 1 ≤ P := by
    rw [hP]
    refine Finset.one_le_prod fun j _ => one_le_pow₀ ?_
    have := abs_nonneg (D j); linarith
  have hGP_nn : 0 ≤ G * P := mul_nonneg hG_nn (le_trans zero_le_one hP_ge)
  -- Step 1: push the norm inside the `t`-integral, then split `Ioi 0` at `t = 1`.
  have h_main : |∫ t in Ioi (0:ℝ), ∏ j : Fin 3, m₁D (ν j) γ t (D j)| ≤ B + (G * P) * Ki := by
    have hint : IntegrableOn (fun t : ℝ => ∏ j : Fin 3, m₁D (ν j) γ t (D j)) (Ioi (0:ℝ)) volume :=
      integrableOn_m₁D_prod ν γ hγ D
    have h1 : |∫ t in Ioi (0:ℝ), ∏ j : Fin 3, m₁D (ν j) γ t (D j)| ≤
        ∫ t in Ioi (0:ℝ), |∏ j : Fin 3, m₁D (ν j) γ t (D j)| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0:ℝ)))
          (fun t : ℝ => ∏ j : Fin 3, m₁D (ν j) γ t (D j))
    have h_abs_int : IntegrableOn (fun t : ℝ => |∏ j : Fin 3, m₁D (ν j) γ t (D j)|)
        (Ioi (0:ℝ)) volume := by
      change Integrable (fun t : ℝ => |∏ j : Fin 3, m₁D (ν j) γ t (D j)|)
        (volume.restrict (Ioi (0:ℝ)))
      simpa only [Real.norm_eq_abs] using hint.norm
    have hsplit : ∫ t in Ioi (0:ℝ), |∏ j : Fin 3, m₁D (ν j) γ t (D j)| =
        (∫ t in Ioc (0:ℝ) 1, |∏ j : Fin 3, m₁D (ν j) γ t (D j)|) +
          ∫ t in Ioi (1:ℝ), |∏ j : Fin 3, m₁D (ν j) γ t (D j)| := by
      rw [show Ioi (0:ℝ) = Ioc (0:ℝ) 1 ∪ Ioi (1:ℝ) from
        (Ioc_union_Ioi_eq_Ioi (le_of_lt (by norm_num : (0:ℝ) < 1))).symm]
      refine setIntegral_union (Set.disjoint_left.mpr fun x hx1 hx2 => ?_) measurableSet_Ioi
        (IntegrableOn.mono_set h_abs_int Set.Ioc_subset_Ioi_self)
        (IntegrableOn.mono_set h_abs_int (Set.Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1)))
      exact absurd (Set.mem_Ioi.mp hx2) (not_lt.mpr (Set.mem_Ioc.mp hx1).2)
    have h3int : IntegrableOn (fun t : ℝ => (G * P) * t⁻¹ ^ 3) (Ioi (1:ℝ)) volume := by
      refine (Integrable.const_mul (integrableOn_Ioi_rpow_of_lt
        (by norm_num : (-(3:ℝ)) < -1) (by norm_num : (0:ℝ) < 1)) (G * P)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := by linarith [Set.mem_Ioi.mp ht]
      rw [inv_pow, ← Real.rpow_natCast t 3, ← Real.rpow_neg ht0.le]
      norm_num
    have hA : (∫ t in Ioc (0:ℝ) 1, |∏ j : Fin 3, m₁D (ν j) γ t (D j)|) ≤ B := by
      refine (integral_mono_ae (f := fun t : ℝ => |∏ j : Fin 3, m₁D (ν j) γ t (D j)|)
        (g := fun _ : ℝ => B)
        (IntegrableOn.mono_set h_abs_int Set.Ioc_subset_Ioi_self)
        (integrableOn_const (C := B)
          (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hle := m₁D_prod_abs_le ν γ hγ D t
        rw [if_pos ht.2, ← hB] at hle
        exact hle
      · rw [setIntegral_const]
        change (volume (Ioc (0:ℝ) 1)).toReal • B = B
        rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1)]
        simp
    have hB2 : (∫ t in Ioi (1:ℝ), |∏ j : Fin 3, m₁D (ν j) γ t (D j)|) ≤ (G * P) * Ki := by
      refine (integral_mono_ae (f := fun t : ℝ => |∏ j : Fin 3, m₁D (ν j) γ t (D j)|)
        (g := fun t : ℝ => (G * P) * t⁻¹ ^ 3)
        (IntegrableOn.mono_set h_abs_int (Set.Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1)))
        h3int ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hle := m₁D_prod_abs_le ν γ hγ D t
        rw [if_neg (not_le.mpr (Set.mem_Ioi.mp ht))] at hle
        refine hle.trans ?_
        have hPG : (∏ j : Fin 3, ((1 + |D j|) ^ (ν j) *
            ∫ z : ℝ, (1 + |z|) ^ (ν j) * Real.exp (-z ^ 2))) = P * G := by
          rw [Finset.prod_mul_distrib, ← hP, ← hG]
        rw [hPG]
        exact le_of_eq (by ring)
      · rw [integral_const_mul, ← hKi]
    exact (h1.trans hsplit.le).trans (add_le_add hA hB2)
  -- Step 2: reassemble.
  calc |coulombMomentν ν γ D|
      = |(2 / Real.sqrt π) * ∫ t in Ioi (0:ℝ), ∏ j : Fin 3, m₁D (ν j) γ t (D j)| := by
        rw [coulombMomentν_eq_integral_m₁D ν γ hγ D]
    _ = (2 / Real.sqrt π) * |∫ t in Ioi (0:ℝ), ∏ j : Fin 3, m₁D (ν j) γ t (D j)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 / Real.sqrt π)]
    _ ≤ (2 / Real.sqrt π) * (B + (G * P) * Ki) :=
        mul_le_mul_of_nonneg_left h_main (by positivity)
    _ ≤ (2 / Real.sqrt π) * (B * P + (G * P) * Ki) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
        exact le_mul_of_one_le_right hB_nn hP_ge
    _ = coulombMomentνGrowth ν γ * P := by
        rw [coulombMomentνGrowth, hB, hG, hKi, hP]
        ring_nf
    _ = coulombMomentνGrowth ν γ * ∏ j : Fin 3, (1 + |D j|) ^ (ν j) := by rw [hP]

/-- Measurability of the one-electron Coulomb moment in its center, from its defining integral
(an integral in the first variable of a jointly measurable integrand). -/
private lemma measurable_coulombMomentν (ν : Fin 3 → ℕ) (γ : ℝ) :
    Measurable fun D : ℝ³ => coulombMomentν ν γ D := by
  have hcoul : Measurable fun p : ℝ³ × ℝ³ => coulomb p.1 p.2 := by
    unfold coulomb
    fun_prop
  have h : StronglyMeasurable fun p : ℝ³ × ℝ³ =>
      (∏ i, p.1 i ^ ν i) * Real.exp (-γ * ∑ i, (p.1 i) ^ 2) * coulomb p.1 p.2 := by
    rw [stronglyMeasurable_iff_measurable]
    fun_prop
  have h2 := h.integral_prod_left' (μ := (volume : Measure ℝ³))
  simpa only [coulombMomentν] using h2.measurable

/-- The center-derivative of the one-electron Coulomb moment as a `t`-integral, from
`hasDerivAt_integral_m₁D_prod` under the `m₁D` representation. -/
private lemma hasDerivAt_coulombMomentν (ν : Fin 3 → ℕ) (γ : ℝ) (hγ : 0 < γ) (i : Fin 3)
    (D : ℝ³) :
    HasDerivAt (fun z => coulombMomentν ν γ (Function.update D i z))
      ((2 / Real.sqrt π) * ∫ t in Ioi (0:ℝ),
        (2 * t ^ 2 * (m₁D (ν i + 1) γ t (D i) - (D i) * m₁D (ν i) γ t (D i))) *
          ∏ j ∈ Finset.univ.erase i, m₁D (ν j) γ t (D j)) (D i) := by
  have hfun : (fun z => coulombMomentν ν γ (Function.update D i z)) =
      fun z => (2 / Real.sqrt π) * ∫ t in Ioi (0:ℝ),
        ∏ j : Fin 3, m₁D (ν j) γ t ((Function.update D i z) j) :=
    funext fun z => coulombMomentν_eq_integral_m₁D ν γ hγ (Function.update D i z)
  rw [hfun]
  exact (hasDerivAt_integral_m₁D_prod ν γ hγ i D).2.const_mul _

/-- Reverse transfer recurrence: solving `coulombMomentν_succ` for the center-derivative,
  `∂_{Dᵢ}coulombMomentν ν γ D = νᵢ·coulombMomentν(ν-eᵢ) γ D - 2γ·coulombMomentν(ν+eᵢ) γ D`. -/
private lemma deriv_coulombMomentν_update_eq (ν : Fin 3 → ℕ) (γ : ℝ) (hγ : 0 < γ) (i : Fin 3)
    (D : ℝ³) :
    deriv (fun z => coulombMomentν ν γ (Function.update D i z)) (D i) =
      (ν i : ℝ) * coulombMomentν (Function.update ν i (ν i - 1)) γ D
        - 2 * γ * coulombMomentν (Function.update ν i (ν i + 1)) γ D := by
  have h := coulombMomentν_succ ν γ hγ i D
  have h2γ : (2 * γ) ≠ 0 := by positivity
  field_simp [h2γ] at h
  linarith

/-- Polynomial growth of the center-derivative of the one-electron Coulomb moment, obtained from
the reverse recurrence and the growth bound on `coulombMomentν` itself. -/
private lemma deriv_coulombMomentν_abs_le (ν : Fin 3 → ℕ) (γ : ℝ) (hγ : 0 < γ) (i : Fin 3)
    (D : ℝ³) :
    |deriv (fun z => coulombMomentν ν γ (Function.update D i z)) (D i)| ≤
      ((ν i : ℝ) * coulombMomentνGrowth (Function.update ν i (ν i - 1)) γ
        + 2 * γ * coulombMomentνGrowth (Function.update ν i (ν i + 1)) γ) *
      ∏ j : Fin 3, (1 + |D j|) ^ (ν j + 1) := by
  have h1 := coulombMomentν_abs_le (Function.update ν i (ν i - 1)) γ hγ D
  have h2 := coulombMomentν_abs_le (Function.update ν i (ν i + 1)) γ hγ D
  have h1nn := coulombMomentνGrowth_nonneg (Function.update ν i (ν i - 1)) γ
  have h2nn := coulombMomentνGrowth_nonneg (Function.update ν i (ν i + 1)) γ
  have hpow : ∀ j : Fin 3, (1 + |D j|) ^ ((Function.update ν i (ν i - 1)) j) ≤
      (1 + |D j|) ^ (ν j + 1) := by
    intro j
    refine pow_le_pow_right₀ (by linarith [abs_nonneg (D j)]) ?_
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hj]; omega
  have hpow2 : ∀ j : Fin 3, (1 + |D j|) ^ ((Function.update ν i (ν i + 1)) j) ≤
      (1 + |D j|) ^ (ν j + 1) := by
    intro j
    refine pow_le_pow_right₀ (by linarith [abs_nonneg (D j)]) ?_
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]
    · rw [Function.update_of_ne hj]; omega
  rw [deriv_coulombMomentν_update_eq ν γ hγ i D]
  have habs : |(ν i : ℝ) * coulombMomentν (Function.update ν i (ν i - 1)) γ D -
        2 * γ * coulombMomentν (Function.update ν i (ν i + 1)) γ D| ≤
      (ν i : ℝ) * |coulombMomentν (Function.update ν i (ν i - 1)) γ D| +
        2 * γ * |coulombMomentν (Function.update ν i (ν i + 1)) γ D| := by
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (show (0:ℝ) ≤ (ν i : ℝ) from Nat.cast_nonneg _),
      abs_of_nonneg (show (0:ℝ) ≤ 2 * γ from by positivity)]
  refine habs.trans ?_
  rw [show ((ν i : ℝ) * coulombMomentνGrowth (Function.update ν i (ν i - 1)) γ +
        2 * γ * coulombMomentνGrowth (Function.update ν i (ν i + 1)) γ) *
        ∏ j : Fin 3, (1 + |D j|) ^ (ν j + 1) =
      (ν i : ℝ) * (coulombMomentνGrowth (Function.update ν i (ν i - 1)) γ *
          ∏ j : Fin 3, (1 + |D j|) ^ (ν j + 1)) +
        2 * γ * (coulombMomentνGrowth (Function.update ν i (ν i + 1)) γ *
          ∏ j : Fin 3, (1 + |D j|) ^ (ν j + 1)) from by ring]
  refine add_le_add ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun j _ => by positivity) fun j _ => hpow j) h1nn)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℝ) ≤ 2 * γ)
    exact h2.trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun j _ => by positivity) fun j _ => hpow2 j) h2nn)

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
            * deriv (fun x => eriMomentν ν μ p q (Function.update W i x)) (W i) := by sorry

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

/-- Coulomb translation invariance: `coulomb (x - a) (y - a) = coulomb x y`. -/
private lemma coulomb_sub_sub (a x y : ℝ³) : coulomb (x - a) (y - a) = coulomb x y := by
  show 1 / Real.sqrt (∑ i, ((x - a) i - (y - a) i) ^ 2) =
    1 / Real.sqrt (∑ i, (x i - y i) ^ 2)
  refine congr_arg (fun t => 1 / Real.sqrt t) ?_
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Pi.sub_apply]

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
    (hF.integral_prod_left).const_mul _
  have hcoul_meas : Measurable fun r : ℝ³ => coulomb r D :=
    measurable_const.div (Real.continuous_sqrt.comp (by fun_prop)).measurable
  refine hG_int.mono' ((by fun_prop : Measurable fun r : ℝ³ => (∏ i : Fin 3, r i ^ ν i) *
    Real.exp (-γ * ∑ i, (r i) ^ 2)).mul hcoul_meas |>.aestronglyMeasurable) ?_
  filter_upwards [coulomb_eq_integral_ae D] with r hr
  rw [Real.norm_eq_abs]
  have hcoul_nn : (0:ℝ) ≤ coulomb r D := by
    show (0:ℝ) ≤ 1 / Real.sqrt _; positivity
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hcoul_nn,
    Finset.abs_prod]
  have hp : (∏ i : Fin 3, |(r i) ^ ν i|) = ∏ i : Fin 3, |r i| ^ ν i :=
    Finset.prod_congr rfl (fun i _ => abs_pow (r i) (ν i))
  rw [hp, hr]
  refine le_of_eq ?_
  calc (∏ i : Fin 3, |r i| ^ ν i) * Real.exp (-γ * ∑ i, (r i) ^ 2) *
          ((2 / Real.sqrt π) *
            ∫ t in Ioi (0:ℝ), Real.exp (-(∑ i, (r i - D i) ^ 2) * t ^ 2))
      = (2 / Real.sqrt π) * ((∏ i : Fin 3, |r i| ^ ν i) *
          Real.exp (-γ * ∑ i, (r i) ^ 2) *
            ∫ t in Ioi (0:ℝ), Real.exp (-(∑ i, (r i - D i) ^ 2) * t ^ 2)) := by ring
    _ = (2 / Real.sqrt π) * ∫ t : ℝ, F (r, t) := by
        congr 1
        rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
        simp only [hF_def, Function.uncurry_apply_pair]
        by_cases ht : t ∈ Ioi (0:ℝ) <;> simp [Set.indicator, ht]

/-- Closed form of the nuclear-attraction integral for two primitive GTOs of general angular
momentum. The Gaussian product theorem localizes the product to the center `P =
gaussianProductCenter α β R₁ R₂`; translating `r ↦ r + P` and binomial-expanding the surviving
polynomial leaves a finite sum of Coulomb moments `coulombMomentν` at the shifted nucleus
`D = C - P`, with prefactor `K = exp(-αβ/(α+β)·‖R₁-R₂‖²)`. At `l = m = 0` the sum collapses to the
single base moment and this reproduces `nuclearAttraction_primitiveGTO_s`. -/
theorem nuclearAttraction_primitiveGTO (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (R₁ R₂ C : ℝ³) (l m : Fin 3 → ℕ) :
    let P : ℝ³ := gaussianProductCenter α β R₁ R₂
    let γ : ℝ := α + β
    nuclearAttraction C (primitiveGTO α R₁ l) (primitiveGTO β R₂ m) =
      Real.exp (-(α * β) / γ * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) *
        (∑ a ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (l i + 1)),
          ∑ b ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (m i + 1)),
            (∏ i : Fin 3,
              ((l i).choose (a i) : ℝ) * ((m i).choose (b i) : ℝ) *
                (P i - R₁ i) ^ (l i - a i) * (P i - R₂ i) ^ (m i - b i)) *
              coulombMomentν (fun i : Fin 3 => a i + b i) γ (C - P)) := by
  intro P γ
  have hγ_val : γ = α + β := rfl
  have hP_val : P = fun i => (α * R₁ i + β * R₂ i) / (α + β) := rfl
  have hγpos : 0 < γ := by rw [hγ_val]; linarith
  set K := Real.exp (-(α * β) / γ * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) with hK
  -- Completing the square, coordinatewise.
  have hsq : ∀ x a b : ℝ, -α * (x - a) ^ 2 + -β * (x - b) ^ 2 =
      -(α * β) / (α + β) * (a - b) ^ 2 +
        -(α + β) * (x - (α * a + β * b) / (α + β)) ^ 2 := by
    intro x a b; field_simp [show α + β ≠ 0 from by linarith]; ring
  -- The Gaussian product identity for the exponential parts (mirror of the s-type `h_prod`).
  have h_exp (r : ℝ³) : Real.exp (-α * ∑ i : Fin 3, (r i - R₁ i) ^ 2) *
        Real.exp (-β * ∑ i : Fin 3, (r i - R₂ i) ^ 2) =
      K * Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2) := by
    rw [hK, ← Real.exp_add, ← Real.exp_add]
    congr 1
    calc -α * ∑ i : Fin 3, (r i - R₁ i) ^ 2 + -β * ∑ i : Fin 3, (r i - R₂ i) ^ 2
        = ∑ i : Fin 3, (-α * (r i - R₁ i) ^ 2 + -β * (r i - R₂ i) ^ 2) := by
          simp [Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ i : Fin 3, (-(α * β) / (α + β) * (R₁ i - R₂ i) ^ 2 +
            -(α + β) * (r i - P i) ^ 2) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hi : P i = (α * R₁ i + β * R₂ i) / (α + β) := by rw [hP_val]
          rw [hi]
          exact hsq (r i) (R₁ i) (R₂ i)
      _ = (-(α * β) / (α + β) * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) +
            (-(α + β) * ∑ i : Fin 3, (r i - P i) ^ 2) := by
          simp [Finset.mul_sum, Finset.sum_add_distrib]
      _ = -(α * β) / γ * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2 +
            -γ * ∑ i : Fin 3, (r i - P i) ^ 2 := by rw [hγ_val]
  -- The full product identity for the two GTOs.
  have h_prod (r : ℝ³) : primitiveGTO α R₁ l r * primitiveGTO β R₂ m r =
      (∏ i : Fin 3, (r i - R₁ i) ^ l i * (r i - R₂ i) ^ m i) *
        (K * Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2)) := by
    have h1 : primitiveGTO α R₁ l r * primitiveGTO β R₂ m r =
        ((∏ i : Fin 3, (r i - R₁ i) ^ l i) * (∏ i : Fin 3, (r i - R₂ i) ^ m i)) *
          (Real.exp (-α * ∑ i : Fin 3, (r i - R₁ i) ^ 2) *
            Real.exp (-β * ∑ i : Fin 3, (r i - R₂ i) ^ 2)) := by
      simp only [primitiveGTO]
      ring
    rw [h1, ← Finset.prod_mul_distrib, h_exp r]
  -- Per-term identity: each expanded monomial prefactor splits into a scalar coefficient
  -- times the pure moment `∏ rᵢ^(aᵢ+bᵢ)`.
  have hterm : ∀ (a b : Fin 3 → ℕ) (r : ℝ³),
      ((∏ i : Fin 3, (r i) ^ (a i) * (P i - R₁ i) ^ (l i - a i) * ((l i).choose (a i) : ℝ) *
            ((r i) ^ (b i) * (P i - R₂ i) ^ (m i - b i) * ((m i).choose (b i) : ℝ))) *
          Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) * coulomb r (C - P) =
      (∏ i : Fin 3, ((l i).choose (a i) : ℝ) * ((m i).choose (b i) : ℝ) *
          (P i - R₁ i) ^ (l i - a i) * (P i - R₂ i) ^ (m i - b i)) *
        ((∏ i : Fin 3, (r i) ^ (a i + b i)) * Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2) *
          coulomb r (C - P)) := by
    intro a b r
    have hper : ∀ i : Fin 3, (r i) ^ (a i) * (P i - R₁ i) ^ (l i - a i) *
        ((l i).choose (a i) : ℝ) *
          ((r i) ^ (b i) * (P i - R₂ i) ^ (m i - b i) * ((m i).choose (b i) : ℝ)) =
        (((l i).choose (a i) : ℝ) * ((m i).choose (b i) : ℝ) *
          (P i - R₁ i) ^ (l i - a i) * (P i - R₂ i) ^ (m i - b i)) * (r i) ^ (a i + b i) := by
      intro i
      rw [pow_add]
      ring
    rw [Finset.prod_congr rfl (fun i _ => hper i), Finset.prod_mul_distrib]
    ring
  -- Integrability of each expanded summand (for `integral_finsetSum`).
  have hint : ∀ a b : Fin 3 → ℕ, Integrable (fun r : ℝ³ =>
      ((∏ i : Fin 3, (r i) ^ (a i) * (P i - R₁ i) ^ (l i - a i) * ((l i).choose (a i) : ℝ) *
            ((r i) ^ (b i) * (P i - R₂ i) ^ (m i - b i) * ((m i).choose (b i) : ℝ))) *
          Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) * coulomb r (C - P)) volume := by
    intro a b
    rw [show (fun r : ℝ³ => ((∏ i : Fin 3, (r i) ^ (a i) * (P i - R₁ i) ^ (l i - a i) *
          ((l i).choose (a i) : ℝ) *
            ((r i) ^ (b i) * (P i - R₂ i) ^ (m i - b i) * ((m i).choose (b i) : ℝ))) *
          Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) * coulomb r (C - P)) =
      fun r : ℝ³ => (∏ i : Fin 3, ((l i).choose (a i) : ℝ) * ((m i).choose (b i) : ℝ) *
          (P i - R₁ i) ^ (l i - a i) * (P i - R₂ i) ^ (m i - b i)) *
        ((∏ i : Fin 3, (r i) ^ (a i + b i)) * Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2) *
          coulomb r (C - P)) from funext (fun r => hterm a b r)]
    exact (integrable_poly_gauss_coulomb (fun i => a i + b i) γ hγpos (C - P)).const_mul _
  -- Each expanded summand integrates to the coefficient times a Coulomb moment.
  have hint_eq : ∀ a b : Fin 3 → ℕ,
      (∫ r : ℝ³, ((∏ i : Fin 3, (r i) ^ (a i) * (P i - R₁ i) ^ (l i - a i) *
            ((l i).choose (a i) : ℝ) *
              ((r i) ^ (b i) * (P i - R₂ i) ^ (m i - b i) * ((m i).choose (b i) : ℝ))) *
          Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) * coulomb r (C - P)) =
      (∏ i : Fin 3, ((l i).choose (a i) : ℝ) * ((m i).choose (b i) : ℝ) *
          (P i - R₁ i) ^ (l i - a i) * (P i - R₂ i) ^ (m i - b i)) *
        coulombMomentν (fun i : Fin 3 => a i + b i) γ (C - P) := by
    intro a b
    rw [show (∫ r : ℝ³, ((∏ i : Fin 3, (r i) ^ (a i) * (P i - R₁ i) ^ (l i - a i) *
          ((l i).choose (a i) : ℝ) *
            ((r i) ^ (b i) * (P i - R₂ i) ^ (m i - b i) * ((m i).choose (b i) : ℝ))) *
          Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) * coulomb r (C - P)) =
      (∫ r : ℝ³, (∏ i : Fin 3, ((l i).choose (a i) : ℝ) * ((m i).choose (b i) : ℝ) *
          (P i - R₁ i) ^ (l i - a i) * (P i - R₂ i) ^ (m i - b i)) *
        ((∏ i : Fin 3, (r i) ^ (a i + b i)) * Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2) *
          coulomb r (C - P))) from
      integral_congr_ae (Filter.Eventually.of_forall (fun r => hterm a b r))]
    rw [integral_const_mul]
    rfl
  -- Binomial expansion of the translated polynomial prefactor.
  have hexpand : ∀ x : ℝ³,
      (∏ i : Fin 3, (x i + (P i - R₁ i)) ^ l i * (x i + (P i - R₂ i)) ^ m i) =
      ∑ a ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (l i + 1)),
        ∑ b ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (m i + 1)),
          ∏ i : Fin 3, ((x i) ^ (a i) * (P i - R₁ i) ^ (l i - a i) * ((l i).choose (a i) : ℝ) *
            ((x i) ^ (b i) * (P i - R₂ i) ^ (m i - b i) * ((m i).choose (b i) : ℝ))) := by
    intro x
    calc ∏ i : Fin 3, (x i + (P i - R₁ i)) ^ l i * (x i + (P i - R₂ i)) ^ m i
        = ∏ i : Fin 3, ((∑ a ∈ Finset.range (l i + 1),
              (x i) ^ a * (P i - R₁ i) ^ (l i - a) * ((l i).choose a : ℝ)) *
            (∑ b ∈ Finset.range (m i + 1),
              (x i) ^ b * (P i - R₂ i) ^ (m i - b) * ((m i).choose b : ℝ))) := by
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [add_pow, add_pow]
      _ = ∏ i : Fin 3, ∑ a ∈ Finset.range (l i + 1), ∑ b ∈ Finset.range (m i + 1),
            ((x i) ^ a * (P i - R₁ i) ^ (l i - a) * ((l i).choose a : ℝ) *
              ((x i) ^ b * (P i - R₂ i) ^ (m i - b) * ((m i).choose b : ℝ))) := by
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [Finset.sum_mul_sum]
      _ = ∑ a ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (l i + 1)),
            ∏ i : Fin 3, ∑ b ∈ Finset.range (m i + 1),
              ((x i) ^ (a i) * (P i - R₁ i) ^ (l i - a i) * ((l i).choose (a i) : ℝ) *
                ((x i) ^ b * (P i - R₂ i) ^ (m i - b) * ((m i).choose b : ℝ))) :=
          Finset.prod_univ_sum _ _
      _ = ∑ a ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (l i + 1)),
            ∑ b ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (m i + 1)),
              ∏ i : Fin 3, ((x i) ^ (a i) * (P i - R₁ i) ^ (l i - a i) *
                ((l i).choose (a i) : ℝ) *
                  ((x i) ^ (b i) * (P i - R₂ i) ^ (m i - b i) * ((m i).choose (b i) : ℝ))) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          exact Finset.prod_univ_sum _ _
  unfold nuclearAttraction
  calc (∫ r : ℝ³, primitiveGTO α R₁ l r * coulomb r C * primitiveGTO β R₂ m r)
      = (∫ r : ℝ³, (primitiveGTO α R₁ l r * primitiveGTO β R₂ m r) * coulomb r C) :=
        integral_congr_ae (Filter.Eventually.of_forall (fun r => by ring))
    _ = K * (∫ r : ℝ³, ((∏ i : Fin 3, (r i - R₁ i) ^ l i * (r i - R₂ i) ^ m i) *
          Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2)) * coulomb r C) := by
        rw [show (∫ r : ℝ³, (primitiveGTO α R₁ l r * primitiveGTO β R₂ m r) * coulomb r C) =
            (∫ r : ℝ³, K * (((∏ i : Fin 3, (r i - R₁ i) ^ l i * (r i - R₂ i) ^ m i) *
              Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2)) * coulomb r C)) from
          integral_congr_ae (Filter.Eventually.of_forall (fun r => by simp only [h_prod r]; ring)),
          integral_const_mul]
    -- Translate `r ↦ r - P`, moving the Gaussian to the origin and the nucleus to `C - P`.
    _ = K * (∫ r : ℝ³, ((∏ i : Fin 3, (r i + (P i - R₁ i)) ^ l i *
          (r i + (P i - R₂ i)) ^ m i) *
          Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) * coulomb r (C - P)) := by
        congr 1
        have h_trans := integral_sub_right_eq_self (μ := (volume : Measure ℝ³))
          (fun x : ℝ³ => ((∏ i : Fin 3, (x i + (P i - R₁ i)) ^ l i *
              (x i + (P i - R₂ i)) ^ m i) *
            Real.exp (-γ * ∑ i : Fin 3, (x i) ^ 2)) * coulomb x (C - P)) P
        rw [← h_trans]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun r => ?_))
        have e1 : ∀ i : Fin 3, r i - P i + (P i - R₁ i) = r i - R₁ i := fun i => by ring
        have e2 : ∀ i : Fin 3, r i - P i + (P i - R₂ i) = r i - R₂ i := fun i => by ring
        simp only [Pi.sub_apply, e1, e2, coulomb_sub_sub P r C]
    -- Binomial-expand the polynomial, swap the finite sums with the integral, evaluate.
    _ = K * ∑ a ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (l i + 1)),
          ∑ b ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (m i + 1)),
            (∏ i : Fin 3, ((l i).choose (a i) : ℝ) * ((m i).choose (b i) : ℝ) *
              (P i - R₁ i) ^ (l i - a i) * (P i - R₂ i) ^ (m i - b i)) *
              coulombMomentν (fun i : Fin 3 => a i + b i) γ (C - P) := by
        congr 1
        rw [show (∫ r : ℝ³, ((∏ i : Fin 3, (r i + (P i - R₁ i)) ^ l i *
              (r i + (P i - R₂ i)) ^ m i) *
            Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) * coulomb r (C - P)) =
            (∫ r : ℝ³, ∑ a ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (l i + 1)),
              ∑ b ∈ Fintype.piFinset (fun i : Fin 3 => Finset.range (m i + 1)),
                ((∏ i : Fin 3, (r i) ^ (a i) * (P i - R₁ i) ^ (l i - a i) *
                    ((l i).choose (a i) : ℝ) *
                      ((r i) ^ (b i) * (P i - R₂ i) ^ (m i - b i) * ((m i).choose (b i) : ℝ))) *
                  Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) * coulomb r (C - P)) from
          integral_congr_ae (Filter.Eventually.of_forall (fun r => by
            simp only [hexpand r, Finset.sum_mul]))]
        rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hint a b))]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [integral_finsetSum _ (fun b _ => hint a b)]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        exact hint_eq a b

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
  sorry

end GTO
