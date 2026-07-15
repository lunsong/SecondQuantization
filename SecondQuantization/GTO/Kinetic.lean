import SecondQuantization.GTO.Overlap

/-!
# Kinetic-energy integrals of Gaussian orbitals

This file proves the kinetic-energy integral `½ ∫ ∇φ · ∇ψ` in closed form for s-type and
general-angular-momentum primitive GTOs, together with the derivative lemmas on which they rest.

1. **Derivative of s-type GTOs.** `fderiv_primitiveGTO_s` and `deriv_coord_primitiveGTO_s` give
   the Fréchet and coordinate derivatives of an s-type primitive GTO.

2. **3D Gaussian integral lemmas.** Helper integrals for `exp(-γ·|r|²)` and `rᵢ²·exp(-γ·|r|²)`.

3. **s-type kinetic-energy integral.** `kinetic_primitiveGTO_s_same_center` and
   `kinetic_primitiveGTO_s_diff_center` give the closed forms of `½ ∫ ∇φ · ∇ψ`.

4. **General angular-momentum kinetic-energy integral.** `kinetic_primitiveGTO` expands the
   coordinate derivatives via `fderiv_primitiveGTO` and pulls the overlap-type integrals through
   by bilinearity.

The Gaussian moment integrals (`gaussianMoment`, `integral_gaussian_moment_1d`) and the
general-angular-momentum overlap theorems (`overlap_primitiveGTO_same_center`,
`overlap_primitiveGTO_diff_center`, `overlap_primitiveGTO`) live in `Overlap.lean`. The
nuclear-attraction and electron-repulsion integrals (which reduce to the Boys function) live in
`Coulomb.lean`.
-/

namespace GTO

open Real MeasureTheory

/-! ## First derivative of s-type GTOs -/

open ContinuousLinearMap

local notation "π[" i "]" => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

/-- Application of a sum of scaled projections to `Pi.single i 1`. -/
lemma proj_sum_apply_single (a : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j : Fin 3, a j • π[j]) (Pi.single i (1 : ℝ)) = a i := by
  simp [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Pi.single_apply]

/-- The Fréchet derivative of `primitiveGTO_s α R` at `r`. -/
lemma fderiv_primitiveGTO_s (α : ℝ) (R r : ℝ³) :
    fderiv ℝ (primitiveGTO_s α R) r =
      (primitiveGTO_s α R r) • (∑ i : Fin 3, ((-2 * α) * (r i - R i)) • π[i]) := by
  have h_sq (i : Fin 3) : fderiv ℝ (fun (r' : ℝ³) => (r' i - R i) ^ 2) r =
      (2 * (r i - R i)) • π[i] := by
    have h := (π[i]).hasFDerivAt (x := r)
    have h_sq := ((h.sub_const (R i)).pow 2).fderiv
    simpa [pow_one] using h_sq
  have h_sq_diff (i : Fin 3) : DifferentiableAt ℝ (fun (r' : ℝ³) => (r' i - R i) ^ 2) r := by
    have h := (π[i]).hasFDerivAt (x := r)
    exact ((h.sub_const (R i)).pow 2).differentiableAt
  have hsum : fderiv ℝ (fun (r' : ℝ³) => ∑ i : Fin 3, (r' i - R i) ^ 2) r =
      ∑ i : Fin 3, (2 * (r i - R i)) • π[i] := by
    have := fderiv_sum (fun (i : Fin 3) (_hi : i ∈ (Finset.univ : Finset (Fin 3))) => h_sq_diff i)
    -- this : fderiv ℝ (∑ i ∈ Finset.univ, (fun r' => (r' i - R i) ^ 2)) r =
    --   ∑ i ∈ Finset.univ, fderiv ℝ (fun r' => (r' i - R i) ^ 2) r
    simpa [Finset.sum_apply, h_sq] using this
  have hsum_diff : DifferentiableAt ℝ (fun (r' : ℝ³) => ∑ i : Fin 3, (r' i - R i) ^ 2) r := by
    simpa [Finset.sum_apply] using
      DifferentiableAt.sum (fun (i : Fin 3) (_hi : i ∈ (Finset.univ : Finset (Fin 3))) => h_sq_diff i)
  have hg_diff : DifferentiableAt ℝ (fun r' : ℝ³ => -α * ∑ i : Fin 3, (r' i - R i) ^ 2) r :=
    hsum_diff.const_mul (-α)
  unfold primitiveGTO_s primitiveGTO
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
  rw [fderiv_exp hg_diff]
  congr 1
  rw [fderiv_const_mul hsum_diff (-α), hsum]
  simp [smul_smul, Finset.smul_sum, mul_comm, mul_left_comm, mul_assoc]

/-- The directional derivative of `primitiveGTO_s α R` along coordinate `i`. -/
lemma deriv_coord_primitiveGTO_s (α : ℝ) (R : ℝ³) (i : Fin 3) (r : ℝ³) :
    (fderiv ℝ (primitiveGTO_s α R) r) (Pi.single i (1 : ℝ)) =
      (-2 * α) * (r i - R i) * (primitiveGTO_s α R r) := by
  rw [fderiv_primitiveGTO_s α R r]
  calc
    ((primitiveGTO_s α R r) • (∑ j : Fin 3, ((-2 * α) * (r j - R j)) • π[j]))
        (Pi.single i (1 : ℝ))
    = (primitiveGTO_s α R r) * ((∑ j : Fin 3, ((-2 * α) * (r j - R j)) • π[j])
        (Pi.single i (1 : ℝ))) := by simp [ContinuousLinearMap.smul_apply, smul_eq_mul]
    _ = (primitiveGTO_s α R r) * ((-2 * α) * (r i - R i)) := by rw [proj_sum_apply_single]
    _ = (-2 * α) * (r i - R i) * (primitiveGTO_s α R r) := by ring

/-! ## 3D Gaussian integral lemmas -/

/-- The 3D Gaussian integral ∫ exp(-γ·|r|²) dr = (√(π/γ))³, for γ > 0. -/
lemma integral_exp_neg_mul_sq_sum_3d (γ : ℝ) (hγ : 0 < γ) :
    (∫ r : ℝ³, Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) = (Real.sqrt (π / γ)) ^ 3 := by
  calc
    (∫ r : ℝ³, Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2))
    _ = (∫ r : ℝ³, ∏ i : Fin 3, Real.exp (-γ * (r i) ^ 2)) := by
      refine integral_congr_ae ?_
      filter_upwards with r
      rw [Finset.mul_sum, ← Real.exp_sum]
    _ = (∫ x : ℝ, Real.exp (-γ * x ^ 2)) ^ 3 := by
      rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => Real.exp (-γ * x ^ 2))]
      simp [Fintype.card_fin]
    _ = (Real.sqrt (π / γ)) ^ 3 := by rw [integral_gaussian]

/-- ∫ r_i²·exp(-γ·Σ_j r_j²) dr = (∫ x²·exp(-γx²) dx)·(∫ exp(-γx²) dx)². -/
lemma integral_coord_sq_exp_neg_mul_sq_sum_3d (γ : ℝ) (hγ : 0 < γ) (i : Fin 3) :
    (∫ r : ℝ³, (r i) ^ 2 * Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2)) =
      (∫ x : ℝ, x ^ 2 * Real.exp (-γ * x ^ 2)) *
        ((∫ x : ℝ, Real.exp (-γ * x ^ 2)) ^ 2) := by
  -- Convert ∑ j, r_j² = r₀²+r₁²+r₂² and expand
  have h_exp_sum (r : ℝ³) : Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2) =
      Real.exp (-γ * (r 0) ^ 2) * Real.exp (-γ * (r 1) ^ 2) * Real.exp (-γ * (r 2) ^ 2) := by
    rw [Finset.mul_sum, Fin.sum_univ_three, Real.exp_add, Real.exp_add]
  let g : Fin 3 → ℝ → ℝ := fun j =>
    if j = i then (fun x => x ^ 2 * Real.exp (-γ * x ^ 2))
    else (fun x => Real.exp (-γ * x ^ 2))
  have h_factor (r : ℝ³) : (r i) ^ 2 * Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2) =
      ∏ j : Fin 3, g j (r j) := by
    rw [h_exp_sum r, Fin.prod_univ_three]
    dsimp [g]
    -- Now: (r i)^2 * exp₀*exp₁*exp₂ = g₀(r₀)*g₁(r₁)*g₂(r₂)
    -- Case analysis on i via fin_cases
    fin_cases i <;> {simp; ring}
  calc
    (∫ r : ℝ³, (r i) ^ 2 * Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2))
    _ = (∫ r : ℝ³, ∏ j : Fin 3, g j (r j)) :=
      integral_congr_ae (by filter_upwards with r; rw [h_factor r])
    _ = ∏ j : Fin 3, (∫ x : ℝ, g j x) := integral_fintype_prod_volume_eq_prod g
    _ = ((∫ x : ℝ, g 0 x) * (∫ x : ℝ, g 1 x) * (∫ x : ℝ, g 2 x)) := by rw [Fin.prod_univ_three]
    _ = (∫ x : ℝ, x ^ 2 * Real.exp (-γ * x ^ 2)) *
        ((∫ x : ℝ, Real.exp (-γ * x ^ 2)) ^ 2) := by
      fin_cases i <;> {simp [g]; ring}

/-- Integrability of r_i²·exp(-γ·Σ_j r_j²) on ℝ³ (factors into product of 1D Gaussians). -/
lemma integrable_coord_sq_exp_neg_mul_sq_sum (γ : ℝ) (hγ : 0 < γ) (i : Fin 3) :
    Integrable (fun r : ℝ³ => (r i) ^ 2 * Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2)) volume := by
  let g : Fin 3 → ℝ → ℝ := fun j =>
    if j = i then (fun x => x ^ 2 * Real.exp (-γ * x ^ 2))
    else (fun x => Real.exp (-γ * x ^ 2))
  have h_int_g (j : Fin 3) : Integrable (g j) volume := by
    dsimp [g]; split
    · have hk : (-1 : ℝ) < (2 : ℝ) := by norm_num
      have h := integrable_rpow_mul_exp_neg_mul_sq hγ hk
      simpa [Real.rpow_natCast] using h
    · exact integrable_exp_neg_mul_sq hγ
  have h_factor (r : ℝ³) : (r i) ^ 2 * Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2) =
      ∏ j : Fin 3, g j (r j) := by
    have h_exp_sum : Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2) =
        Real.exp (-γ * (r 0) ^ 2) * Real.exp (-γ * (r 1) ^ 2) * Real.exp (-γ * (r 2) ^ 2) := by
      rw [Fin.sum_univ_three, mul_add, Real.exp_add, mul_add, Real.exp_add]
    rw [h_exp_sum, Fin.prod_univ_three]
    dsimp [g]
    fin_cases i <;> simp <;> ring
  conv =>
    arg 1; intro r
    rw [h_factor]
  exact MeasureTheory.Integrable.fintype_prod h_int_g

/-! ## Kinetic energy integral for s-type GTOs -/

/-- The kinetic energy integral for two same-center s-type primitive GTOs:
  `T = (αβ/(α+β)) · 3 · (√(π/(α+β)))³`.

Equivalently `T = (αβ/(α+β)) · 3 · S` where `S` is the same-center overlap; the factor `3`
counts the three spatial degrees of freedom. Requires `0 < α`, `0 < β`. -/
theorem kinetic_primitiveGTO_s_same_center (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (R : ℝ³) :
    kinetic (primitiveGTO_s α R) (primitiveGTO_s β R) =
      (α * β / (α + β)) * 3 * (Real.sqrt (π / (α + β))) ^ 3 := by
  have hγpos : α + β > 0 := by linarith
  set γ := α + β with hγ
  unfold kinetic
  -- Compute the gradient dot product ∇φ·∇ψ = Σᵢ ∂ᵢφ·∂ᵢψ
  -- ∂ᵢφ = -2α·(rᵢ-Rᵢ)·φ(r),  ∂ᵢψ = -2β·(rᵢ-Rᵢ)·ψ(r)
  -- So ∇φ·∇ψ = 4αβ·|r-R|²·exp(-γ·|r-R|²)
  have h_grad_dot (r : ℝ³) : (∑ i : Fin 3,
      (fderiv ℝ (primitiveGTO_s α R) r (Pi.single i 1)) *
      (fderiv ℝ (primitiveGTO_s β R) r (Pi.single i 1))) =
      4 * α * β * (∑ i : Fin 3, (r i - R i) ^ 2) *
        Real.exp (-γ * ∑ i : Fin 3, (r i - R i) ^ 2) := by
    have h_deriv (a : ℝ) (r' : ℝ³) (i : Fin 3) :
        (fderiv ℝ (primitiveGTO_s a R) r') (Pi.single i (1 : ℝ)) =
        (-2 * a) * (r' i - R i) * Real.exp (-a * ∑ j : Fin 3, (r' j - R j) ^ 2) := by
      rw [deriv_coord_primitiveGTO_s a R i r']
      simp [primitiveGTO_s, primitiveGTO, pow_zero, Finset.prod_const_one, one_mul]
    simp_rw [h_deriv α r, h_deriv β r]
    conv_lhs =>
      conv =>
        arg 2; intro i
        equals 4 * α * β * rexp (- γ * ∑ j, (r j - R j) ^ 2) * (r i - R i) ^ 2 =>
          rw [hγ, neg_add, add_mul, Real.exp_add]
          ring
      rw [← Finset.mul_sum]
    ring
  rw [integral_congr_ae (by filter_upwards with r; rw [h_grad_dot r])]
  -- Pull out constant factor 4αβ
  have h_factor : (fun r : ℝ³ => 4 * α * β * (∑ i : Fin 3, (r i - R i) ^ 2) *
      Real.exp (-γ * ∑ i : Fin 3, (r i - R i) ^ 2)) =
      (fun r : ℝ³ => (4 * α * β) * ((∑ i : Fin 3, (r i - R i) ^ 2) *
        Real.exp (-γ * ∑ i : Fin 3, (r i - R i) ^ 2))) := by
    ext r; ring
  rw [h_factor, integral_const_mul (4 * α * β)]
  -- Translate r ↦ r + R
  have h_trans : (∫ r : ℝ³, (∑ i : Fin 3, (r i - R i) ^ 2) *
      Real.exp (-γ * ∑ i : Fin 3, (r i - R i) ^ 2)) =
      (∫ r : ℝ³, (∑ i : Fin 3, (r i) ^ 2) * Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) := by
    have h := integral_sub_right_eq_self (μ := (volume : Measure ℝ³))
      (fun r : ℝ³ => (∑ i : Fin 3, (r i) ^ 2) * Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) R
    simpa [Pi.sub_apply] using h
  rw [h_trans]
  -- |r|² = Σᵢ rᵢ², split into sum of 3 coordinate integrals
  --rw [show (fun r : ℝ³ => (∑ i : Fin 3, (r i) ^ 2) * Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) =
  --    (fun r : ℝ³ => ∑ i : Fin 3, (r i) ^ 2 * Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2)) by
  --  ext r; ring]
  conv_lhs =>
    arg 2; arg 2
    conv =>
      arg 2; intro x
      rw [Finset.sum_mul]
    rw [integral_finset_sum _ (fun i _ => integrable_coord_sq_exp_neg_mul_sq_sum γ hγpos i)]
  simp_rw [integral_coord_sq_exp_neg_mul_sq_sum_3d γ hγpos]
  simp only [one_div, neg_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  -- Now: (1/2)·4αβ · 3 · (∫ x²·exp(-γx²)) · (∫ exp(-γx²))²
  have hI0 : (∫ x : ℝ, Real.exp (-γ * x ^ 2)) = Real.sqrt (π / γ) := integral_gaussian γ
  have hI2 : (∫ x : ℝ, x ^ 2 * Real.exp (-γ * x ^ 2)) = (Real.sqrt (π / γ)) / (2 * γ) := by
    rw [integral_gaussian_moment_1d 2 γ hγpos]
    simp [gaussianMoment, show (2 : ℕ) % 2 = 0 by decide, show (2 : ℕ) / 2 = 1 by decide]
  conv_lhs at hI0 =>
    arg 2; intro x
    rw [neg_mul]
  conv_lhs at hI2 =>
    arg 2; intro x
    rw [neg_mul]
  rw [hI2, hI0]
  -- = (αβ/(α+β)) · 3 · (√(π/(α+β)))³
  have h_sq_sqrt : (Real.sqrt (π / γ)) ^ 2 = π / γ :=
    Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
  field_simp [hγpos.ne.symm]
  ring


/-- The kinetic energy integral for two different-center s-type primitive GTOs:
  `T = (αβ/(α+β)) · (3 - 2αβ/(α+β) · ‖R₁-R₂‖²) · S(R₁,R₂)`,
where `S(R₁,R₂)` is the corresponding overlap. -/
theorem kinetic_primitiveGTO_s_diff_center (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (R₁ R₂ : ℝ³) :
    kinetic (primitiveGTO_s α R₁) (primitiveGTO_s β R₂) =
      (α * β / (α + β)) *
        (3 - 2 * α * β / (α + β) * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) *
        overlap (primitiveGTO_s α R₁) (primitiveGTO_s β R₂) := by
  have hγpos : α + β > 0 := by linarith
  have hγne0 : α + β ≠ 0 := by linarith
  set γ := α + β with hγ
  set P : ℝ³ := fun i => (α * R₁ i + β * R₂ i) / γ with hP
  set Δ := fun i : Fin 3 => R₁ i - R₂ i with hΔ
  unfold kinetic
  -- directional derivative formula for primitiveGTO_s
  have h_deriv (a : ℝ) (R' : ℝ³) (r' : ℝ³) (i : Fin 3) :
      (fderiv ℝ (primitiveGTO_s a R') r') (Pi.single i (1 : ℝ)) =
      (-2 * a) * (r' i - R' i) * Real.exp (-a * ∑ j : Fin 3, (r' j - R' j) ^ 2) := by
    rw [deriv_coord_primitiveGTO_s a R' i r']
    simp [primitiveGTO_s, primitiveGTO, pow_zero, Finset.prod_const_one, one_mul]
  -- gradient dot product ∇φ·∇ψ for different centers
  have h_grad_dot (r : ℝ³) : (∑ i : Fin 3,
      (fderiv ℝ (primitiveGTO_s α R₁) r (Pi.single i 1)) *
      (fderiv ℝ (primitiveGTO_s β R₂) r (Pi.single i 1))) =
      4 * α * β * (∑ i : Fin 3, (r i - R₁ i) * (r i - R₂ i)) *
        Real.exp (-α * ∑ j : Fin 3, (r j - R₁ j) ^ 2) *
        Real.exp (-β * ∑ j : Fin 3, (r j - R₂ j) ^ 2) := by
    simp_rw [h_deriv α R₁ r, h_deriv β R₂ r]
    set E₁ := Real.exp (-α * ∑ j : Fin 3, (r j - R₁ j) ^ 2) with hE₁
    set E₂ := Real.exp (-β * ∑ j : Fin 3, (r j - R₂ j) ^ 2) with hE₂
    calc
      (∑ i : Fin 3, ((-2 * α) * (r i - R₁ i) * E₁) * ((-2 * β) * (r i - R₂ i) * E₂))
      = (∑ i : Fin 3, (4 * α * β) * ((r i - R₁ i) * (r i - R₂ i)) * E₁ * E₂) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      _ = (∑ i : Fin 3, (4 * α * β * E₁ * E₂) * ((r i - R₁ i) * (r i - R₂ i))) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      _ = (4 * α * β * E₁ * E₂) * (∑ i : Fin 3, (r i - R₁ i) * (r i - R₂ i)) := by
        rw [← Finset.mul_sum]
      _ = 4 * α * β * (∑ i : Fin 3, (r i - R₁ i) * (r i - R₂ i)) * E₁ * E₂ := by ring
  -- 1D completing-the-square identity
  have hsq (x a b : ℝ) : -α * (x - a) ^ 2 + -β * (x - b) ^ 2 =
      -(α * β) / γ * (a - b) ^ 2 + -γ * (x - (α * a + β * b) / γ) ^ 2 := by
    field_simp [hγne0]
    ring
  -- 3D exponential product = prefactor · translated Gaussian
  have h_exp_sum_eq (r : ℝ³) : Real.exp (-α * ∑ i : Fin 3, (r i - R₁ i) ^ 2) *
      Real.exp (-β * ∑ i : Fin 3, (r i - R₂ i) ^ 2) =
      Real.exp (-(α * β) / γ * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) *
      Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    calc
      (-α * ∑ i : Fin 3, (r i - R₁ i) ^ 2) + (-β * ∑ i : Fin 3, (r i - R₂ i) ^ 2) =
        ∑ i : Fin 3, (-α * (r i - R₁ i) ^ 2 + -β * (r i - R₂ i) ^ 2) := by
        simp [Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ i : Fin 3, (-(α * β) / γ * (R₁ i - R₂ i) ^ 2 + -γ * (r i - P i) ^ 2) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp [P]
        rw [hsq (r i) (R₁ i) (R₂ i)]
      _ = (-(α * β) / γ * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) +
          (-γ * ∑ i : Fin 3, (r i - P i) ^ 2) := by
        simp [Finset.mul_sum, Finset.sum_add_distrib]
  -- combine gradient dot product with exponent combining
  have h_integrand (r : ℝ³) :
      (∑ i : Fin 3, (fderiv ℝ (primitiveGTO_s α R₁) r (Pi.single i 1)) *
        (fderiv ℝ (primitiveGTO_s β R₂) r (Pi.single i 1))) =
      4 * α * β * Real.exp (-(α * β) / γ * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) *
        ((∑ i : Fin 3, (r i - R₁ i) * (r i - R₂ i)) *
          Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2)) := by
    rw [h_grad_dot r]
    calc
      4 * α * β * (∑ i : Fin 3, (r i - R₁ i) * (r i - R₂ i)) *
        Real.exp (-α * ∑ j : Fin 3, (r j - R₁ j) ^ 2) *
        Real.exp (-β * ∑ j : Fin 3, (r j - R₂ j) ^ 2)
      = 4 * α * β * (∑ i : Fin 3, (r i - R₁ i) * (r i - R₂ i)) *
          (Real.exp (-α * ∑ j : Fin 3, (r j - R₁ j) ^ 2) *
           Real.exp (-β * ∑ j : Fin 3, (r j - R₂ j) ^ 2)) := by ring
      _ = 4 * α * β * (∑ i : Fin 3, (r i - R₁ i) * (r i - R₂ i)) *
          (Real.exp (-(α * β) / γ * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) *
           Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2)) := by rw [h_exp_sum_eq r]
      _ = 4 * α * β * Real.exp (-(α * β) / γ * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) *
          ((∑ i : Fin 3, (r i - R₁ i) * (r i - R₂ i)) *
           Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2)) := by ring
  rw [integral_congr_ae (by filter_upwards with r; rw [h_integrand r])]
  -- pull out constant factor 4αβ·exp(...)
  set C := Real.exp (-(α * β) / γ * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) with hC
  have h_factor : (fun r : ℝ³ => 4 * α * β * C *
      ((∑ i : Fin 3, (r i - R₁ i) * (r i - R₂ i)) *
        Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2))) =
      (fun r => (4 * α * β * C) * (((∑ i : Fin 3, (r i - R₁ i) * (r i - R₂ i)) *
        Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2)))) := by
    ext r; ring
  rw [h_factor, integral_const_mul (4 * α * β * C)]
  -- translate r ↦ r + P
  have h_trans : (∫ r : ℝ³, (∑ i : Fin 3, (r i - R₁ i) * (r i - R₂ i)) *
      Real.exp (-γ * ∑ i : Fin 3, (r i - P i) ^ 2)) =
      (∫ r : ℝ³, (∑ i : Fin 3, (r i + P i - R₁ i) * (r i + P i - R₂ i)) *
        Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) := by
    have h := integral_sub_right_eq_self (μ := (volume : Measure ℝ³))
      (fun r : ℝ³ => (∑ i : Fin 3, (r i + P i - R₁ i) * (r i + P i - R₂ i)) *
        Real.exp (-γ * ∑ i : Fin 3, (r i) ^ 2)) P
    simpa [Pi.sub_apply, sub_add_cancel] using h
  rw [h_trans]
  -- integrability lemma for (rᵢ + A)(rᵢ + B)·exp(-γ|r|²)
  have h_int_term (i : Fin 3) (A B : ℝ) : Integrable
      (fun r : ℝ³ => (r i + A) * (r i + B) *
        Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2)) volume := by
    let g : Fin 3 → ℝ → ℝ := fun j =>
      if j = i then (fun x => (x + A) * (x + B) * Real.exp (-γ * x ^ 2))
      else (fun x => Real.exp (-γ * x ^ 2))
    have h_int_g (j : Fin 3) : Integrable (g j) volume := by
      dsimp [g]; split
      · -- (x+A)(x+B)·exp(-γx²) = x²·exp + (A+B)x·exp + AB·exp, a sum of integrable functions
        have h_sq : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-γ * x ^ 2)) volume := by
          have hk : (-1 : ℝ) < (2 : ℝ) := by norm_num
          have h := integrable_rpow_mul_exp_neg_mul_sq hγpos hk
          simpa [Real.rpow_natCast] using h
        have h_lin : Integrable (fun x : ℝ => x * Real.exp (-γ * x ^ 2)) volume := by
          have hk : (-1 : ℝ) < (1 : ℝ) := by norm_num
          have h := integrable_rpow_mul_exp_neg_mul_sq hγpos hk
          simpa [Real.rpow_natCast] using h
        have h_exp_g : Integrable (fun x : ℝ => Real.exp (-γ * x ^ 2)) volume :=
          integrable_exp_neg_mul_sq hγpos
        have h_eq : (fun x : ℝ => (x + A) * (x + B) * Real.exp (-γ * x ^ 2)) =
            (fun x => (x ^ 2 * Real.exp (-γ * x ^ 2)) +
              ((A + B) * (x * Real.exp (-γ * x ^ 2))) +
              (A * B * Real.exp (-γ * x ^ 2))) := by
          ext x; ring
        rw [h_eq]
        exact ((h_sq.add (h_lin.const_mul (A + B))).add (h_exp_g.const_mul (A * B)))
      · exact integrable_exp_neg_mul_sq hγpos
    have h_factor (r : ℝ³) : (r i + A) * (r i + B) *
        Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2) = ∏ j : Fin 3, g j (r j) := by
      have h_exp_sum : Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2) =
          Real.exp (-γ * (r 0) ^ 2) * Real.exp (-γ * (r 1) ^ 2) *
          Real.exp (-γ * (r 2) ^ 2) := by
        rw [Fin.sum_univ_three, mul_add, Real.exp_add, mul_add, Real.exp_add]
      rw [h_exp_sum, Fin.prod_univ_three]
      dsimp [g]
      fin_cases i <;> simp <;> ring
    conv =>
      arg 1; intro r
      rw [h_factor r]
    exact MeasureTheory.Integrable.fintype_prod h_int_g
  -- rewrite sum * exp as sum of products, then split integral
  -- adjust associativity: (r i + P i - R₁ i) → (r i + (P i - R₁ i))
  have h_integrand_assoc (r : ℝ³) :
      (∑ i : Fin 3, (r i + P i - R₁ i) * (r i + P i - R₂ i)) *
      Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2) =
      ∑ i : Fin 3, ((r i + (P i - R₁ i)) * (r i + (P i - R₂ i)) *
        Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2)) := by
    simp [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  conv_lhs =>
    arg 2; arg 2
    rw [integral_congr_ae (by filter_upwards with r; rw [h_integrand_assoc r])]
    rw [integral_finset_sum _ (fun i _ => h_int_term i (P i - R₁ i) (P i - R₂ i))]
  -- integral value lemma for (rᵢ + A)(rᵢ + B)·exp(-γ|r|²)
  have h_int_val (i : Fin 3) (A B : ℝ) :
      (∫ r : ℝ³, (r i + A) * (r i + B) * Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2)) =
      ((∫ x : ℝ, (x + A) * (x + B) * Real.exp (-γ * x ^ 2)) *
        ((∫ x : ℝ, Real.exp (-γ * x ^ 2)) ^ 2)) := by
    let g : Fin 3 → ℝ → ℝ := fun j =>
      if j = i then (fun x => (x + A) * (x + B) * Real.exp (-γ * x ^ 2))
      else (fun x => Real.exp (-γ * x ^ 2))
    have h_factor (r : ℝ³) : (r i + A) * (r i + B) *
        Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2) = ∏ j : Fin 3, g j (r j) := by
      have h_exp_sum : Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2) =
          Real.exp (-γ * (r 0) ^ 2) * Real.exp (-γ * (r 1) ^ 2) *
          Real.exp (-γ * (r 2) ^ 2) := by
        rw [Fin.sum_univ_three, mul_add, Real.exp_add, mul_add, Real.exp_add]
      rw [h_exp_sum, Fin.prod_univ_three]
      dsimp [g]
      fin_cases i <;> simp <;> ring
    calc
      (∫ r : ℝ³, (r i + A) * (r i + B) * Real.exp (-γ * ∑ j : Fin 3, (r j) ^ 2))
      = (∫ r : ℝ³, ∏ j : Fin 3, g j (r j)) :=
        integral_congr_ae (by filter_upwards with r; rw [h_factor r])
      _ = ∏ j : Fin 3, (∫ x : ℝ, g j x) := integral_fintype_prod_volume_eq_prod g
      _ = ((∫ x : ℝ, g 0 x) * (∫ x : ℝ, g 1 x) * (∫ x : ℝ, g 2 x)) := by
        rw [Fin.prod_univ_three]
      _ = ((∫ x : ℝ, (x + A) * (x + B) * Real.exp (-γ * x ^ 2)) *
          ((∫ x : ℝ, Real.exp (-γ * x ^ 2)) ^ 2)) := by
        fin_cases i <;> simp [g] <;> ring
  -- apply the integral value lemma for each coordinate
  simp_rw [h_int_val]
  -- 1D Gaussian moment results
  have h_int_xk (k : ℕ) : Integrable (fun x : ℝ => x ^ k * Real.exp (-γ * x ^ 2)) volume := by
    have hk : (-1 : ℝ) < (k : ℝ) := by
      have hk' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      linarith
    have h := integrable_rpow_mul_exp_neg_mul_sq hγpos hk
    simpa [Real.rpow_natCast] using h
  have hi_exp : Integrable (fun x : ℝ => Real.exp (-γ * x ^ 2)) volume := by
    simpa using h_int_xk 0
  have hi_lin : Integrable (fun x : ℝ => x * Real.exp (-γ * x ^ 2)) volume := by
    simpa using h_int_xk 1
  have hi_sq : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-γ * x ^ 2)) volume :=
    h_int_xk 2
  have hI0 : (∫ x : ℝ, Real.exp (-γ * x ^ 2)) = Real.sqrt (π / γ) := by
    simpa [neg_mul] using integral_gaussian γ
  have hI1 : (∫ x : ℝ, x * Real.exp (-γ * x ^ 2)) = 0 := by
    have h := integral_gaussian_moment_1d 1 γ hγpos
    simpa [gaussianMoment] using h
  have hI2 : (∫ x : ℝ, x ^ 2 * Real.exp (-γ * x ^ 2)) = Real.sqrt (π / γ) / (2 * γ) := by
    have h := integral_gaussian_moment_1d 2 γ hγpos
    simpa [gaussianMoment, show (2 : ℕ) % 2 = 0 by decide, show (2 : ℕ) / 2 = 1 by decide] using h
  -- for any A B: ∫ (x+A)(x+B)·exp(-γx²) = I₂ + AB·I₀ (linear term vanishes by I₁=0)
  have h_prod_1d (A B : ℝ) : (∫ x : ℝ, (x + A) * (x + B) * Real.exp (-γ * x ^ 2)) =
      (∫ x : ℝ, x ^ 2 * Real.exp (-γ * x ^ 2)) +
        A * B * (∫ x : ℝ, Real.exp (-γ * x ^ 2)) := by
    set f : ℝ → ℝ := fun x => x ^ 2 * Real.exp (-γ * x ^ 2) with hf
    set g : ℝ → ℝ := fun x => (A + B) * (x * Real.exp (-γ * x ^ 2)) with hg
    set h : ℝ → ℝ := fun x => A * B * Real.exp (-γ * x ^ 2) with hh
    have hif : Integrable f volume := hi_sq
    have hig : Integrable g volume := hi_lin.const_mul (A + B)
    have hih : Integrable h volume := hi_exp.const_mul (A * B)
    have h_expand (x : ℝ) : (x + A) * (x + B) * Real.exp (-γ * x ^ 2) = f x + g x + h x := by
      dsimp [f, g, h]; ring
    calc
      (∫ x : ℝ, (x + A) * (x + B) * Real.exp (-γ * x ^ 2))
      = (∫ x : ℝ, f x + g x + h x) :=
        integral_congr_ae (by filter_upwards with x; rw [h_expand x])
      _ = (∫ x : ℝ, f x + (g x + h x)) :=
        integral_congr_ae (by filter_upwards with x; ring)
      _ = (∫ x : ℝ, f x) + (∫ x : ℝ, g x + h x) :=
        integral_add hif (hig.add hih)
      _ = (∫ x : ℝ, f x) + ((∫ x : ℝ, g x) + (∫ x : ℝ, h x)) := by
        rw [integral_add hig hih]
      _ = (∫ x : ℝ, x ^ 2 * Real.exp (-γ * x ^ 2)) +
          ((A + B) * (∫ x : ℝ, x * Real.exp (-γ * x ^ 2)) +
           A * B * (∫ x : ℝ, Real.exp (-γ * x ^ 2))) := by
        simp [f, g, h, integral_const_mul]
      _ = (∫ x : ℝ, x ^ 2 * Real.exp (-γ * x ^ 2)) +
          A * B * (∫ x : ℝ, Real.exp (-γ * x ^ 2)) := by rw [hI1]; ring
  -- apply to each coordinate: Aᵢ = Pᵢ-R₁ᵢ, Bᵢ = Pᵢ-R₂ᵢ
  have hA (i : Fin 3) : P i - R₁ i = -(β * Δ i) / γ := by
    dsimp [P, Δ]; field_simp [hγne0]; ring
  have hB (i : Fin 3) : P i - R₂ i = (α * Δ i) / γ := by
    dsimp [P, Δ]; field_simp [hγne0]; ring
  have hAB (i : Fin 3) : (P i - R₁ i) * (P i - R₂ i) = -(α * β) * (Δ i) ^ 2 / γ ^ 2 := by
    rw [hA i, hB i]; field_simp [hγne0]
  simp_rw [h_prod_1d (P _ - R₁ _) (P _ - R₂ _)]
  simp_rw [hAB]
  simp_rw [hI2, hI0]
  -- goal: 1/2 * 4αβ*C * Σᵢ [(√(π/γ)/(2γ) - αβ·Δᵢ²·√(π/γ)/γ²) * (√(π/γ))²] = target
  set S := Real.sqrt (π / γ) with hS
  have hSsq : S ^ 2 = π / γ :=
    Real.sq_sqrt (div_nonneg (by positivity) (by linarith [hγpos]))
  have h_sum_Δ_sq : (∑ i : Fin 3, (Δ i) ^ 2) = ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2 := by simp [Δ]
  have h_overlap : overlap (primitiveGTO_s α R₁) (primitiveGTO_s β R₂) = S ^ 3 * C := by
    --rw [overlap_primitiveGTO_s_diff_center α β hγne0 R₁ R₂, ← hγ, hS, hC]
    clear * - hγ hγpos
    unfold primitiveGTO_s
    rw [overlap_primitiveGTO _ _ (hγ ▸ hγpos)]
    simp [gaussianMoment, S, C]
    ac_nf
  have h_sum_calc : (∑ x : Fin 3, (S ^ 3 / (2 * γ) - (α * β) * (Δ x) ^ 2 * S ^ 3 / γ ^ 2)) =
      S ^ 3 * (3 / (2 * γ) - (α * β / γ ^ 2) * (∑ x : Fin 3, (Δ x) ^ 2)) := by
    have h_s1 : (∑ x : Fin 3, S ^ 3 / (2 * γ)) = 3 * (S ^ 3 / (2 * γ)) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h_s2 : (∑ x : Fin 3, (α * β) * (Δ x) ^ 2 * S ^ 3 / γ ^ 2) =
        (α * β * S ^ 3 / γ ^ 2) * (∑ x : Fin 3, (Δ x) ^ 2) := by
      calc
        (∑ x : Fin 3, (α * β) * (Δ x) ^ 2 * S ^ 3 / γ ^ 2)
        = (∑ x : Fin 3, (α * β * S ^ 3 / γ ^ 2) * (Δ x) ^ 2) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          ring
        _ = (α * β * S ^ 3 / γ ^ 2) * (∑ x : Fin 3, (Δ x) ^ 2) := by
          rw [← Finset.mul_sum]
    calc
      (∑ x : Fin 3, (S ^ 3 / (2 * γ) - (α * β) * (Δ x) ^ 2 * S ^ 3 / γ ^ 2))
      = (∑ x : Fin 3, S ^ 3 / (2 * γ)) -
          (∑ x : Fin 3, (α * β) * (Δ x) ^ 2 * S ^ 3 / γ ^ 2) := by
        rw [Finset.sum_sub_distrib]
      _ = 3 * (S ^ 3 / (2 * γ)) -
          (α * β * S ^ 3 / γ ^ 2) * (∑ x : Fin 3, (Δ x) ^ 2) := by rw [h_s1, h_s2]
      _ = S ^ 3 * (3 / (2 * γ) - (α * β / γ ^ 2) * (∑ x : Fin 3, (Δ x) ^ 2)) := by ring
  calc
    1 / 2 * (4 * α * β * C * ∑ x : Fin 3, (S / (2 * γ) + -(α * β) * (Δ x) ^ 2 / γ ^ 2 * S) * S ^ 2)
    = 2 * α * β * C * (∑ x : Fin 3, (S / (2 * γ) + -(α * β) * (Δ x) ^ 2 / γ ^ 2 * S) * S ^ 2) := by ring
    _ = 2 * α * β * C * (∑ x : Fin 3, (S ^ 3 / (2 * γ) - (α * β) * (Δ x) ^ 2 * S ^ 3 / γ ^ 2)) := by
      refine congrArg _ (Finset.sum_congr rfl (fun x _ => ?_))
      ring
    _ = 2 * α * β * C * S ^ 3 *
        (3 / (2 * γ) - (α * β / γ ^ 2) * (∑ x : Fin 3, (Δ x) ^ 2)) := by rw [h_sum_calc]; ring
    _ = (α * β / γ) * C * S ^ 3 *
        (3 - 2 * α * β / γ * (∑ x : Fin 3, (Δ x) ^ 2)) := by
      field_simp [hγpos.ne.symm]
    _ = (α * β / γ) * (3 - 2 * α * β / γ * (∑ x : Fin 3, (R₁ x - R₂ x) ^ 2)) *
        (C * S ^ 3) := by rw [h_sum_Δ_sq]; ring
    _ = (α * β / γ) * (3 - 2 * α * β / γ * (∑ x : Fin 3, (R₁ x - R₂ x) ^ 2)) *
        overlap (primitiveGTO_s α R₁) (primitiveGTO_s β R₂) := by rw [h_overlap]; ring
    _ = (α * β / (α + β)) *
        (3 - 2 * α * β / (α + β) * ∑ i : Fin 3, (R₁ i - R₂ i) ^ 2) *
        overlap (primitiveGTO_s α R₁) (primitiveGTO_s β R₂) := by simp [hγ]

/-! ## General angular-momentum kinetic-energy integral -/

/-- Angular-momentum multi-index with coordinate `i` raised by one. -/
def primAngMomPlus (i : Fin 3) (l : Fin 3 → ℕ) : Fin 3 → ℕ :=
  fun j => if j = i then l j + 1 else l j

/-- Angular-momentum multi-index with coordinate `i` lowered by one. Natural subtraction makes
`l i - 1 = 0` when `l i = 0`; the corresponding term is then annihilated by its `l i` coefficient
in `fderiv_primitiveGTO`, so the derivative identity stays valid at `l i = 0`. -/
def primAngMomMinus (i : Fin 3) (l : Fin 3 → ℕ) : Fin 3 → ℕ :=
  fun j => if j = i then l j - 1 else l j

/-- The Fréchet derivative of the single-coordinate power `r j ↦ (r j - R j)^n` is the scaled
projection `(n·(r j - R j)^(n-1)) • π[j]`. -/
lemma fderiv_coord_pow (R : ℝ³) (j : Fin 3) (n : ℕ) (r : ℝ³) :
    fderiv ℝ (fun r : ℝ³ => (r j - R j) ^ n) r = ((n : ℝ) * (r j - R j) ^ (n - 1)) • π[j] := by
  have hdiff : DifferentiableAt ℝ (fun r : ℝ³ => r j - R j) r :=
    ((π[j]).hasFDerivAt (x := r)).sub_const (R j) |>.differentiableAt
  have hf : fderiv ℝ (fun r : ℝ³ => r j - R j) r = π[j] :=
    ((π[j]).hasFDerivAt (x := r)).sub_const (R j) |>.fderiv
  rw [fderiv_fun_pow n hdiff, hf]
  simp [nsmul_eq_mul]

/-- Splitting a finite product at coordinate `i`: `∏ k, g k = g i * ∏ k ≠ i, g k`. -/
lemma prod_split_single (i : Fin 3) (g : Fin 3 → ℝ) :
    ∏ k, g k = g i * ∏ k ∈ (Finset.univ : Finset (Fin 3)).erase i, g k := by
  nth_rewrite 1 [← Finset.insert_erase (Finset.mem_univ i)]
  exact Finset.prod_insert (by simp [Finset.mem_erase])

/-- `∏ k, f k ^ primAngMomMinus i l k = f i^(l i - 1) · ∏ k ≠ i, f k ^ l k`. -/
lemma prod_primAngMomMinus (i : Fin 3) (l : Fin 3 → ℕ) (f : Fin 3 → ℝ) :
    ∏ k, f k ^ primAngMomMinus i l k =
      f i ^ (l i - 1) * ∏ k ∈ (Finset.univ : Finset (Fin 3)).erase i, f k ^ l k := by
  nth_rewrite 1 [← Finset.insert_erase (Finset.mem_univ i)]
  rw [Finset.prod_insert (by simp [Finset.mem_erase])]
  have hi : primAngMomMinus i l i = l i - 1 := by simp [primAngMomMinus]
  have hprod : ∏ k ∈ (Finset.univ : Finset (Fin 3)).erase i, f k ^ primAngMomMinus i l k =
      ∏ k ∈ (Finset.univ : Finset (Fin 3)).erase i, f k ^ l k :=
    Finset.prod_congr rfl (fun k hk => by
      simp only [primAngMomMinus]
      rw [if_neg (Finset.mem_erase.mp hk).1])
  rw [hi, hprod]

/-- `∏ k, f k ^ primAngMomPlus i l k = f i · ∏ k, f k ^ l k`. -/
lemma prod_primAngMomPlus (i : Fin 3) (l : Fin 3 → ℕ) (f : Fin 3 → ℝ) :
    ∏ k, f k ^ primAngMomPlus i l k = f i * ∏ k, f k ^ l k := by
  nth_rewrite 1 [← Finset.insert_erase (Finset.mem_univ i)]
  rw [Finset.prod_insert (by simp [Finset.mem_erase])]
  have hi : primAngMomPlus i l i = l i + 1 := by simp [primAngMomPlus]
  have hprod : ∏ k ∈ (Finset.univ : Finset (Fin 3)).erase i, f k ^ primAngMomPlus i l k =
      ∏ k ∈ (Finset.univ : Finset (Fin 3)).erase i, f k ^ l k :=
    Finset.prod_congr rfl (fun k hk => by
      simp only [primAngMomPlus]
      rw [if_neg (Finset.mem_erase.mp hk).1])
  rw [hi, hprod, prod_split_single i (fun k => f k ^ l k), pow_succ]
  ring

/-- Coordinate-`i` Fréchet derivative of a primitive GTO of general angular momentum:
  `∂ᵢ primitiveGTO α R l = lᵢ · primitiveGTO α R (l - eᵢ) - 2α · primitiveGTO α R (l + eᵢ)`.
The product rule differentiates the polynomial prefactor (lowering `lᵢ` by one, coefficient `lᵢ`)
and the Gaussian (raising `lᵢ` by one, coefficient `-2α`). -/
lemma fderiv_primitiveGTO (α : ℝ) (R : ℝ³) (l : Fin 3 → ℕ) (i : Fin 3) (r : ℝ³) :
    fderiv ℝ (primitiveGTO α R l) r (Pi.single i 1) =
      (l i : ℝ) * primitiveGTO α R (primAngMomMinus i l) r
        - (2 * α) * primitiveGTO α R (primAngMomPlus i l) r := by
  -- decompose `primitiveGTO α R l` into polynomial prefactor `P` times s-type Gaussian `G`
  set P : ℝ³ → ℝ := fun s => ∏ j : Fin 3, (s j - R j) ^ l j with hPdef
  set G : ℝ³ → ℝ := primitiveGTO_s α R with hGdef
  -- Frechet derivative of the polynomial prefactor `P`, written as a sum of scaled projections
  have hP : fderiv ℝ P r =
      ∑ j : Fin 3, ((∏ k ∈ (Finset.univ : Finset (Fin 3)).erase j, (r k - R k) ^ l k) *
        ((l j : ℝ) * (r j - R j) ^ (l j - 1))) • π[j] := by
    rw [fderiv_finset_prod]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [fderiv_coord_pow, smul_smul]
    · intro j _; exact (((π[j]).hasFDerivAt (x := r)).sub_const (R j)).differentiableAt.pow (l j)
  have hPi : (fderiv ℝ P r) (Pi.single i (1:ℝ)) =
      (∏ k ∈ (Finset.univ : Finset (Fin 3)).erase i, (r k - R k) ^ l k) *
        ((l i : ℝ) * (r i - R i) ^ (l i - 1)) := by
    rw [hP, proj_sum_apply_single]
  -- directional derivative of the s-type Gaussian (existing lemma)
  have hG : (fderiv ℝ G r) (Pi.single i (1:ℝ)) = (-2 * α) * (r i - R i) * G r :=
    deriv_coord_primitiveGTO_s α R i r
  -- differentiability of the two factors
  have hdP : DifferentiableAt ℝ P r := by
    show DifferentiableAt ℝ (fun s : ℝ³ => ∏ j : Fin 3, (s j - R j) ^ l j) r
    fun_prop
  have hdG : DifferentiableAt ℝ G r := by
    show DifferentiableAt ℝ (primitiveGTO_s α R) r
    unfold primitiveGTO_s primitiveGTO
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
    fun_prop
  -- `primitiveGTO α R l = P * G`, then apply the product rule
  have hFG : primitiveGTO α R l = P * G := by
    ext s
    show primitiveGTO α R l s = (∏ j : Fin 3, (s j - R j) ^ l j) * primitiveGTO_s α R s
    simp only [primitiveGTO, primitiveGTO_s, Pi.zero_apply, pow_zero, Finset.prod_const_one,
      one_mul]
  rw [hFG, fderiv_mul hdP hdG]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
  rw [hPi, hG, hPdef, hGdef]
  simp only [primitiveGTO, primitiveGTO_s, Pi.zero_apply, pow_zero, Finset.prod_const_one,
    one_mul]
  rw [prod_primAngMomMinus, prod_primAngMomPlus]
  ring

/-! ## Integrability of products of primitive GTOs -/

/-- A polynomial `(y + A)^n · (y + B)^p` times a Gaussian `exp(-γ·y²)` is integrable on `ℝ` for
`γ > 0`: expand the polynomial via the binomial theorem into a finite sum of monomials
`y^k · exp(-γ·y²)`, each integrable by `integrable_rpow_mul_exp_neg_mul_sq`. -/
lemma integrable_poly_exp (γ : ℝ) (hγ : 0 < γ) (A B : ℝ) (n p : ℕ) :
    Integrable (fun y : ℝ => (y + A) ^ n * (y + B) ^ p * Real.exp (-γ * y ^ 2)) volume := by
  have hint (k : ℕ) : Integrable (fun y : ℝ => y ^ k * Real.exp (-γ * y ^ 2)) volume := by
    have hk' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk : (-1 : ℝ) < (k : ℝ) := by linarith
    have h := integrable_rpow_mul_exp_neg_mul_sq hγ hk
    simpa [Real.rpow_natCast] using h
  have h_poly (y : ℝ) : (y + A) ^ n * (y + B) ^ p =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (p + 1),
        ((n.choose a : ℝ) * (p.choose b : ℝ) * A ^ (n - a) * B ^ (p - b)) * y ^ (a + b) := by
    rw [add_pow, add_pow]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  have h_eq : (fun y => (y + A) ^ n * (y + B) ^ p * Real.exp (-γ * y ^ 2)) =
      (fun y => ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (p + 1),
        ((n.choose a : ℝ) * (p.choose b : ℝ) * A ^ (n - a) * B ^ (p - b)) *
          (y ^ (a + b) * Real.exp (-γ * y ^ 2))) := by
    ext y
    calc (y + A) ^ n * (y + B) ^ p * Real.exp (-γ * y ^ 2)
        = ((y + A) ^ n * (y + B) ^ p) * Real.exp (-γ * y ^ 2) := by ring
      _ = (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (p + 1),
            ((n.choose a : ℝ) * (p.choose b : ℝ) * A ^ (n - a) * B ^ (p - b)) * y ^ (a + b)) *
          Real.exp (-γ * y ^ 2) := by rw [h_poly y]
      _ = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (p + 1),
            ((n.choose a : ℝ) * (p.choose b : ℝ) * A ^ (n - a) * B ^ (p - b)) *
            (y ^ (a + b) * Real.exp (-γ * y ^ 2)) := by
        simp [Finset.sum_mul, mul_assoc]
  rw [h_eq]
  refine integrable_finset_sum _ (fun a _ => ?_)
  refine integrable_finset_sum _ (fun b _ => ?_)
  exact (hint (a + b)).const_mul _

/-- The pointwise product of two primitive GTOs is integrable on `ℝ³` for `α, β > 0`. Each axis
factors as a polynomial times a (translated, completed-square) Gaussian, integrable by
`integrable_poly_exp`; the 3D product is then integrable by `Integrable.fintype_prod`. -/
lemma integrable_primitiveGTO_mul (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (R₁ R₂ : ℝ³) (l m : Fin 3 → ℕ) :
    Integrable (fun r : ℝ³ => primitiveGTO α R₁ l r * primitiveGTO β R₂ m r) volume := by
  set γ := α + β with hγdef
  have hγpos : 0 < γ := by linarith
  have hγne : γ ≠ 0 := by linarith
  set P : ℝ³ := fun i => (α * R₁ i + β * R₂ i) / γ
  let g : Fin 3 → ℝ → ℝ := fun i x =>
    (x - R₁ i) ^ l i * (x - R₂ i) ^ m i * Real.exp (-α * (x - R₁ i) ^ 2) *
      Real.exp (-β * (x - R₂ i) ^ 2)
  have hsq (x a b : ℝ) : -α * (x - a) ^ 2 + -β * (x - b) ^ 2 =
      -(α * β) / γ * (a - b) ^ 2 + -γ * (x - (α * a + β * b) / γ) ^ 2 := by
    field_simp [hγne]; ring
  have hPi (i : Fin 3) : P i = (α * R₁ i + β * R₂ i) / γ := rfl
  have hg_int (i : Fin 3) : Integrable (g i) volume := by
    set h : ℝ → ℝ := fun y =>
      (y + (P i - R₁ i)) ^ l i * (y + (P i - R₂ i)) ^ m i * Real.exp (-γ * y ^ 2)
    have h_int : Integrable h volume :=
      integrable_poly_exp γ hγpos (P i - R₁ i) (P i - R₂ i) (l i) (m i)
    have hsqi (x : ℝ) : -α * (x - R₁ i) ^ 2 + -β * (x - R₂ i) ^ 2 =
        -(α * β) / γ * (R₁ i - R₂ i) ^ 2 + -γ * (x - P i) ^ 2 := by
      rw [hPi]; exact hsq x (R₁ i) (R₂ i)
    have hgeq : g i = fun x =>
        Real.exp (-(α * β) / γ * (R₁ i - R₂ i) ^ 2) * h (-P i + x) := by
      ext x; dsimp [g, h]
      have h1 : -P i + x + (P i - R₁ i) = x - R₁ i := by ring
      have h2 : -P i + x + (P i - R₂ i) = x - R₂ i := by ring
      have h3 : -P i + x = x - P i := by ring
      calc (x - R₁ i) ^ l i * (x - R₂ i) ^ m i * Real.exp (-α * (x - R₁ i) ^ 2) *
            Real.exp (-β * (x - R₂ i) ^ 2)
          = (x - R₁ i) ^ l i * (x - R₂ i) ^ m i *
              (Real.exp (-α * (x - R₁ i) ^ 2) * Real.exp (-β * (x - R₂ i) ^ 2)) := by ring
        _ = (x - R₁ i) ^ l i * (x - R₂ i) ^ m i *
              (Real.exp (-(α * β) / γ * (R₁ i - R₂ i) ^ 2) * Real.exp (-γ * (x - P i) ^ 2)) := by
              rw [← Real.exp_add, hsqi x, Real.exp_add]
        _ = Real.exp (-(α * β) / γ * (R₁ i - R₂ i) ^ 2) *
              ((-P i + x + (P i - R₁ i)) ^ l i * (-P i + x + (P i - R₂ i)) ^ m i *
                Real.exp (-γ * (-P i + x) ^ 2)) := by rw [h1, h2, h3]; ring
    rw [hgeq]
    exact (h_int.comp_add_left (-P i)).const_mul _
  have h_factor (r : ℝ³) :
      primitiveGTO α R₁ l r * primitiveGTO β R₂ m r = ∏ i : Fin 3, g i (r i) := by
    simp only [primitiveGTO]
    have hE1 : Real.exp (-α * ∑ i, (r i - R₁ i) ^ 2) = ∏ i, Real.exp (-α * (r i - R₁ i) ^ 2) := by
      rw [Finset.mul_sum, ← Real.exp_sum]
    have hE2 : Real.exp (-β * ∑ i, (r i - R₂ i) ^ 2) = ∏ i, Real.exp (-β * (r i - R₂ i) ^ 2) := by
      rw [Finset.mul_sum, ← Real.exp_sum]
    rw [hE1, hE2]
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    dsimp [g]; ring
  rw [show (fun r => primitiveGTO α R₁ l r * primitiveGTO β R₂ m r) =
        (fun r => ∏ i : Fin 3, g i (r i)) from funext h_factor]
  exact Integrable.fintype_prod hg_int

/-- Closed form of the kinetic-energy integral for two primitive GTOs of general angular momentum,
obtained by expanding each coordinate derivative via `fderiv_primitiveGTO` and pulling the four
resulting overlap-type integrals through by bilinearity. Specializing `l = m = 0` recovers
`kinetic_primitiveGTO_s_same_center` / `kinetic_primitiveGTO_s_diff_center`. -/
theorem kinetic_primitiveGTO (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (R₁ R₂ : ℝ³) (l m : Fin 3 → ℕ) :
    kinetic (primitiveGTO α R₁ l) (primitiveGTO β R₂ m) =
      (1 / 2) * ∑ i : Fin 3,
        ( (l i : ℝ) * (m i : ℝ) *
            overlap (primitiveGTO α R₁ (primAngMomMinus i l)) (primitiveGTO β R₂ (primAngMomMinus i m))
          - (2 * β) * (l i : ℝ) *
            overlap (primitiveGTO α R₁ (primAngMomMinus i l)) (primitiveGTO β R₂ (primAngMomPlus i m))
          - (2 * α) * (m i : ℝ) *
            overlap (primitiveGTO α R₁ (primAngMomPlus i l)) (primitiveGTO β R₂ (primAngMomMinus i m))
          + (4 * α * β) *
            overlap (primitiveGTO α R₁ (primAngMomPlus i l)) (primitiveGTO β R₂ (primAngMomPlus i m)) ) := by
  -- coordinate derivatives of the two GTOs (product rule on prefactor and Gaussian)
  have hφ (i : Fin 3) (r : ℝ³) : fderiv ℝ (primitiveGTO α R₁ l) r (Pi.single i 1) =
      (l i : ℝ) * primitiveGTO α R₁ (primAngMomMinus i l) r
        - (2 * α) * primitiveGTO α R₁ (primAngMomPlus i l) r :=
    fderiv_primitiveGTO α R₁ l i r
  have hψ (i : Fin 3) (r : ℝ³) : fderiv ℝ (primitiveGTO β R₂ m) r (Pi.single i 1) =
      (m i : ℝ) * primitiveGTO β R₂ (primAngMomMinus i m) r
        - (2 * β) * primitiveGTO β R₂ (primAngMomPlus i m) r :=
    fderiv_primitiveGTO β R₂ m i r
  -- index `j : Fin 4` enumerates the four terms of the expanded gradient product
  let c : Fin 3 → Fin 4 → ℝ := fun i j =>
    if j = 0 then (l i : ℝ) * (m i) else if j = 1 then -(2 * β) * (l i)
    else if j = 2 then -(2 * α) * (m i) else (4 * α * β)
  let la : Fin 3 → Fin 4 → Fin 3 → ℕ := fun i j =>
    if j = 0 ∨ j = 1 then primAngMomMinus i l else primAngMomPlus i l
  let ma : Fin 3 → Fin 4 → Fin 3 → ℕ := fun i j =>
    if j = 0 ∨ j = 2 then primAngMomMinus i m else primAngMomPlus i m
  have h_int_prod (i : Fin 3) (j : Fin 4) :
      Integrable (fun r : ℝ³ =>
        primitiveGTO α R₁ (la i j) r * primitiveGTO β R₂ (ma i j) r) volume :=
    integrable_primitiveGTO_mul α β hα hβ R₁ R₂ (la i j) (ma i j)
  -- pointwise: the i-th summand of ∇φ·∇ψ is the four-term expansion
  have hT (i : Fin 3) (r : ℝ³) :
      fderiv ℝ (primitiveGTO α R₁ l) r (Pi.single i 1) *
        fderiv ℝ (primitiveGTO β R₂ m) r (Pi.single i 1) =
        ∑ j : Fin 4, c i j * (primitiveGTO α R₁ (la i j) r * primitiveGTO β R₂ (ma i j) r) := by
    simp_rw [hφ, hψ]
    rw [Fin.sum_univ_four]
    simp [c, la, ma]
    ring
  unfold kinetic
  -- rewrite the integrand pointwise to the expanded four-term form
  have hcongr : ∀ᵐ r ∂volume,
      ∑ i, fderiv ℝ (primitiveGTO α R₁ l) r (Pi.single i 1) *
          fderiv ℝ (primitiveGTO β R₂ m) r (Pi.single i 1) =
        ∑ i, ∑ j, c i j * (primitiveGTO α R₁ (la i j) r * primitiveGTO β R₂ (ma i j) r) := by
    filter_upwards with r
    exact Finset.sum_congr rfl (fun i _ => hT i r)
  rw [integral_congr_ae hcongr]
  -- pull the integral through the outer sum over coordinates
  rw [integral_finset_sum Finset.univ (fun i _ => by
      refine integrable_finset_sum Finset.univ (fun j _ =>
        (h_int_prod i j).const_mul (c i j)))]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  -- pull the integral through the inner four-term sum and the constant coefficients
  rw [integral_finset_sum Finset.univ (fun j _ => (h_int_prod i j).const_mul (c i j))]
  simp_rw [integral_const_mul]
  simp only [overlap]
  rw [Fin.sum_univ_four]
  simp [c, la, ma]
  ring

end GTO
