import SecondQuantization.GTO.Overlap

/-!
# Kinetic-energy integrals of Gaussian orbitals

This file proves the kinetic-energy integral `½ ∫ ∇φ · ∇ψ` in closed form for
general-angular-momentum primitive GTOs.

1. **Derivative of s-type GTOs.** `fderiv_primitiveGTO_s` and `deriv_coord_primitiveGTO_s` give
   the Fréchet and coordinate derivatives of an s-type primitive GTO.

2. **General angular-momentum kinetic-energy integral.** `kinetic_primitiveGTO` expands the
   coordinate derivatives via `fderiv_primitiveGTO` and pulls the overlap-type integrals through
   by bilinearity.

The general-angular-momentum overlap theorems live in `Overlap.lean`. The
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
resulting overlap-type integrals through by bilinearity. -/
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
