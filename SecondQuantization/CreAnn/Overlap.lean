import SecondQuantization.CreAnn.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

namespace Fermion

section Overlap

open scoped ComplexOrder

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [RCLike R]
variable {A : Matrix ι ι R} (hA : A.PosDef) 

noncomputable def _root_.Matrix.PosDef.log : Matrix ι ι R :=
  have ⟨h1, _⟩ := hA
  let U := h1.eigenvectorUnitary
  let d : Matrix ι ι R := Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ h1.eigenvalues)
  U * d * (U : Matrix ι ι R)⁻¹

theorem _root_.Matrix.PosDef.exists_log {A : Matrix ι ι R} (hA : A.PosDef) :
    NormedSpace.exp hA.log = A := by
  have ⟨h1, h2⟩ := hA
  have h3 := h1.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at h3
  rw [← Matrix.UnitaryGroup.inv_val] at h3
  let U := h1.eigenvectorUnitary
  let d : Matrix ι ι R := Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ h1.eigenvalues)
  change NormedSpace.exp (U * d * (U : Matrix ι ι R)⁻¹) = A
  rw [Matrix.exp_conj U d Unitary.isUnit_coe, h3]
  congr
  · simp only [Matrix.exp_diagonal, Matrix.diagonal_eq_diagonal_iff, Pi.coe_exp,
      Function.comp_apply, d]
    intro i
    conv_lhs =>
      equals RCLike.ofReal (NormedSpace.exp (Real.log (h1.eigenvalues i))) =>
        generalize Real.log (h1.eigenvalues i) = x
        simp only [NormedSpace.exp_eq_tsum R, NormedSpace.exp_eq_tsum ℝ]
        rw [RCLike.ofReal_tsum]
        congr
        · ext n
          rw [← RCLike.ofReal_pow, ← RCLike.ofReal_natCast, ← RCLike.ofReal_inv, smul_eq_mul,
            smul_eq_mul, RCLike.ofReal_mul]
    rw [← Real.exp_eq_exp_ℝ, Real.exp_log (hA.eigenvalues_pos i)]
  · simp only [Matrix.UnitaryGroup.inv_val]
    apply Matrix.inv_eq_left_inv
    exact Unitary.coe_star_mul_self _

variable [LinearOrder ι]

noncomputable def overlapOperator : Operator ι R :=
  NormedSpace.exp <| ∑ i, ∑ j, hA.log i j • (cre R i * ann R j)

theorem overlapOperator_apply_vacuum : overlapOperator hA vacuum = vacuum := by
  change ContinuousLinearMap.apply _ _ vacuum (overlapOperator hA) = _
  simp only [overlapOperator, NormedSpace.exp_eq_tsum R]
  rw [ContinuousLinearMap.map_tsum]
  conv_lhs =>
    arg 1; intro n
    simp only [map_smul, ContinuousLinearMap.apply_apply]
    equals if n = 0 then vacuum else 0 =>
      match n with
      | 0 => simp
      | n + 1 =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, smul_eq_zero,
          inv_eq_zero, Nat.cast_eq_zero]
        right
        sorry
  · simp only [tsum_ite_eq]
  use overlapOperator hA
  exact NormedSpace.exp_series_hasSum_exp' _




  

/-
def overlapMatrix (A : Matrix ι ι R) : Matrix (Finset ι) (Finset ι) R :=
  Matrix.of fun S S' =>
    if h : S.card = S'.card then
      Matrix.det fun (i j : Fin S.card) =>
        A (S.sort.get (i.cast (by simp))) (S'.sort.get (j.cast (by simp_all)))
    else 0

theorem overlapOperator_toMatrix : (overlapOperator hA).toMatrix' = overlapMatrix A := sorry
-/

end Overlap

end Fermion
