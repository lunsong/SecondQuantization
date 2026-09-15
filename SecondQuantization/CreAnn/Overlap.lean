import SecondQuantization.CreAnn.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exponential

--import Mathlib.Data.FunLike.IsApply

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

omit [DecidableEq ι] in
theorem exp_apply_vacuum {X : Operator ι R} (hX : X vacuum = 0) :
    NormedSpace.exp X vacuum = vacuum := by
  change ContinuousLinearMap.apply _ _ _ _ = _
  simp only [NormedSpace.exp_eq_tsum R]
  rw [ContinuousLinearMap.map_tsum]
  conv_lhs =>
    arg 1; intro n
    simp only [map_smul, ContinuousLinearMap.apply_apply]
    equals if n = 0 then vacuum else 0 =>
      match n with
      | 0 => simp
      | n + 1 =>
        simp only [pow_succ, mul_apply_eq_comp, hX, map_zero, smul_zero,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  · simp only [tsum_ite_eq]
  use NormedSpace.exp X 
  exact NormedSpace.exp_series_hasSum_exp' _

def overlapMatrix (A : Matrix ι ι R) : Matrix (Finset ι) (Finset ι) R :=
  Matrix.of fun S S' =>
    if h : S.card = S'.card then
      Matrix.det fun (i j : Fin S.card) =>
        A (S.sort.get (i.cast (by simp))) (S'.sort.get (j.cast (by simp_all)))
    else 0

--theorem overlapOperator_toMatrix : (overlapOperator hA).toMatrix' = overlapMatrix A := sorry

--def slatter {n_elec : ℕ} (wavefns : Fin n_elec → ι → R) : Finset → R :=
--  fun s =>
--    if s.card = n_elec then
--      Matrix.det fun i j => 

abbrev multiCre (v : ι → R) : Operator ι R := ∑ i, v i • cre R i

omit [DecidableEq ι] in
theorem ann_multiCre {v : ι → R} {i : ι} :
    ann R i * multiCre v + multiCre v * ann R i = v i • 1 := by
  rw [add_comm]
  simp [multiCre, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← smul_add, cre_ann]

theorem ann_prod_multiCre_apply_vacuum {i : ι} {vs : List (ι → R)} :
    (ann R i * (vs.map multiCre).prod) vacuum =
      ∑ n : Fin vs.length, (-1) ^ n.val • (vs[n] i) • ((vs.eraseIdx n).map multiCre).prod vacuum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp at ih
    simp [Fin.sum_univ_succ]
    conv_lhs =>
      conv =>
        arg 2; intro j
        conv =>
          arg 2
          change (ann R i * cre R j) _
          conv =>
            fun; arg 1
            equals - cre R j * ann R i + if i = j then 1 else 0 =>
              rw [add_comm, neg_mul, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, cre_ann]
              congr 1
              exact eq_iff_iff.mpr <| Iff.intro Eq.symm Eq.symm
          simp [ih]
        rw [smul_add, smul_neg, Finset.smul_sum]
        arg 2
        equals (if i = j then v j • ((List.map multiCre vs).prod vacuum) else 0) =>
          split <;> simp
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_comm]
      simp
      rw [add_comm]
    congr
    conv_rhs =>
      arg 2; intro n
      simp [pow_succ]
    rw [Finset.sum_neg_distrib]
    congr; ext1 j
    rw [Finset.mul_sum, Finset.smul_sum]
    congr; ext1 k
    funext s
    simp only [Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, cre]
    split_ifs <;> ring
      











--theorem ann_prod (As : List (Operator ι R)) (i : ι) :
--    ann R i * As.prod vacuum

end Overlap

end Fermion
