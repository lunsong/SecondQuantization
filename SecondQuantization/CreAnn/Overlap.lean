import SecondQuantization.CreAnn.Basic
import SecondQuantization.CreAnn.Exp
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.ExteriorPower.Basis

--import Mathlib.Data.FunLike.IsApply

namespace Fermion

section Overlap

open scoped ComplexOrder
open scoped _root_.Matrix
open NormedSpace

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

/-! ### The one-body operator and its conjugation action -/

section OneBody
variable (L : Matrix ι ι R)

/-- The one-body operator `∑ᵢⱼ Lᵢⱼ cᵢ†cⱼ`. -/
noncomputable def Xop : Operator ι R := ∑ i, ∑ j, L i j • (cre R i * ann R j)

omit [DecidableEq ι] [Fintype ι] [LinearOrder ι] in
lemma smul_zero_op (r : R) : r • (0 : Operator ι R) = 0 := by
  ext; simp

omit [DecidableEq ι] [Fintype ι] [LinearOrder ι] in
lemma zero_smul_op (x : Operator ι R) : (0 : R) • x = 0 := by
  ext; simp

omit [DecidableEq ι] in
lemma Xop_vacuum : Xop L vacuum = 0 := by
  simp [Xop, mul_apply_eq_comp]

omit [Fintype ι] in
lemma cre_ann_comm (i j k : ι) :
    cre R i * ann R j * cre R k - cre R k * (cre R i * ann R j) =
      if j = k then cre R i else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl]
    have h2 : cre R i * cre R j * ann R j + cre R j * cre R i * ann R j = 0 := by
      rw [← add_mul, cre_cre, zero_mul]
    have hsum : ann R j * cre R j + cre R j * ann R j = (1 : Operator ι R) := by
      simpa [add_comm] using (cre_ann (R := R) (x := j) (y := j))
    have hab : cre R i * ann R j * cre R j = cre R i + cre R j * (cre R i * ann R j) := by
      calc cre R i * ann R j * cre R j
          = cre R i * ann R j * cre R j
              + (cre R i * cre R j * ann R j + cre R j * cre R i * ann R j) := by
            rw [h2, add_zero]
        _ = cre R i * (ann R j * cre R j + cre R j * ann R j)
              + cre R j * cre R i * ann R j := by
            rw [mul_assoc (cre R i) (ann R j) (cre R j),
              mul_assoc (cre R i) (cre R j) (ann R j), ← add_assoc, ← mul_add]
        _ = cre R i * 1 + cre R j * cre R i * ann R j := by rw [hsum]
        _ = cre R i + cre R j * cre R i * ann R j := by rw [mul_one]
        _ = cre R i + cre R j * (cre R i * ann R j) := by rw [mul_assoc]
    exact sub_eq_iff_eq_add.mpr hab
  · rw [if_neg hjk]
    rw [sub_eq_iff_eq_add, zero_add]
    have hann : ann R j * cre R k + cre R k * ann R j = 0 := by
      have h := cre_ann (R := R) (x := k) (y := j)
      rw [if_neg (by tauto : ¬ k = j), add_comm] at h
      exact h
    have hcc : cre R k * cre R i + cre R i * cre R k = 0 := cre_cre
    have hA : cre R i * (ann R j * cre R k) + cre R i * (cre R k * ann R j) = 0 := by
      rw [← mul_add, hann, mul_zero]
    have hB : cre R k * (cre R i * ann R j) + cre R i * (cre R k * ann R j) = 0 := by
      rw [← mul_assoc (cre R k) (cre R i) (ann R j),
        ← mul_assoc (cre R i) (cre R k) (ann R j)]
      rw [← add_mul, hcc, zero_mul]
    have hAB : cre R i * (ann R j * cre R k) = cre R k * (cre R i * ann R j) :=
      add_right_cancel (hA.trans hB.symm)
    simpa only [mul_assoc] using hAB

lemma Xop_comm_cre (k : ι) :
    Xop L * cre R k - cre R k * Xop L = ∑ i, L i k • cre R i := by
  have hterm : ∀ i j, L i j • (cre R i * ann R j * cre R k - cre R k * (cre R i * ann R j))
      = if j = k then L i j • cre R i else 0 := by
    intro i j
    by_cases hjk : j = k
    · rw [cre_ann_comm (i := i) (j := j) (k := k), if_pos hjk, if_pos hjk]
    · rw [cre_ann_comm (i := i) (j := j) (k := k), if_neg hjk, if_neg hjk]
      exact smul_zero_op (L i j)
  calc Xop L * cre R k - cre R k * Xop L
      = (∑ i, ∑ j, L i j • (cre R i * ann R j)) * cre R k
          - cre R k * (∑ i, ∑ j, L i j • (cre R i * ann R j)) := rfl
    _ = (∑ i, ∑ j, (L i j • (cre R i * ann R j)) * cre R k)
          - (∑ i, ∑ j, cre R k * (L i j • (cre R i * ann R j))) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
    _ = (∑ i, ∑ j, L i j • (cre R i * ann R j * cre R k))
          - (∑ i, ∑ j, L i j • (cre R k * (cre R i * ann R j))) := by
        have h1 : (∑ i, ∑ j, (L i j • (cre R i * ann R j)) * cre R k)
            = ∑ i, ∑ j, L i j • (cre R i * ann R j * cre R k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Algebra.smul_mul_assoc (L i j) (cre R i * ann R j) (cre R k)
        have h2 : (∑ i, ∑ j, cre R k * (L i j • (cre R i * ann R j)))
            = ∑ i, ∑ j, L i j • (cre R k * (cre R i * ann R j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Algebra.mul_smul_comm (L i j) (cre R k) (cre R i * ann R j)
        rw [h1, h2]
    _ = ∑ i, ∑ j, L i j • (cre R i * ann R j * cre R k - cre R k * (cre R i * ann R j)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (smul_sub (L i j) _ _).symm
    _ = ∑ i, ∑ j, if j = k then L i j • cre R i else 0 := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
    _ = ∑ i, L i k • cre R i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq_of_mem' Finset.univ k (fun j => L i j • cre R i)
          (Finset.mem_univ k)]

theorem exp_conj_cre {A : Matrix ι ι R} (hAexp : exp L = A) (j : ι) :
    exp (Xop L) * cre R j * exp (-(Xop L)) = ∑ i, A i j • cre R i := by
  have hcomm : ∀ i, Xop L * cre R i - cre R i * Xop L = ∑ j, Lᵀ i j • cre R j := by
    intro i
    rw [Xop_comm_cre]
    rfl
  have h := exp_adj (α := ι) (R := R) (Xop L) (fun i => cre R i) Lᵀ hcomm j
  rw [h, Matrix.exp_transpose L, hAexp]
  rfl

set_option linter.style.haveILetI false in
theorem exp_mul_cre {A : Matrix ι ι R} (hAexp : exp L = A) (j : ι) :
    exp (Xop L) * cre R j = (∑ i, A i j • cre R i) * exp (Xop L) := by
  have h := exp_conj_cre (L := L) hAexp j
  haveI : NormedAlgebra ℚ (Operator ι R) := {
    norm_smul_le _ _ := ContinuousLinearMap.opNorm_smul_le _ _
  }
  have h1 : exp (-(Xop L)) * exp (Xop L) = 1 := by
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl (Xop L))), neg_add_cancel,
      exp_zero]
  calc exp (Xop L) * cre R j
      = exp (Xop L) * cre R j * (exp (-(Xop L)) * exp (Xop L)) := by rw [h1, mul_one]
    _ = (exp (Xop L) * cre R j * exp (-(Xop L))) * exp (Xop L) := by noncomm_ring
    _ = (∑ i, A i j • cre R i) * exp (Xop L) := by rw [h]

theorem exp_mul_prod_cre {A : Matrix ι ι R} (hAexp : exp L = A) (l : List ι) :
    exp (Xop L) * (l.map (cre R)).prod =
      ((l.map fun j => ∑ i, A i j • cre R i).prod) * exp (Xop L) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    rw [← mul_assoc, exp_mul_cre L hAexp j, mul_assoc, ih, ← mul_assoc]

theorem exp_pure {A : Matrix ι ι R} (hAexp : exp L = A) (S' : Finset ι) :
    exp (Xop L) (pure S') =
      ((S'.sort.map fun j => ∑ i, A i j • cre R i).prod) vacuum := by
  rw [pure_eq_prod_cre_apply_vacuum]
  have h2 := congrArg (fun f : Operator ι R => f vacuum)
    (exp_mul_prod_cre L hAexp S'.sort)
  simpa [mul_apply_eq_comp, exp_apply_vacuum (R := R) (X := Xop L) (Xop_vacuum L)] using h2

end OneBody

/-! ### Anticommutation algebra of `multiCre` -/

omit [DecidableEq ι] in
lemma multiCre_add (v w : ι → R) : multiCre (v + w) = multiCre v + multiCre w := by
  simp only [multiCre, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => add_smul (v i) (w i) (cre R i)

omit [DecidableEq ι] in
lemma multiCre_smul (r : R) (v : ι → R) : multiCre (r • v) = r • multiCre v := by
  simp only [multiCre, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul]

noncomputable def multiCreₗ : (ι → R) →ₗ[R] Operator ι R where
  toFun := multiCre
  map_add' := multiCre_add
  map_smul' := multiCre_smul

omit [DecidableEq ι] in
@[simp]
lemma multiCreₗ_apply (v : ι → R) : multiCreₗ v = multiCre v := rfl

omit [DecidableEq ι] in
lemma multiCre_mul (v w : ι → R) :
    multiCre v * multiCre w = ∑ i, ∑ j, (v i * w j) • (cre R i * cre R j) := by
  simp only [multiCre]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_mul_assoc (v i) (cre R i) (w j • cre R j),
    Algebra.mul_smul_comm (w j) (cre R i) (cre R j), smul_smul]

omit [DecidableEq ι] in
lemma multiCre_anticomm (v w : ι → R) :
    multiCre v * multiCre w + multiCre w * multiCre v = 0 := by
  have hneg : ∀ i j : ι, cre R j * cre R i = -(cre R i * cre R j) := by
    intro i j
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact cre_cre
  calc multiCre v * multiCre w + multiCre w * multiCre v
      = (∑ i, ∑ j, (v i * w j) • (cre R i * cre R j))
          + (∑ i, ∑ j, (w i * v j) • (cre R i * cre R j)) := by
        rw [multiCre_mul, multiCre_mul]
    _ = (∑ i, ∑ j, (v i * w j) • (cre R i * cre R j))
          + (∑ j, ∑ i, (w i * v j) • (cre R i * cre R j)) := by
        nth_rw 2 [Finset.sum_comm]
    _ = ∑ i, ∑ j, ((v i * w j) • (cre R i * cre R j)
          + (w j * v i) • (cre R j * cre R i)) := by
        simp only [← Finset.sum_add_distrib]
    _ = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rw [mul_comm (w j) (v i), hneg j i, smul_neg]
        exact neg_add_cancel _

omit [DecidableEq ι] in
lemma multiCre_sq_zero (v : ι → R) : multiCre v * multiCre v = 0 := by
  have h := multiCre_anticomm v v
  have h' : (2 : R) • (multiCre v * multiCre v) = 0 := by
    rw [two_smul R (multiCre v * multiCre v), h]
  exact (smul_eq_zero.mp h').resolve_left (by norm_num)

omit [DecidableEq ι] in
lemma multiCreₗ_sq_zero (v : ι → R) : multiCreₗ v * multiCreₗ v = 0 := by
  simpa using multiCre_sq_zero v

/-! ### The alternating map `Fop` and its basis expansion -/

/-- The alternating multilinear map sending `v` to the product of the `multiCre (v i)`. -/
noncomputable def Fop (n : ℕ) : (ι → R) [⋀^Fin n]→ₗ[R] Operator ι R :=
  let Φ : ExteriorAlgebra R (ι → R) →ₐ[R] Operator ι R :=
    ExteriorAlgebra.lift R ⟨multiCreₗ, multiCreₗ_sq_zero⟩
  (Φ : ExteriorAlgebra R (ι → R) →ₗ[R] Operator ι R).compAlternatingMap
    (ExteriorAlgebra.ιMulti R n)

omit [DecidableEq ι] in
lemma Fop_apply (n : ℕ) (v : Fin n → (ι → R)) :
    Fop n v = (List.ofFn fun i => multiCre (v i)).prod := by
  calc Fop n v
      = (ExteriorAlgebra.lift R ⟨multiCreₗ, multiCreₗ_sq_zero⟩)
          ((List.ofFn fun i => ExteriorAlgebra.ι R (v i)).prod) := by
        rw [Fop, LinearMap.compAlternatingMap_apply, ExteriorAlgebra.ιMulti_apply]
        rfl
    _ = (List.ofFn fun i => multiCre (v i)).prod := by
        rw [map_list_prod, List.map_ofFn]
        congr 1
        apply congrArg List.ofFn
        funext i
        rw [Function.comp_apply, ExteriorAlgebra.lift_ι_apply]
        rfl

open Set in
/-- Expansion of an alternating map in the basis `b`: the coefficient of the basis vector
indexed by `s` is the determinant of the coordinates of `v` at `s`. -/
theorem AlternatingMap.apply_eq_sum_det
    {R M N I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {n : ℕ} [LinearOrder I] [Fintype I] [DecidableEq I]
    (b : Module.Basis I R M) (f : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) :
    f v = ∑ s : Set.powersetCard I n,
      (Matrix.of fun i j => b.coord (Set.powersetCard.ofFinEmbEquiv.symm s j) (v i)).det •
        f (fun i => b (Set.powersetCard.ofFinEmbEquiv.symm s i)) := by
  rw [← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti f v]
  rw [← Module.Basis.sum_repr (b.exteriorPower n) (exteriorPower.ιMulti R n v)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  congr 1
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

lemma multiCre_single (k : ι) : multiCre (Pi.single k (1 : R)) = cre R k := by
  simp only [multiCre, Pi.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    rw [if_neg hi]
    exact zero_smul_op (cre R i)
  · intro hk
    exact absurd (Finset.mem_univ k) hk

open Set in
lemma Fop_basis (n : ℕ) (s : Set.powersetCard ι n) :
    Fop n (fun i => Pi.basisFun R ι (Set.powersetCard.ofFinEmbEquiv.symm s i)) vacuum
      = pure (s : Finset ι) := by
  rw [Fop_apply]
  have hb : (fun i : Fin n => multiCre (Pi.basisFun R ι (Set.powersetCard.ofFinEmbEquiv.symm s i)))
      = fun i => cre R (Set.powersetCard.ofFinEmbEquiv.symm s i) := by
    funext i
    rw [Pi.basisFun_apply, multiCre_single]
  rw [hb]
  have hlist : List.ofFn (fun i : Fin n => Set.powersetCard.ofFinEmbEquiv.symm s i)
      = (s : Finset ι).sort := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply, List.ofFn_eq_map]
    exact Finset.listMap_orderEmbOfFin_finRange s.val s.prop
  rw [show (fun i : Fin n => cre R (Set.powersetCard.ofFinEmbEquiv.symm s i))
      = (cre R) ∘ (fun i : Fin n => Set.powersetCard.ofFinEmbEquiv.symm s i) from rfl,
    ← List.map_ofFn, hlist]
  exact (pure_eq_prod_cre_apply_vacuum _).symm

omit [Fintype ι] [DecidableEq ι] in
lemma orderEmbOfFin_eq_sort_get (s : Finset ι) {n : ℕ} (h : s.card = n) (i : Fin n) :
    s.orderEmbOfFin h i = s.sort.get (i.cast (by rw [Finset.length_sort, h])) := by
  rw [Finset.orderEmbOfFin_apply, List.get_eq_getElem]
  congr 1

/-! ### Evaluating the determinant against `overlapMatrix` -/

omit [Fintype ι] [DecidableEq ι] in
lemma det_orderEmb_eq_overlap (S S' : Finset ι) (h : S.card = S'.card) :
    (Matrix.of fun i j : Fin S'.card =>
        A (S.orderEmbOfFin h j) (S'.orderEmbOfFin rfl i)).det
      = (Matrix.of fun i j : Fin S.card =>
        A (S.sort.get (i.cast (by simp))) (S'.sort.get (j.cast (by simp_all)))).det := by
  let M2 : Matrix (Fin S.card) (Fin S.card) R :=
    Matrix.of fun i j => A (S.sort.get (i.cast (by simp))) (S'.sort.get (j.cast (by simp_all)))
  let N : Matrix (Fin S'.card) (Fin S'.card) R :=
    Matrix.of fun i j => A (S.orderEmbOfFin h j) (S'.orderEmbOfFin rfl i)
  have hN : Nᵀ = M2.submatrix (finCongr h.symm) (finCongr h.symm) := by
    ext i j
    simp only [Matrix.transpose_apply, N, M2, Matrix.submatrix_apply, Matrix.of_apply]
    rw [orderEmbOfFin_eq_sort_get (s := S) (n := S'.card) h i,
      orderEmbOfFin_eq_sort_get (s := S') (n := S'.card) rfl j]
    congr 2
  calc N.det = Nᵀ.det := (Matrix.det_transpose N).symm
    _ = (M2.submatrix (finCongr h.symm) (finCongr h.symm)).det := by rw [hN]
    _ = M2.det := Matrix.det_submatrix_equiv_self _ _

omit [Fintype ι] [DecidableEq ι] in
lemma overlapMatrix_apply_of_card_eq (S S' : Finset ι) (h : S.card = S'.card) :
    overlapMatrix A S S'
      = (Matrix.of fun i j : Fin S.card =>
          A (S.sort.get (i.cast (by simp))) (S'.sort.get (j.cast (by simp_all)))).det := by
  change (if h : S.card = S'.card then
      (Matrix.det fun i j : Fin S.card =>
        A (S.sort.get (i.cast (by simp))) (S'.sort.get (j.cast (by simp_all)))) else 0) = _
  rw [dif_pos h]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma overlapMatrix_apply_of_card_ne (S S' : Finset ι) (h : ¬ S.card = S'.card) :
    overlapMatrix A S S' = 0 := by
  change (if h : S.card = S'.card then
      (Matrix.det fun i j : Fin S.card =>
        A (S.sort.get (i.cast (by simp))) (S'.sort.get (j.cast (by simp_all)))) else 0) = 0
  rw [dif_neg h]

theorem overlapOperator_toMatrix : (overlapOperator hA).toMatrix' = overlapMatrix A := by
  ext S S'
  rw [LinearMap.toMatrix'_apply]
  rw [show (Pi.single S' (1 : R) : Finset ι → R) = pure S' from by
    ext s
    by_cases h : s = S'
    · simp [pure, h]
    · have h' : ¬ S' = s := fun hc => h hc.symm
      simp [pure, h, h']]
  change (exp (Xop hA.log) (pure S')) S = overlapMatrix A S S'
  rw [exp_pure (L := hA.log) (hAexp := hA.exists_log) S']
  let v : Fin S'.card → (ι → R) := fun a => fun i => A i (S'.orderEmbOfFin rfl a)
  have hlist : List.ofFn (fun a : Fin S'.card => S'.orderEmbOfFin rfl a) = S'.sort := by
    rw [List.ofFn_eq_map, Finset.listMap_orderEmbOfFin_finRange]
  have hprod : (List.ofFn fun a : Fin S'.card => multiCre (v a))
      = (S'.sort.map fun j => ∑ i, A i j • cre R i) := by
    rw [show (fun a : Fin S'.card => multiCre (v a))
        = (fun j => multiCre (fun i => A i j))
          ∘ (fun a : Fin S'.card => S'.orderEmbOfFin rfl a) from rfl]
    rw [← List.map_ofFn, hlist]
  rw [← hprod, ← Fop_apply]
  rw [AlternatingMap.apply_eq_sum_det (Pi.basisFun R ι) (Fop S'.card) v]
  simp only [sum_apply, smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ s : Set.powersetCard ι S'.card,
        (Matrix.of fun i j => (Pi.basisFun R ι).coord
            (Set.powersetCard.ofFinEmbEquiv.symm s j) (v i)).det
          * (Fop S'.card (fun i => Pi.basisFun R ι
            (Set.powersetCard.ofFinEmbEquiv.symm s i)) vacuum) S)
      = ∑ s : Set.powersetCard ι S'.card,
        (Matrix.of fun i j => (Pi.basisFun R ι).coord
            (Set.powersetCard.ofFinEmbEquiv.symm s j) (v i)).det
          * (if (s : Finset ι) = S then 1 else 0) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fop_basis]
    by_cases hs : (s : Finset ι) = S <;> simp [pure, hs]
  rw [hsum]
  by_cases h : S.card = S'.card
  · have hsingle : (∑ s : Set.powersetCard ι S'.card,
        (Matrix.of fun i j => (Pi.basisFun R ι).coord
            (Set.powersetCard.ofFinEmbEquiv.symm s j) (v i)).det
          * (if (s : Finset ι) = S then 1 else 0))
        = (Matrix.of fun i j : Fin S'.card =>
            A (S.orderEmbOfFin h j) (S'.orderEmbOfFin rfl i)).det := by
      rw [Finset.sum_eq_single (⟨S, h⟩ : Set.powersetCard ι S'.card)]
      · have hdet : (Matrix.of fun i j : Fin S'.card =>
            (Pi.basisFun R ι).coord
              (Set.powersetCard.ofFinEmbEquiv.symm
                (⟨S, h⟩ : Set.powersetCard ι S'.card) j) (v i))
            = (Matrix.of fun i j : Fin S'.card =>
                A (S.orderEmbOfFin h j) (S'.orderEmbOfFin rfl i)) := by
          ext i j
          change (Pi.basisFun R ι).coord
              (Set.powersetCard.ofFinEmbEquiv.symm
                (⟨S, h⟩ : Set.powersetCard ι S'.card) j) (v i)
            = A (S.orderEmbOfFin h j) (S'.orderEmbOfFin rfl i)
          rw [Module.Basis.coord_apply, Pi.basisFun_repr,
            Set.powersetCard.ofFinEmbEquiv_symm_apply]
        rw [hdet]
        simp
      · intro s _ hs
        have hne : (s : Finset ι) ≠ S := fun hval => hs (Subtype.ext hval)
        rw [if_neg hne, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsingle]
    exact (det_orderEmb_eq_overlap S S' h).trans (overlapMatrix_apply_of_card_eq S S' h).symm
  · have hsingle : (∑ s : Set.powersetCard ι S'.card,
        (Matrix.of fun i j => (Pi.basisFun R ι).coord
            (Set.powersetCard.ofFinEmbEquiv.symm s j) (v i)).det
          * (if (s : Finset ι) = S then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      have hne : (s : Finset ι) ≠ S := by
        intro hval
        exact h (by rw [← hval]; exact s.prop)
      rw [if_neg hne, mul_zero]
    rw [hsingle, overlapMatrix_apply_of_card_ne S S' h]

end Overlap

end Fermion
