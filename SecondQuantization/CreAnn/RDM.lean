import SecondQuantization.CreAnn.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Permutation

namespace Fermion

open scoped BigOperators Matrix

variable {α R : Type} [Fintype α] [LinearOrder α] [RCLike R]

def particleNumber : Operator α R := ∑ ι : α, cre R ι * ann R ι

def OneRDM (x : Finset α → R) : Matrix α α R :=
  Matrix.of fun i j ↦ x ⬝ᵥ (cre R i * ann R j) x

def IsOneRDM (n : ℕ) (M : Matrix α α R) : Prop :=
  ∃ x : Finset α → R,
    x ⬝ᵥ x = 1 ∧ particleNumber x = n • x ∧ M = OneRDM x

structure BorlandDennis (M : Matrix (Fin 6) (Fin 6) ℝ) (hM : M.IsHermitian) : Prop where
  nonneg : ∀ i, 0 ≤ hM.eigenvalues₀ i
  le_one : ∀ i, hM.eigenvalues₀ i ≤ 1
  sum_0_5 : hM.eigenvalues₀ 0 + hM.eigenvalues₀ 5 = 1
  sum_1_4 : hM.eigenvalues₀ 1 + hM.eigenvalues₀ 4 = 1
  sum_2_3 : hM.eigenvalues₀ 2 + hM.eigenvalues₀ 3 = 1
  ineq : hM.eigenvalues₀ 3 ≤ hM.eigenvalues₀ 4 + hM.eigenvalues₀ 5

theorem Borland_Dennis_1972 (M : Matrix (Fin 6) (Fin 6) ℝ) (hM : M.IsHermitian) :
    IsOneRDM 3 M ↔ BorlandDennis M hM := sorry

end Fermion
