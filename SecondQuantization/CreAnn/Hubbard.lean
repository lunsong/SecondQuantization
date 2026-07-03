import SecondQuantization.CreAnn.Basic
import Mathlib.Order.PiLex

-- The reindexing tactics unfold the `Lex`-wrapped index type, which is expensive for the unifier.
set_option linter.style.setOption false

namespace Hubbard

open Fermion

variable {α : Type} [LinearOrder α] [Fintype α]
  (R : Type) [RCLike R] (Nx Ny : ℕ)

abbrev Index : Type := Lex (Bool × Lex (Fin Nx × Fin Ny))

def nearestNeighborHopping [NeZero Nx] [NeZero Ny] : Operator (Index Nx Ny) R :=
  ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
    cre R ⟨σ, i, j⟩ * (ann R ⟨σ, i + 1, j⟩ + ann R ⟨σ, i - 1, j⟩
                     + ann R ⟨σ, i, j + 1⟩ + ann R ⟨σ, i, j - 1⟩)

def nextNearestNeighborHopping [NeZero Nx] [NeZero Ny] : Operator (Index Nx Ny) R :=
  ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
    cre R ⟨σ, i, j⟩ * (ann R ⟨σ, i + 1, j + 1⟩ + ann R ⟨σ, i + 1, j - 1⟩
                     + ann R ⟨σ, i - 1, j + 1⟩ + ann R ⟨σ, i - 1, j - 1⟩)

def interation : Operator (Index Nx Ny) R :=
  ∑ i : Fin Nx, ∑ j : Fin Ny,
    cre R ⟨true, i, j⟩ * ann R ⟨true, i, j⟩ * cre R ⟨false, i, j⟩ * ann R ⟨false, i, j⟩

def hamiltonian (t t' U : R) [NeZero Nx] [NeZero Ny] : Operator (Index Nx Ny) R :=
  - t • nearestNeighborHopping R Nx Ny
  - t' • nextNearestNeighborHopping R Nx Ny
  + U • interation R Nx Ny

/-- `nearestNeighborHopping` with the creation operator distributed over the sum of annihilators. -/
def nnhDistrib [NeZero Nx] [NeZero Ny] : Operator (Index Nx Ny) R :=
  ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
      (cre R ⟨σ, i, j⟩ * ann R ⟨σ, i + 1, j⟩
        + cre R ⟨σ, i, j⟩ * ann R ⟨σ, i - 1, j⟩
        + cre R ⟨σ, i, j⟩ * ann R ⟨σ, i, j + 1⟩
        + cre R ⟨σ, i, j⟩ * ann R ⟨σ, i, j - 1⟩)

/-- The operator obtained from `nnhDistrib` by swapping the creation and annihilation operators in
each summand (i.e. the termwise Hermitian conjugate, before reindexing). -/
def nnhAdj [NeZero Nx] [NeZero Ny] : Operator (Index Nx Ny) R :=
  ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
      (cre R ⟨σ, i + 1, j⟩ * ann R ⟨σ, i, j⟩
        + cre R ⟨σ, i - 1, j⟩ * ann R ⟨σ, i, j⟩
        + cre R ⟨σ, i, j + 1⟩ * ann R ⟨σ, i, j⟩
        + cre R ⟨σ, i, j - 1⟩ * ann R ⟨σ, i, j⟩)

private theorem toMatrix'_mul (f g : Operator (Index Nx Ny) R) :
    (f * g).toMatrix' = f.toMatrix' * g.toMatrix' := by
  have h : (↑(f * g) : (Finset (Index Nx Ny) → R) →ₗ[R] Finset (Index Nx Ny) → R) = ↑f * ↑g :=
    ContinuousLinearMap.toLinearMapRingHom.map_mul f g
  rw [h, LinearMap.toMatrix'_mul]

private theorem toMatrix'_add (f g : Operator (Index Nx Ny) R) :
    (f + g).toMatrix' = f.toMatrix' + g.toMatrix' := by
  have h : (↑(f + g) : (Finset (Index Nx Ny) → R) →ₗ[R] Finset (Index Nx Ny) → R) = ↑f + ↑g :=
    ContinuousLinearMap.toLinearMapRingHom.map_add f g
  rw [h, LinearMap.toMatrix'.map_add]

private theorem toMatrix'_sum {ι : Type*} (s : Finset ι)
    (F : ι → Operator (Index Nx Ny) R) :
    (∑ a ∈ s, F a).toMatrix' = ∑ a ∈ s, (F a).toMatrix' := by
  have h : (↑(∑ a ∈ s, F a) :
        (Finset (Index Nx Ny) → R) →ₗ[R] Finset (Index Nx Ny) → R) = ∑ a ∈ s, ↑(F a) :=
    ContinuousLinearMap.coe_sum s F
  rw [h]
  exact map_sum (g := LinearMap.toMatrix')
    (f := fun a => (↑(F a) : (Finset (Index Nx Ny) → R) →ₗ[R] Finset (Index Nx Ny) → R)) s

private theorem cre_conjTranspose (x : Index Nx Ny) :
    (cre R x).toMatrix'.conjTranspose = (ann R x).toMatrix' :=
  (cre_adj (a := x)).symm

private theorem ann_conjTranspose (x : Index Nx Ny) :
    (ann R x).toMatrix'.conjTranspose = (cre R x).toMatrix' := by
  rw [cre_adj (a := x), Matrix.conjTranspose_conjTranspose]

theorem nearestNeighborHopping_eq_nnhDistrib [NeZero Nx] [NeZero Ny] :
    nearestNeighborHopping R Nx Ny = nnhDistrib R Nx Ny := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  simp only [mul_add]

/-- The termwise Hermitian conjugate of `nnhDistrib` is `nnhAdj`, as matrices. -/
theorem nnhDistrib_conjTranspose [NeZero Nx] [NeZero Ny] :
    (nnhDistrib R Nx Ny).toMatrix'.conjTranspose = (nnhAdj R Nx Ny).toMatrix' := by
  simp only [nnhDistrib, nnhAdj, toMatrix'_sum, toMatrix'_add, toMatrix'_mul,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    cre_conjTranspose, ann_conjTranspose]

/-- Reindexing the torus: `∑ i j σ, cre (i+1) * ann i = ∑ i j σ, cre i * ann (i-1)`. -/
private lemma reindex_succ_i [NeZero Nx] [NeZero Ny] :
    (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i + 1, j⟩ * ann R ⟨σ, i, j⟩ : Operator (Index Nx Ny) R)
      = ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i, j⟩ * ann R ⟨σ, i - 1, j⟩ := by
  apply Finset.sum_equiv (Equiv.addRight 1) <;> simp

private lemma reindex_pred_i [NeZero Nx] [NeZero Ny] :
    (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i, j⟩ * ann R ⟨σ, i + 1, j⟩ : Operator (Index Nx Ny) R)
      = ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i - 1, j⟩ * ann R ⟨σ, i, j⟩ := by
  apply Finset.sum_equiv (Equiv.addRight 1) <;> simp


private lemma reindex_succ_j [NeZero Nx] [NeZero Ny] :
    (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i, j + 1⟩ * ann R ⟨σ, i, j⟩ : Operator (Index Nx Ny) R)
      = ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i, j⟩ * ann R ⟨σ, i, j - 1⟩ := by
  congr
  ext1  i
  apply Finset.sum_equiv (Equiv.addRight 1) <;> simp

private lemma reindex_pred_j [NeZero Nx] [NeZero Ny] :
    (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i, j⟩ * ann R ⟨σ, i, j + 1⟩ : Operator (Index Nx Ny) R)
      = ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i, j - 1⟩ * ann R ⟨σ, i, j⟩ := by
  congr
  ext1  i
  apply Finset.sum_equiv (Equiv.addRight 1) <;> simp

theorem nnhAdj_eq_nnhDistrib [NeZero Nx] [NeZero Ny] : nnhAdj R Nx Ny = nnhDistrib R Nx Ny := by
  rw [nnhAdj, nnhDistrib]
  simp only [Finset.sum_add_distrib]
  rw [reindex_succ_i R Nx Ny, ← reindex_pred_i R Nx Ny,
      reindex_succ_j R Nx Ny, ← reindex_pred_j R Nx Ny]
  abel

theorem nearestNeighborHopping_hermition [NeZero Nx] [NeZero Ny] :
    (nearestNeighborHopping R Nx Ny).toMatrix'.IsHermitian := by
  rw [Matrix.IsHermitian, nearestNeighborHopping_eq_nnhDistrib, nnhDistrib_conjTranspose,
    nnhAdj_eq_nnhDistrib]

theorem nextNearestNeighborHopping_hermition [NeZero Nx] [NeZero Ny] :
    (nextNearestNeighborHopping R Nx Ny).toMatrix'.IsHermitian := by
  sorry

theorem interation_hermition [NeZero Nx] [NeZero Ny] :
    (interation R Nx Ny).toMatrix'.IsHermitian := by
  sorry

theorem hamiltonian_hermition [NeZero Nx] [NeZero Ny] (t t' U : ℝ) :
    (hamiltonian R Nx Ny t t' U).toMatrix'.IsHermitian := by
  sorry


end Hubbard
