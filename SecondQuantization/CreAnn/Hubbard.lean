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

/-- `nextNearestNeighborHopping` with the creation operator distributed over the sum of
annihilators. -/
def nnnhDistrib [NeZero Nx] [NeZero Ny] : Operator (Index Nx Ny) R :=
  ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
      (cre R ⟨σ, i, j⟩ * ann R ⟨σ, i + 1, j + 1⟩
        + cre R ⟨σ, i, j⟩ * ann R ⟨σ, i + 1, j - 1⟩
        + cre R ⟨σ, i, j⟩ * ann R ⟨σ, i - 1, j + 1⟩
        + cre R ⟨σ, i, j⟩ * ann R ⟨σ, i - 1, j - 1⟩)

/-- The termwise Hermitian conjugate of `nnnhDistrib` (before reindexing). -/
def nnnhAdj [NeZero Nx] [NeZero Ny] : Operator (Index Nx Ny) R :=
  ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
      (cre R ⟨σ, i + 1, j + 1⟩ * ann R ⟨σ, i, j⟩
        + cre R ⟨σ, i + 1, j - 1⟩ * ann R ⟨σ, i, j⟩
        + cre R ⟨σ, i - 1, j + 1⟩ * ann R ⟨σ, i, j⟩
        + cre R ⟨σ, i - 1, j - 1⟩ * ann R ⟨σ, i, j⟩)

theorem nextNearestNeighborHopping_eq_nnnhDistrib [NeZero Nx] [NeZero Ny] :
    nextNearestNeighborHopping R Nx Ny = nnnhDistrib R Nx Ny := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  simp only [mul_add]

/-- The termwise Hermitian conjugate of `nnnhDistrib` is `nnnhAdj`, as matrices. -/
theorem nnnhDistrib_conjTranspose [NeZero Nx] [NeZero Ny] :
    (nnnhDistrib R Nx Ny).toMatrix'.conjTranspose = (nnnhAdj R Nx Ny).toMatrix' := by
  simp only [nnnhDistrib, nnnhAdj, toMatrix'_sum, toMatrix'_add, toMatrix'_mul,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    cre_conjTranspose, ann_conjTranspose]

/-- Reindexing the torus along both axes. Each direction is a cyclic shift, so a simultaneous
reindex of `i` and `j` by `±1` moves the offset from the creation to the annihilation operator. -/
private lemma reindex_pp [NeZero Nx] [NeZero Ny] :
    (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i + 1, j + 1⟩ * ann R ⟨σ, i, j⟩ : Operator (Index Nx Ny) R)
      = ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i, j⟩ * ann R ⟨σ, i - 1, j - 1⟩ := by
  apply Fintype.sum_equiv (Equiv.addRight 1)
  intro i
  apply Fintype.sum_equiv (Equiv.addRight 1)
  intro j
  simp

private lemma reindex_pm [NeZero Nx] [NeZero Ny] :
    (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i + 1, j - 1⟩ * ann R ⟨σ, i, j⟩ : Operator (Index Nx Ny) R)
      = ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i, j⟩ * ann R ⟨σ, i - 1, j + 1⟩ := by
  apply Fintype.sum_equiv (Equiv.addRight 1)
  intro i
  apply Fintype.sum_equiv (Equiv.addRight 1).symm
  intro j
  simp [sub_eq_add_neg]

private lemma reindex_mp [NeZero Nx] [NeZero Ny] :
    (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i - 1, j + 1⟩ * ann R ⟨σ, i, j⟩ : Operator (Index Nx Ny) R)
      = ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i, j⟩ * ann R ⟨σ, i + 1, j - 1⟩ := by
  apply Fintype.sum_equiv (Equiv.addRight 1).symm
  intro i
  apply Fintype.sum_equiv (Equiv.addRight 1)
  intro j
  simp [sub_eq_add_neg]

private lemma reindex_mm [NeZero Nx] [NeZero Ny] :
    (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i - 1, j - 1⟩ * ann R ⟨σ, i, j⟩ : Operator (Index Nx Ny) R)
      = ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
        cre R ⟨σ, i, j⟩ * ann R ⟨σ, i + 1, j + 1⟩ := by
  apply Fintype.sum_equiv (Equiv.addRight 1).symm
  intro i
  apply Fintype.sum_equiv (Equiv.addRight 1).symm
  intro j
  simp [sub_eq_add_neg]

theorem nnnhAdj_eq_nnnhDistrib [NeZero Nx] [NeZero Ny] :
    nnnhAdj R Nx Ny = nnnhDistrib R Nx Ny := by
  rw [nnnhAdj, nnnhDistrib]
  simp only [Finset.sum_add_distrib]
  rw [reindex_pp R Nx Ny, reindex_pm R Nx Ny,
      reindex_mp R Nx Ny, reindex_mm R Nx Ny]
  abel

theorem nextNearestNeighborHopping_hermition [NeZero Nx] [NeZero Ny] :
    (nextNearestNeighborHopping R Nx Ny).toMatrix'.IsHermitian := by
  rw [Matrix.IsHermitian, nextNearestNeighborHopping_eq_nnnhDistrib, nnnhDistrib_conjTranspose,
    nnnhAdj_eq_nnnhDistrib]

/-- The termwise Hermitian conjugate of `interation` (before commuting the spin sectors). -/
def interationAdj : Operator (Index Nx Ny) R :=
  ∑ i : Fin Nx, ∑ j : Fin Ny,
    cre R ⟨false, i, j⟩ * ann R ⟨false, i, j⟩ * cre R ⟨true, i, j⟩ * ann R ⟨true, i, j⟩

theorem interation_conjTranspose :
    (interation R Nx Ny).toMatrix'.conjTranspose = (interationAdj R Nx Ny).toMatrix' := by
  simp only [interation, interationAdj, toMatrix'_sum, toMatrix'_mul, mul_assoc,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    cre_conjTranspose, ann_conjTranspose]

/-- Number operators `cre x * ann x` at distinct indices commute. -/
private lemma number_commute {x y : Index Nx Ny} (h : x ≠ y) :
    cre R x * ann R x * cre R y * ann R y = cre R y * ann R y * cre R x * ann R x := by
  have hcc : cre R x * cre R y = -(cre R y * cre R x) := by
    rw [← add_eq_zero_iff_eq_neg, cre_cre]
  have haa : ann R x * ann R y = -(ann R y * ann R x) := by
    rw [← add_eq_zero_iff_eq_neg, ann_ann]
  have hca : cre R x * ann R y = -(ann R y * cre R x) := by
    rw [← add_eq_zero_iff_eq_neg, cre_ann, if_neg h]
  have hac : ann R x * cre R y = -(cre R y * ann R x) := by
    rw [← add_eq_zero_iff_eq_neg', cre_ann (x := y) (y := x), if_neg (Ne.symm h)]
  calc cre R x * ann R x * cre R y * ann R y
      = -(cre R x * cre R y * ann R x * ann R y) := by
        rw [mul_assoc (cre R x) (ann R x) (cre R y), hac]; noncomm_ring
    _ = cre R y * cre R x * ann R x * ann R y := by
        rw [hcc]; noncomm_ring
    _ = -(cre R y * cre R x * ann R y * ann R x) := by
        rw [mul_assoc (cre R y * cre R x) (ann R x) (ann R y), haa]; noncomm_ring
    _ = cre R y * ann R y * cre R x * ann R x := by
        rw [mul_assoc (cre R y) (cre R x) (ann R y), hca]; noncomm_ring

theorem interationAdj_eq_interation : interationAdj R Nx Ny = interation R Nx Ny := by
  rw [interationAdj, interation]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply number_commute
  intro h; cases h

theorem interation_hermition [NeZero Nx] [NeZero Ny] :
    (interation R Nx Ny).toMatrix'.IsHermitian := by
  rw [Matrix.IsHermitian, interation_conjTranspose, interationAdj_eq_interation]

private theorem toMatrix'_sub (f g : Operator (Index Nx Ny) R) :
    (f - g).toMatrix' = f.toMatrix' - g.toMatrix' := by
  ext i j; simp [LinearMap.toMatrix'_apply]

private theorem toMatrix'_neg (f : Operator (Index Nx Ny) R) :
    (-f).toMatrix' = -f.toMatrix' := by
  ext i j; simp [LinearMap.toMatrix'_apply]

private theorem toMatrix'_smul (c : R) (f : Operator (Index Nx Ny) R) :
    (c • f).toMatrix' = c • f.toMatrix' := by
  ext i j; simp [LinearMap.toMatrix'_apply]

theorem hamiltonian_hermition [NeZero Nx] [NeZero Ny] (t t' U : ℝ) :
    (hamiltonian R Nx Ny t t' U).toMatrix'.IsHermitian := by
  have hnnh : (nearestNeighborHopping R Nx Ny).toMatrix'.conjTranspose
      = (nearestNeighborHopping R Nx Ny).toMatrix' := nearestNeighborHopping_hermition R Nx Ny
  have hnnnh : (nextNearestNeighborHopping R Nx Ny).toMatrix'.conjTranspose
      = (nextNearestNeighborHopping R Nx Ny).toMatrix' :=
    nextNearestNeighborHopping_hermition R Nx Ny
  have hint : (interation R Nx Ny).toMatrix'.conjTranspose
      = (interation R Nx Ny).toMatrix' := interation_hermition R Nx Ny
  rw [Matrix.IsHermitian, hamiltonian]
  simp only [neg_smul, toMatrix'_add, toMatrix'_sub, toMatrix'_neg, toMatrix'_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_smul, hnnh, hnnnh, hint]
  simp [RCLike.conj_ofReal]


end Hubbard
