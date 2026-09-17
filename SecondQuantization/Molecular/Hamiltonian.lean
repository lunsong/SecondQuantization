import SecondQuantization.CreAnn.Overlap
import SecondQuantization.GTO.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The molecular electronic Hamiltonian in second quantization

This file assembles the non-relativistic electronic Hamiltonian of a molecule in second
quantization from the Gaussian-type-orbital integrals of the `GTO` files.

Fix a finite **orthonormal** spin-orbital basis `χ : ι → ℝ³ → ℝ` (`Orthonormal χ`) and write

* `h p q = GTO.coreHamiltonian Z C (χ p) (χ q)` for the one-electron integrals (kinetic energy
  plus nuclear attraction), and
* `(p q | r s) = GTO.electronRepulsion (χ p) (χ q) (χ r) (χ s)`, i.e.
  `∫∫ χ_p(x₁) χ_q(x₁) (1/‖x₁ - x₂‖) χ_r(x₂) χ_s(x₂)` in chemists' notation, for the
  two-electron repulsion integrals.

The second-quantized Hamiltonian is then

`H = ∑_{p q} h_{p q} a_p† a_q + ½ ∑_{p q r s} (p q | r s) a_p† a_r† a_s a_q`.

The pairing `(p q | r s) a_p† a_r† a_s a_q` of the two-electron term is what makes the
Hermiticity of `H` follow from the within-pair symmetries `(p q | r s) = (q p | r s)` and
`(p q | r s) = (p q | s r)`, which hold pointwise in the integrand and hence need no Fubini
argument, together with the Hermiticity of the core matrix.

The operators `Fermion.cre`/`Fermion.ann` satisfy the canonical anticommutation relations, i.e.
they are creation/annihilation operators with respect to an orthonormal basis. Gaussian-type
orbital bases are *not* orthonormal (`overlapMatrix χ ≠ 1`), so `molecularHamiltonian` is the
Hamiltonian in the orthonormalized (molecular-orbital) basis; the AO overlap is carried by
`overlapMatrix`/`Fermion.overlapOperator` and is removed by the SCF/Löwdin transformation.

## Main definitions

* `Molecular.oneBodyOp` — the one-electron part `∑ h_{p q} a_p† a_q`.
* `Molecular.twoBodyOp` — the two-electron part `½ ∑ g_{p q r s} a_p† a_r† a_s a_q`.
* `Molecular.hamiltonianOp` — the full Hamiltonian operator.
* `Molecular.hamiltonianMatrix` — its matrix in the occupation-number (`pure S`) basis.
* `Molecular.coreHamiltonianMatrix`, `Molecular.eriTensor` — the GTO integral matrices.
* `Molecular.molecularHamiltonian` — the Hamiltonian of a molecular GTO basis.

## Main results

* `Molecular.hamiltonianOp_isHermitian` — the Hamiltonian matrix is Hermitian whenever the
  core matrix is and the two-electron integrals are real-symmetric within pairs.
* `Molecular.molecularHamiltonian_isHermitian` — the molecular Hamiltonian over a GTO basis is
  Hermitian, using `GTO.coreHamiltonian_comm`, `GTO.electronRepulsion_swap_12` and
  `GTO.electronRepulsion_swap_34`.
-/

namespace Molecular

open Fermion GTO

variable {ι R : Type} [Fintype ι] [LinearOrder ι] [RCLike R]

/-! ## The second-quantized Hamiltonian -/

/-- The one-electron part `∑_{p q} h_{p q} a_p† a_q` of the Hamiltonian. -/
noncomputable def oneBodyOp (h : Matrix ι ι R) : Operator ι R :=
  ∑ p, ∑ q, h p q • (cre R p * ann R q)

/-- The two-electron part `½ ∑_{p q r s} g_{p q r s} a_p† a_r† a_s a_q` of the Hamiltonian.

The index convention is chemists' notation: `g p q r s = (p q | r s)` pairs the first two
indices with the first electron and the last two with the second. -/
noncomputable def twoBodyOp (g : ι → ι → ι → ι → R) : Operator ι R :=
  (1 / 2 : R) • ∑ p, ∑ q, ∑ r, ∑ s, g p q r s • (cre R p * cre R r * ann R s * ann R q)

/-- The second-quantized Hamiltonian with one-electron integrals `h` and two-electron integrals
`g`. -/
noncomputable def hamiltonianOp (h : Matrix ι ι R) (g : ι → ι → ι → ι → R) : Operator ι R :=
  oneBodyOp h + twoBodyOp g

/-- The Hamiltonian matrix in the occupation-number basis: `hamiltonianMatrix h g S S'` is the
matrix element `⟨S|H|S'⟩` between the Slater determinants indexed by the finsets `S`, `S'`. -/
noncomputable def hamiltonianMatrix (h : Matrix ι ι R) (g : ι → ι → ι → ι → R) :
    Matrix (Finset ι) (Finset ι) R :=
  (hamiltonianOp h g).toMatrix'

/-- The one-body operator is the operator `Xop` of `CreAnn.Overlap`. -/
theorem oneBodyOp_eq_Xop (h : Matrix ι ι R) : oneBodyOp h = Xop h := rfl

/-- The one-body operator commutes with a creation operator up to the matrix column. -/
theorem oneBodyOp_comm_cre (h : Matrix ι ι R) (k : ι) :
    oneBodyOp h * cre R k - cre R k * oneBodyOp h = ∑ i, h i k • cre R i :=
  Xop_comm_cre h k

/-- The one-body operator annihilates the vacuum. -/
theorem oneBodyOp_vacuum (h : Matrix ι ι R) : oneBodyOp h vacuum = 0 :=
  Xop_vacuum h

/-- The two-body operator annihilates the vacuum, since it contains two annihilation
operators. -/
theorem twoBodyOp_vacuum (g : ι → ι → ι → ι → R) : twoBodyOp g vacuum = 0 := by
  simp [twoBodyOp, mul_apply_eq_comp]

/-- The Hamiltonian annihilates the vacuum. -/
theorem hamiltonianOp_vacuum (h : Matrix ι ι R) (g : ι → ι → ι → ι → R) :
    hamiltonianOp h g vacuum = 0 := by
  simp [hamiltonianOp, oneBodyOp_vacuum, twoBodyOp_vacuum]

omit [Fintype ι] in
/-- The occupation-number basis vector `pure S` is the standard basis vector `Pi.single S 1`. -/
private theorem pi_single_eq_pure (S' : Finset ι) :
    (Pi.single S' (1 : R) : Finset ι → R) = Fermion.pure S' := by
  ext s
  by_cases hs : s = S'
  · subst hs
    simp [Fermion.pure]
  · have hs' : ¬ S' = s := fun h => hs h.symm
    simp [Fermion.pure, hs']

/-- On the occupation-number basis, the Hamiltonian matrix is the operator applied to `pure S'`
and evaluated at `S`. -/
theorem hamiltonianMatrix_apply (h : Matrix ι ι R) (g : ι → ι → ι → ι → R)
    (S S' : Finset ι) :
    hamiltonianMatrix h g S S' = hamiltonianOp h g (Fermion.pure S') S := by
  rw [hamiltonianMatrix, LinearMap.toMatrix'_apply]
  exact congrArg (fun v : Finset ι → R => hamiltonianOp h g v S) (pi_single_eq_pure S')

/-! ## Hermiticity

The conjugate transpose of an operator matrix is computed on the monomials using
`Fermion.cre_adj`. The only nontrivial step is the reindexing of the double (resp. quadruple)
sum in the one-body (resp. two-body) term, which is handled by `sum_pair_swap` and
`sum_quad_swap` below. -/

private theorem toMatrix'_mul (f g : Operator ι R) :
    (f * g).toMatrix' = f.toMatrix' * g.toMatrix' := by
  have h : (↑(f * g) : (Finset ι → R) →ₗ[R] Finset ι → R) = ↑f * ↑g :=
    ContinuousLinearMap.toLinearMapRingHom.map_mul f g
  rw [h, LinearMap.toMatrix'_mul]

private theorem toMatrix'_add (f g : Operator ι R) :
    (f + g).toMatrix' = f.toMatrix' + g.toMatrix' := by
  have h : (↑(f + g) : (Finset ι → R) →ₗ[R] Finset ι → R) = ↑f + ↑g :=
    ContinuousLinearMap.toLinearMapRingHom.map_add f g
  rw [h, LinearMap.toMatrix'.map_add]

private theorem toMatrix'_smul (c : R) (f : Operator ι R) :
    (c • f).toMatrix' = c • f.toMatrix' := by
  ext i j
  simp [LinearMap.toMatrix'_apply]

private theorem toMatrix'_sum {β : Type*} (s : Finset β) (F : β → Operator ι R) :
    (∑ b ∈ s, F b).toMatrix' = ∑ b ∈ s, (F b).toMatrix' := by
  have h : (↑(∑ b ∈ s, F b) :
      (Finset ι → R) →ₗ[R] Finset ι → R) = ∑ b ∈ s, ↑(F b) :=
    ContinuousLinearMap.toLinearMap_sum s F
  rw [h]
  exact map_sum (g := LinearMap.toMatrix')
    (f := fun b => (↑(F b) : (Finset ι → R) →ₗ[R] Finset ι → R)) s

/-- The conjugate transpose of a creation operator matrix is the annihilation operator matrix,
and conversely. -/
private theorem cre_conjTranspose (x : ι) :
    (cre R x).toMatrix'.conjTranspose = (ann R x).toMatrix' :=
  (cre_adj (a := x)).symm

private theorem ann_conjTranspose (x : ι) :
    (ann R x).toMatrix'.conjTranspose = (cre R x).toMatrix' := by
  rw [cre_adj, Matrix.conjTranspose_conjTranspose]

private theorem cre_mul_ann_conjTranspose (p q : ι) :
    ((cre R p * ann R q).toMatrix').conjTranspose = (cre R q * ann R p).toMatrix' := by
  rw [toMatrix'_mul, Matrix.conjTranspose_mul, ann_conjTranspose, cre_conjTranspose,
    ← toMatrix'_mul]

private theorem cre_cre_ann_ann_conjTranspose (p q r s : ι) :
    ((cre R p * cre R q * ann R s * ann R r).toMatrix').conjTranspose
      = (cre R r * cre R s * ann R q * ann R p).toMatrix' := by
  have h₁ : (cre R p * cre R q * ann R s * ann R r).toMatrix'
      = (cre R p).toMatrix' * (cre R q).toMatrix' * (ann R s).toMatrix' *
          (ann R r).toMatrix' := by
    rw [toMatrix'_mul, toMatrix'_mul, toMatrix'_mul]
  have h₂ : (cre R r * cre R s * ann R q * ann R p).toMatrix'
      = (cre R r).toMatrix' * (cre R s).toMatrix' * (ann R q).toMatrix' *
          (ann R p).toMatrix' := by
    rw [toMatrix'_mul, toMatrix'_mul, toMatrix'_mul]
  rw [h₁, h₂, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ann_conjTranspose, ann_conjTranspose, cre_conjTranspose, cre_conjTranspose]
  simp only [mul_assoc]

omit [LinearOrder ι] in
/-- Reindexing a double sum by the swap of its two variables. -/
private theorem sum_pair_swap {β : Type*} [AddCommMonoid β] (F : ι → ι → β) :
    (∑ p, ∑ q, F p q) = ∑ p, ∑ q, F q p := by
  conv_lhs => rw [Finset.sum_comm]

omit [LinearOrder ι] in
/-- Reindexing a quadruple sum by the simultaneous swaps `p ↔ q` and `r ↔ s`. -/
private theorem sum_quad_swap {β : Type*} [AddCommMonoid β] (F : ι → ι → ι → ι → β) :
    (∑ p, ∑ q, ∑ r, ∑ s, F p q r s) = ∑ p, ∑ q, ∑ r, ∑ s, F q p s r := by
  conv_lhs => rw [Finset.sum_comm]
  rw [show (∑ q, ∑ p, ∑ r, ∑ s, F p q r s) = ∑ q, ∑ p, ∑ s, ∑ r, F p q r s from
    Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm]

/-- Conjugate transpose of the one-body operator: it is the one-body operator of the conjugate
transpose matrix. -/
theorem oneBodyOp_toMatrix_conjTranspose (h : Matrix ι ι R) :
    (oneBodyOp h).toMatrix'.conjTranspose = (oneBodyOp h.conjTranspose).toMatrix' := by
  simp only [oneBodyOp, toMatrix'_sum, toMatrix'_smul, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, cre_mul_ann_conjTranspose, Matrix.conjTranspose_apply]
  exact sum_pair_swap fun p q =>
    star (h p q) • (cre R q * ann R p).toMatrix'

/-- Conjugate transpose of the two-body operator: it is the two-body operator of the tensor with
the pairs of indices and the individual indices within each pair exchanged. -/
theorem twoBodyOp_toMatrix_conjTranspose (g : ι → ι → ι → ι → R) :
    (twoBodyOp g).toMatrix'.conjTranspose
      = (twoBodyOp fun p q r s => star (g q p s r)).toMatrix' := by
  simp only [twoBodyOp, toMatrix'_sum, toMatrix'_smul, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, cre_cre_ann_ann_conjTranspose]
  have h2 : star (1 / 2 : R) = (1 / 2 : R) := by simp
  rw [h2]
  congr 1
  exact sum_quad_swap fun p q r s =>
    star (g p q r s) • (cre R q * cre R s * ann R r * ann R p).toMatrix'

/-- The one-body operator is Hermitian when its integral matrix is. -/
theorem oneBodyOp_isHermitian (h : Matrix ι ι R) (hh : h.IsHermitian) :
    (oneBodyOp h).toMatrix'.IsHermitian := by
  rw [Matrix.IsHermitian, oneBodyOp_toMatrix_conjTranspose, hh]

/-- The two-body operator is Hermitian when its integral tensor is invariant under exchanging
the two pairs of indices and swapping the indices within each pair. -/
theorem twoBodyOp_isHermitian (g : ι → ι → ι → ι → R)
    (hg : ∀ p q r s, g p q r s = star (g q p s r)) :
    (twoBodyOp g).toMatrix'.IsHermitian := by
  rw [Matrix.IsHermitian, twoBodyOp_toMatrix_conjTranspose,
    show (fun p q r s => star (g q p s r)) = g from
      funext fun p => funext fun q => funext fun r => funext fun s => (hg p q r s).symm]

/-- The Hamiltonian matrix is Hermitian when the core matrix is and the two-electron integrals
are invariant under exchanging the index pairs and swapping within each pair. -/
theorem hamiltonianOp_isHermitian (h : Matrix ι ι R) (g : ι → ι → ι → ι → R)
    (hh : h.IsHermitian) (hg : ∀ p q r s, g p q r s = star (g q p s r)) :
    (hamiltonianOp h g).toMatrix'.IsHermitian := by
  rw [Matrix.IsHermitian, hamiltonianOp, toMatrix'_add, Matrix.conjTranspose_add,
    oneBodyOp_toMatrix_conjTranspose, twoBodyOp_toMatrix_conjTranspose,
    show (fun p q r s => star (g q p s r)) = g from
      funext fun p => funext fun q => funext fun r => funext fun s => (hg p q r s).symm,
    hh]

/-- The Hamiltonian matrix is Hermitian under the same hypotheses as `hamiltonianOp_isHermitian`. -/
theorem hamiltonianMatrix_isHermitian (h : Matrix ι ι R) (g : ι → ι → ι → ι → R)
    (hh : h.IsHermitian) (hg : ∀ p q r s, g p q r s = star (g q p s r)) :
    (hamiltonianMatrix h g).IsHermitian :=
  hamiltonianOp_isHermitian h g hh hg

omit [Fintype ι] [LinearOrder ι] in
/-- Diagonal matrix element of the Hamiltonian on the two-electron Slater determinant
`a_0† a_1† |0⟩`:

`⟨01|H|01⟩ = h_{00} + h_{11} + ½(g_{0011} + g_{1100}) - ½(g_{0110} + g_{1001})`.

For the integral tensors of a molecular basis (invariant under swapping the two indices within
each pair) this is the familiar `h_{00} + h_{11} + J - K`. -/
theorem hamiltonianMatrix_pairFinTwo (h : Matrix (Fin 2) (Fin 2) R)
    (g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → R) :
    hamiltonianMatrix h g {0, 1} {0, 1} =
      h 0 0 + h 1 1 + (1 / 2) * (g 0 0 1 1 + g 1 1 0 0)
        - (1 / 2) * (g 0 1 1 0 + g 1 0 0 1) := by
  rw [hamiltonianMatrix_apply]
  simp only [hamiltonianOp, add_apply, oneBodyOp, twoBodyOp, smul_apply]
  simp +decide [Fin.sum_univ_two, cre, ann, commSign, Fermion.pure]
  ring

omit [Fintype ι] [LinearOrder ι] in
/-- The two-electron diagonal under the within-pair symmetry `g_{p q r s} = g_{q p s r}` of the
repulsion integrals: `⟨01|H|01⟩ = h_{00} + h_{11} + ½(g_{0011} + g_{1100}) - g_{0110}`, i.e.
`h_{00} + h_{11} + J - K` for the GTO integrals. -/
theorem hamiltonianMatrix_pairFinTwo_symm (h : Matrix (Fin 2) (Fin 2) R)
    (g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → R) (hg : ∀ p q r s, g p q r s = g q p s r) :
    hamiltonianMatrix h g {0, 1} {0, 1} =
      h 0 0 + h 1 1 + (1 / 2) * (g 0 0 1 1 + g 1 1 0 0) - g 0 1 1 0 := by
  rw [hamiltonianMatrix_pairFinTwo, hg 1 0 0 1]
  ring

/-! ## The molecular Hamiltonian in a GTO basis -/

section GTO

variable {κ : Type} [Fintype κ]

/-- The overlap matrix `S_{p q} = ∫ χ_p χ_q` of a molecular orbital basis. Gaussian-type orbital
(AO) bases are not orthonormal, so `S ≠ 1` in general. -/
noncomputable def overlapMatrix (χ : ι → ℝ³ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun p q => GTO.overlap (χ p) (χ q)

/-- An orthonormal orbital basis: `∫ χ_p χ_q = δ_{p q}`. This is the hypothesis under which the
second-quantized algebra of `Fermion.cre`/`Fermion.ann` (whose anticommutator is `δ`) applies
directly. Raw GTO (AO) bases are not orthonormal; one first transforms to an orthonormal
molecular-orbital basis (the SCF step, or Löwdin orthogonalization via `Fermion.overlapOperator`
with the overlap matrix). -/
def Orthonormal (χ : ι → ℝ³ → ℝ) : Prop :=
  ∀ p q, GTO.overlap (χ p) (χ q) = if p = q then 1 else 0

omit [Fintype ι] in
/-- A basis is orthonormal exactly when its overlap matrix is the identity. -/
theorem orthonormal_iff_overlapMatrix_eq_one (χ : ι → ℝ³ → ℝ) :
    Orthonormal χ ↔ overlapMatrix χ = 1 := by
  constructor
  · intro h
    ext p q
    simpa [overlapMatrix, Orthonormal, Matrix.one_apply] using h p q
  · intro h p q
    have := congrFun (congrFun h p) q
    simpa [overlapMatrix, Orthonormal, Matrix.one_apply] using this

/-- The core-Hamiltonian matrix `h_{p q} = T_{p q} + ∑_k (-Z_k) ⟨χ_p|1/‖r-C_k‖|χ_q⟩` of a
GTO orbital basis `χ` in the field of the nuclei `(Z, C)`. -/
noncomputable def coreHamiltonianMatrix (Z : κ → ℝ) (C : κ → ℝ³) (χ : ι → ℝ³ → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun p q => GTO.coreHamiltonian Z C (χ p) (χ q)

/-- The electron-repulsion tensor `(p q | r s)` in chemists' notation for a GTO orbital basis
`χ`. -/
noncomputable def eriTensor (χ : ι → ℝ³ → ℝ) : ι → ι → ι → ι → ℝ :=
  fun p q r s => GTO.electronRepulsion (χ p) (χ q) (χ r) (χ s)

/-- The second-quantized molecular electronic Hamiltonian in the molecular orbital basis `χ`:

`H = ∑_{p q} h_{p q} a_p† a_q + ½ ∑_{p q r s} (p q | r s) a_p† a_r† a_s a_q`.

The operator algebra is the orthonormal one, so this is the physical Hamiltonian when `χ` is an
orthonormal (molecular-orbital) basis, `Orthonormal χ`; the raw non-orthogonal AO basis must be
orthogonalized first. -/
noncomputable def molecularHamiltonian (Z : κ → ℝ) (C : κ → ℝ³) (χ : ι → ℝ³ → ℝ) :
    Operator ι ℝ :=
  hamiltonianOp (coreHamiltonianMatrix Z C χ) (eriTensor χ)

/-- The molecular Hamiltonian matrix in the occupation-number basis. -/
noncomputable def molecularHamiltonianMatrix (Z : κ → ℝ) (C : κ → ℝ³)
    (χ : ι → ℝ³ → ℝ) : Matrix (Finset ι) (Finset ι) ℝ :=
  (molecularHamiltonian Z C χ).toMatrix'

omit [Fintype ι] [LinearOrder ι] in
/-- The core-Hamiltonian matrix is Hermitian, by symmetry of the kinetic and nuclear-attraction
integrals. -/
theorem coreHamiltonianMatrix_isHermitian (Z : κ → ℝ) (C : κ → ℝ³) (χ : ι → ℝ³ → ℝ) :
    (coreHamiltonianMatrix Z C χ).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext p q
  simp only [Matrix.conjTranspose_apply, coreHamiltonianMatrix, Matrix.of_apply]
  rw [GTO.coreHamiltonian_comm]
  exact star_trivial _

omit [Fintype ι] [LinearOrder ι] in
/-- The electron-repulsion tensor is symmetric under exchanging the index pairs and swapping the
indices within each pair. -/
theorem eriTensor_symm (χ : ι → ℝ³ → ℝ) (p q r s : ι) :
    eriTensor χ p q r s = star (eriTensor χ q p s r) := by
  rw [star_trivial]
  simp only [eriTensor]
  rw [GTO.electronRepulsion_swap_12, GTO.electronRepulsion_swap_34]

/-- The molecular Hamiltonian is Hermitian. -/
theorem molecularHamiltonian_isHermitian (Z : κ → ℝ) (C : κ → ℝ³) (χ : ι → ℝ³ → ℝ) :
    (molecularHamiltonian Z C χ).toMatrix'.IsHermitian :=
  hamiltonianOp_isHermitian _ _ (coreHamiltonianMatrix_isHermitian Z C χ)
    fun p q r s => eriTensor_symm χ p q r s

/-- The molecular Hamiltonian matrix in the occupation-number basis is Hermitian. -/
theorem molecularHamiltonianMatrix_isHermitian (Z : κ → ℝ) (C : κ → ℝ³)
    (χ : ι → ℝ³ → ℝ) : (molecularHamiltonianMatrix Z C χ).IsHermitian :=
  molecularHamiltonian_isHermitian Z C χ

end GTO

end Molecular
