import SecondQuantization.CreAnn.Basic
import Mathlib.Order.PiLex

namespace Hubbard

open Fermion

variable {α : Type} [LinearOrder α] [Fintype α]
  (R : Type) [RCLike R]
  (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]

abbrev Index : Type := Lex (Bool × Lex (Fin Nx × Fin Ny))

def nearestNeighborHopping : Operator (Index Nx Ny) R :=
  ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
    cre R ⟨σ, i, j⟩ * (ann R ⟨σ, i + 1, j⟩ + ann R ⟨σ, i - 1, j⟩
                     + ann R ⟨σ, i, j + 1⟩ + ann R ⟨σ, i, j - 1⟩)

def nextNearestNeighborHopping : Operator (Index Nx Ny) R :=
  ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ σ : Bool,
    cre R ⟨σ, i, j⟩ * (ann R ⟨σ, i + 1, j + 1⟩ + ann R ⟨σ, i + 1, j - 1⟩
                     + ann R ⟨σ, i - 1, j + 1⟩ + ann R ⟨σ, i - 1, j - 1⟩)

theorem nearestNeighborHopping_hermition :
    (nearestNeighborHopping R Nx Ny).toMatrix'.IsHermitian := sorry

end Hubbard
