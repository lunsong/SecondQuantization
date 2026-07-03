import SecondQuantization.CreAnn.Basic
import Mathlib.Order.PiLex

namespace Hubbard

open Fermion

variable {α R : Type} [LinearOrder α] [Fintype α] [RCLike R]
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



end Hubbard
