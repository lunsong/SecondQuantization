import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef

namespace Fermion

variable (α R : Type) [inst : RCLike R]

open scoped ComplexOrder

def State : Type := Finset α → R

class HasOverlap (α : Type) (R : outParam Type) [RCLike R] where
  overlap : Matrix α α R
  overlap_PosDef : overlap.PosDef

namespace HasOverlap

variable [HasOverlap α R] [LinearOrder α] 

def innerMatrix : Matrix (Finset α) (Finset α) R :=
  fun φ ψ =>
    if  h : φ.card = ψ.card then
      Matrix.det <| fun (i j : Fin φ.card) =>
        overlap (φ.sort.get (i.cast (by simp))) (ψ.sort.get (j.cast (by simp[h])))
    else
      0

theorem innerMatrix_PosDef : (innerMatrix α R).PosDef := by
  sorry

variable [Fintype α]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (State α R) :=
  Matrix.toNormedAddCommGroup (innerMatrix α R) (innerMatrix_PosDef α R)

noncomputable instance instInnerProductSpace : InnerProductSpace R (State α R) :=
  Matrix.toInnerProductSpace (innerMatrix α R) (innerMatrix_PosDef α R).posSemidef

end HasOverlap

namespace State

instance (priority := high) topologicalSpace : TopologicalSpace (State α R) :=
  inferInstanceAs <| TopologicalSpace (Finset α → R)

instance (priority := low) uniformSpace : UniformSpace (State α R) :=
  inferInstanceAs <| UniformSpace (Finset α → R)

instance (priority := high) addCommGroup : AddCommGroup (State α R) :=
  inferInstanceAs <| AddCommGroup (Finset α → R)

instance (priority := high) module : Module R (State α R) :=
  inferInstanceAs <| Module R (Finset α → R)

instance (priority := high) contAdd : ContinuousAdd (State α R) :=
  inferInstanceAs <| ContinuousAdd (Finset α → R)

instance (priority := high) contConstSMul : ContinuousConstSMul R (State α R) :=
  inferInstanceAs <| ContinuousConstSMul R (Finset α → R)

instance (priority := high) contSMul : ContinuousSMul R (State α R) :=
  inferInstanceAs <| ContinuousSMul R (Finset α → R)

instance (priority := high) t2Space : T2Space (State α R) :=
  inferInstanceAs <| T2Space (Finset α → R)

instance (priority := high) : IsUniformAddGroup (State α R) :=
  inferInstanceAs <| IsUniformAddGroup (Finset α → R)

instance (priority := high) finiteDim [Fintype α] : FiniteDimensional R (State α R) :=
  inferInstanceAs <| FiniteDimensional R (Finset α → R)

instance (priority := high) instComplete [Fintype α] : CompleteSpace (State α R) :=
  FiniteDimensional.complete R (State α R)

omit [RCLike R] in
@[ext]
theorem ext {φ ψ : State α R} (h : ∀ s, φ s = ψ s) : φ = ψ := funext h

@[simp]
theorem add_apply {φ ψ : State α R} {s : Finset α} : (φ + ψ) s = φ s + ψ s := rfl

end State

abbrev Operator := State α R →L[R] State α R

#print Operator

variable {α} [LinearOrder α]

def commSign (s : Finset α) (a : α) : ℤ :=
  if Even (Finset.filter (· < a) s).card then 1 else -1

theorem commSign_range {α : Type} [LinearOrder α] (s : Finset α) (a : α) :
    commSign s a = 1 ∨ commSign s a = -1 := by
  unfold commSign
  split_ifs <;> tauto

theorem commSign_erase {α : Type} [LinearOrder α] (s : Finset α) (a b : α) :
    commSign (s.erase a) b = if a < b ∧ a ∈ s then -commSign s b else commSign s b := by
  unfold commSign
  have : Finset.filter (· < b) (s.erase a) = (Finset.filter (· < b) s).erase a := by
    ext x; simp; tauto
  rw [this, Finset.card_erase_eq_ite]
  split_ifs <;> grind
  
theorem commSign_insert {α : Type} [LinearOrder α] (s : Finset α) (a b : α) :
    commSign (insert a s) b = if a < b ∧ a ∉ s then -commSign s b else commSign s b := by
  unfold commSign
  have : Finset.card {x ∈ insert a s | x < b} =
   if a < b ∧ a ∉ s then Finset.card {x ∈ s | x < b} + 1 else Finset.card {x ∈ s | x < b} := by
    split_ifs with h
    · trans Finset.card (insert a {x ∈ s | x < b})
      · congr; ext x; grind
      · rw [Finset.card_insert_of_notMem]; grind
    · congr 1; ext x; grind
  rw [this]
  split_ifs <;> grind

def cre (x : α) : Operator α R where
  toFun φ s := if x ∈ s then commSign s x * φ (s.erase x) else 0
  map_smul' a φ := by ext s; simp [commSign, State]
  map_add' φ ψ := by
    ext s
    simp only [State, Pi.add_apply]
    grind
  cont := by
    dsimp only [State]
    continuity

@[continuity]
theorem continuous_ite_left {c : Prop} [Decidable c] {β : Type} [TopologicalSpace β] {x : β} :
    Continuous (ite c x) := by
  by_cases h : c
  · rw [show ite c x = fun _ => x by ext; simp [h]]
    exact continuous_const
  · rw [show ite c x = id by ext; simp [h]]
    exact continuous_id
  
def ann (x : α) : Operator α R where
  toFun φ s := if x ∉ s then commSign s x * φ (insert x s) else 0
  map_smul' a φ := by ext s; simp[commSign, State]
  map_add' φ ψ := by
    ext s
    simp only [State, Pi.add_apply, ite_not]
    grind
  cont := by
    dsimp only [State]
    continuity
    
variable {R}

omit [LinearOrder α] in @[simp]
theorem op_zero_apply (φ : State α R) (s : Finset α) : (0 : Operator α R) φ s = 0 := rfl

set_option linter.flexible false in
theorem cre_ann {x y : α} : cre R x * ann R y + ann R y * cre R x = if x = y then 1 else 0 := by
  ext φ s
  simp [cre, ann, commSign_erase, commSign_insert]
  split_ifs
  any_goals simp
  any_goals grind
  any_goals
    rename_i h
    rw [Finset.erase_insert_of_ne (Ne.symm h)]
    ring_nf
  · rename_i h h'
    rw [h', Finset.insert_erase h]
    rcases commSign_range s y with h | h <;> simp [h]
  · rename_i h1 h2 h3 h4 h5
    rw [h5, Finset.erase_insert h2]
    rcases commSign_range s y with h | h <;> simp [h]


set_option linter.flexible false in
theorem cre_cre {x y : α} : cre R x * cre R y + cre R y * cre R x = 0 := by
  ext φ s
  simp [cre, commSign_erase, Finset.erase_right_comm]
  split_ifs
  any_goals simp
  any_goals grind


set_option linter.flexible false in
theorem ann_ann {x y : α} : ann R x * ann R y + ann R y * ann R x = 0 := by
  ext φ s
  simp [ann, commSign_insert, Finset.insert_comm]
  split_ifs
  any_goals simp
  any_goals grind

--def cre_dag (x : α) : Operator α R := ContinuousLinearMap.adjoint (𝕜 := R) (E := Finset α → R) (F := Finset α → R) (cre R x)

section

variable [Fintype α]

#synth CompleteSpace (State α R)

end

/-
Expected type:
@ContinuousLinearMap R R Field.toSemifield.toDivisionSemiring.toSemiring Field.toSemifield.toDivisionSemiring.toSemiring
  (RingHom.id R) (State α R) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  NormedAddCommGroup.toENormedAddCommMonoid.toAddCommMonoid (State α R)
  PseudoMetricSpace.toUniformSpace.toTopologicalSpace NormedAddCommGroup.toENormedAddCommMonoid.toAddCommMonoid
  (instInnerProductSpace α R).toModule (instInnerProductSpace α R).toModule : Type

Actual:
@ContinuousLinearMap R R Field.toSemifield.toDivisionSemiring.toSemiring Field.toSemifield.toDivisionSemiring.toSemiring
  (RingHom.id R) (State α R) (State.topologicalSpace α R) (State.addCommGroup α R).toAddCommMonoid (State α R)
  (State.topologicalSpace α R) (State.addCommGroup α R).toAddCommMonoid (State.module α R) (State.module α R) : Type


-/
set_option trace.Meta.synthInstance true in
def cre_dag [Fintype α] [HasOverlap α R] (x : α) : Operator α R :=
  have := (HasOverlap.instNormedAddCommGroup α R)
  have := (HasOverlap.instInnerProductSpace α R)
  @ContinuousLinearMap.adjoint R (State α R) (State α R) inst
    (HasOverlap.instNormedAddCommGroup α R)
    (HasOverlap.instNormedAddCommGroup α R)
    (HasOverlap.instInnerProductSpace α R)
    (HasOverlap.instInnerProductSpace α R)
    (FiniteDimensional.complete R (State α R))

/-
open HasOverlap in
theorem cre_adj [Fintype α] [HasOverlap α R] {x : α} :
    @ContinuousLinearMap.adjoint R (State α R) (State = ∑ y, (overlap x y) • (ann R y) := by
  sorry

open HasOverlap in
theorem cre_adj' [Fintype α] [HasOverlap α R] {x : α} :
    (cre R x).adjoint (𝕜 := R) (E := State α R) (F := State α R) = ∑ y, (overlap x y) • (ann R y) := by
  sorry

theorem exp_conj {ι : Type} [Fintype ι] [DecidableEq ι]
  (A : Operator α R) (x : ι → Operator α R) (K : Matrix ι ι R)
  (h_ad : ∀ i, A * x i - x i * A = ∑ j, K i j • x j) :
    ∀ i, NormedSpace.exp A * x i * NormedSpace.exp (-A) = ∑ j, (NormedSpace.exp K) i j • x j := by
  sorry
  -/

end Fermion

