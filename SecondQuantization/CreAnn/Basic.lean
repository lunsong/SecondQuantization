import Mathlib.Tactic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Fermion

variable (α R : Type) [RCLike R]

open scoped ComplexOrder

abbrev State := EuclideanSpace R (Finset α)

abbrev Operator := State α R →L[R] State α R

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
  toFun φ := .toLp 2 fun s => if x ∈ s then commSign s x * φ.ofLp (s.erase x) else 0
  map_smul' a φ := by ext s; simp [commSign]
  map_add' φ ψ := by
    ext s
    simp only [commSign, Int.reduceNeg, Int.cast_ite, Int.cast_one, Int.cast_neg, PiLp.add_apply,
      ite_mul, one_mul, neg_mul, neg_add_rev]
    grind

@[continuity]
theorem continuous_ite_left {c : Prop} [Decidable c] {β : Type} [TopologicalSpace β] {x : β} :
    Continuous (ite c x) := by
  by_cases h : c
  · rw [show ite c x = fun _ => x by ext; simp [h]]
    exact continuous_const
  · rw [show ite c x = id by ext; simp [h]]
    exact continuous_id

def ann (x : α) : Operator α R where
  toFun φ := .toLp 2 fun s => if x ∉ s then commSign s x * φ.ofLp (insert x s) else 0
  map_smul' a φ := by ext s; simp[commSign]
  map_add' φ ψ := by
    ext s
    simp only [commSign, Int.reduceNeg, Int.cast_ite, Int.cast_one, Int.cast_neg, PiLp.add_apply,
      ite_mul, one_mul, neg_mul, neg_add_rev, ite_not]
    grind

instance : ContinuousAdd (State α R) where
  continuous_add := by
    simp_all only
    apply Continuous.comp'
    · apply PiLp.continuous_toLp
    · simp_all only [WithLp.equiv_apply]
      apply continuous_pi
      intro i
      simp_all only [Pi.add_apply]
      apply Continuous.fun_add
      · change Continuous ((fun x => x.ofLp i) ∘ (fun x : State α R × State α R => x.1))
        apply Continuous.comp
        · apply PiLp.continuous_apply 
        · apply continuous_fst
      · change Continuous ((fun x => x.ofLp i) ∘ (fun x : State α R × State α R => x.2))
        apply Continuous.comp
        · apply PiLp.continuous_apply 
        · apply continuous_snd

variable {R}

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
    ring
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

abbrev vacuum : State α R := .toLp 2 fun s => if s = ∅ then 1 else 0

abbrev slatter : Finset α → State α R := fun s => .toLp 2 fun s' => if s = s' then 1 else 0

theorem slatter_eq_prod_cre_apply_vacuum (s : Finset α) :
    slatter s = (s.sort.map (cre R)).prod vacuum := by
  refine Finset.induction_on_min s ?_ ?_
  · ext s'; simp [vacuum]; grind
  · intro a s ha ih
    rw [Finset.sort_insert _ (fun b hc => (ha b hc).le) (fun hc => (ha a hc).ne rfl)]
    · ext s'
      simp only [slatter, List.map_cons, cre, List.prod_cons, ContinuousLinearMap.coe_mul,
        ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, ← ih,
        mul_ite, mul_one, mul_zero]
      by_cases h1 : a ∈ s'
      · by_cases h2 : insert a s = s'
        · have : s = s'.erase a := by
            rw [← h2, Finset.erase_insert fun hc => (ha a hc).ne rfl]
          have h_le_set : {b ∈ s' | b < a} = (∅ : Finset α) := by
            simp only [← h2, Finset.filter_eq_empty_iff, Finset.mem_insert, not_lt,
              forall_eq_or_imp, le_refl, true_and]
            intro b hb
            exact (ha b hb).le
          simp [this, h1, commSign, h_le_set]
        have : s ≠ s'.erase a := by
          contrapose! h2
          rw [h2, Finset.insert_erase h1]
        simp [this, h2]
      · simp only [h1, ↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false]
        contrapose h1
        simp [← h1]

@[simp]
theorem ann_vacuum {a : α} : ann R a vacuum = 0 := by
  simp only [ann, ite_not, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Finset.insert_ne_empty, ↓reduceIte, mul_zero, ite_self, WithLp.toLp_eq_zero]
  rfl

theorem adj_ann [Fintype α] {a : α} : cre R a = (ann R a).adjoint := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp [inner, cre, ann]
  

end Fermion

