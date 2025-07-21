import Mathlib.Data.Real.Basic
import Mathlib.Tactic

variable (subject_slope object_slope intercept : ℝ)
variable (subjective_evaluations : ℝ → ℝ → ℝ)
variable (social_evaluation evaluation : ℝ → ℝ)

def indifferent (object_wealth₁ object_wealth₂) :=
  evaluation object_wealth₂ - evaluation object_wealth₁ = 0
def weakly_prefers (object_wealth₂ object_wealth₁) :=
  0 ≤ evaluation object_wealth₂ - evaluation object_wealth₁
def strongly_prefers (object_wealth₂ object_wealth₁) :=
  0 < evaluation object_wealth₂ - evaluation object_wealth₁

def strong_pareto :=
  ∀ object_wealth₁ object_wealth₂,
    ∀ subject_wealth, strongly_prefers (subjective_evaluations subject_wealth)
      object_wealth₂ object_wealth₁ ∧
    (∃ subject_wealth, weakly_prefers (subjective_evaluations subject_wealth)
      object_wealth₂ object_wealth₁) →
    strongly_prefers social_evaluation object_wealth₂ object_wealth₁
def pareto_indifference :=
  ∀ object_wealth₁ object_wealth₂,
    ∀ subject_wealth, indifferent (subjective_evaluations subject_wealth)
      object_wealth₁ object_wealth₂ →
    indifferent social_evaluation object_wealth₁ object_wealth₂

def reflexive_method (wealth) := subjective_evaluations wealth wealth

def linear_evaluation (subject_wealth object_wealth : ℝ) :=
  subject_wealth * subject_slope + object_wealth * object_slope + intercept

theorem subjective_difference (subject_wealth object_wealth₁ object_wealth₂) :
  (linear_evaluation subject_slope object_slope intercept subject_wealth object_wealth₂) -
  (linear_evaluation subject_slope object_slope intercept subject_wealth object_wealth₁) =
  (object_wealth₂ - object_wealth₁) * object_slope := by
  simp [linear_evaluation]
  ring
theorem reflexive_difference (object_wealth₁ object_wealth₂) :
  (reflexive_method (linear_evaluation subject_slope object_slope intercept) object_wealth₂) -
  (reflexive_method (linear_evaluation subject_slope object_slope intercept) object_wealth₁) =
  (object_wealth₂ - object_wealth₁) * ( object_slope + subject_slope) := by
  simp [reflexive_method, linear_evaluation]
  ring

theorem linear_conditions :
  (if object_slope = 0 then subject_slope = 0 else -subject_slope / object_slope < 1) ↔
  strong_pareto (linear_evaluation subject_slope object_slope intercept)
    (reflexive_method (linear_evaluation subject_slope object_slope intercept)) ∧
  pareto_indifference (linear_evaluation subject_slope object_slope intercept)
    (reflexive_method (linear_evaluation subject_slope object_slope intercept)) := by
  simp [strong_pareto, pareto_indifference,
    strongly_prefers, weakly_prefers, indifferent,
    subjective_difference, reflexive_difference]
  by_cases object_slope_0_or_not : object_slope = 0
  · simp_all
    constructor
    · simp_all
    · intro indifference
      specialize indifference 0 1
      simp_all
  · simp_all [le_iff_lt_or_eq]
    rw [← sub_pos]
    field_simp [object_slope_0_or_not]
    set total_slope := object_slope + subject_slope
    constructor
    · intro condition object_wealth₁ object_wealth₂ prefers
      set object_wealth_difference := object_wealth₂ - object_wealth₁
      apply mul_pos prefers at condition
      have cancel: object_wealth_difference * object_slope * (total_slope / object_slope) =
        object_wealth_difference * total_slope
      · field_simp [object_slope_0_or_not]
        ring
      simp_all
    · intro strong
      specialize strong 0 (1 / object_slope)
      field_simp [*, object_slope_0_or_not] at strong
      assumption
