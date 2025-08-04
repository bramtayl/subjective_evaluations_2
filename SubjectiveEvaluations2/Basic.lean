import Mathlib.Data.Real.Basic
import Mathlib.Tactic

variable (subjective_evaluations : ℝ → ℝ → ℝ)
variable (social_evaluation evaluation : ℝ → ℝ)

def indifferent (x₁ x₂) :=
  evaluation x₂ - evaluation x₁ = 0
def weakly_prefers (x₂ x₁) :=
  0 ≤ evaluation x₂ - evaluation x₁
def strongly_prefers (x₂ x₁) :=
  0 < evaluation x₂ - evaluation x₁

def strong_pareto :=
  ∀ x₁ x₂,
    ∀ xₛ, strongly_prefers (subjective_evaluations xₛ)
      x₂ x₁ ∧
    (∃ xₛ, weakly_prefers (subjective_evaluations xₛ)
      x₂ x₁) →
    strongly_prefers social_evaluation x₂ x₁
def pareto_indifference :=
  ∀ x₁ x₂,
    ∀ xₛ, indifferent (subjective_evaluations xₛ)
      x₁ x₂ →
    indifferent social_evaluation x₁ x₂

def self_determination (wealth) := subjective_evaluations wealth wealth
