import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Tactic

open MvPolynomial

def eval_2 (f : MvPolynomial (Fin 2) ℝ) (a b : ℝ) := eval ([a, b][·]!) f

def indifferent (u : ℝ → ℝ) (x₁ x₂) := u x₂ - u x₁ = 0
def strongly_prefers (u : ℝ → ℝ) (x₂ x₁) := 0 < u x₂ - u x₁

def pareto (uₛ : ℝ → ℝ → ℝ) u := (∀ x₁ x₂,
  ((∀ xₛ, strongly_prefers (uₛ xₛ) x₂ x₁) →
    strongly_prefers u x₂ x₁) ∧
  ((∀ xₛ, indifferent (uₛ xₛ) x₁ x₂) → indifferent u x₁ x₂))

def self_determination (uₛ : MvPolynomial (Fin 2) ℝ) x := eval_2 uₛ x x

noncomputable def interaction (z a b aₛ bₛ c : ℝ) : MvPolynomial (Fin 2) ℝ :=
  z • X 1 * X 0 + a • X 1 ^ 2 + b • X 1 + aₛ • X 0 ^ 2 + bₛ • X 0 + c • 1

theorem partial_x_x_s z a b aₛ bₛ c :
  let uₛ := interaction z a b aₛ bₛ c
  pderiv 0 (pderiv 1 uₛ) = z • 1 := by
  simp_all [interaction]
  conv in 2 => change C 2
  simp_all

theorem subjective_diff z a b aₛ bₛ c xₛ x₁ x₂ :
  let uₛ := eval_2 (interaction z a b aₛ bₛ c)
  uₛ xₛ x₂ - uₛ xₛ x₁ = (x₂ - x₁) * (a * (x₁ + x₂) + b + z * xₛ) := by
  simp_all [eval_2, interaction]
  ring

theorem reflexive_diff z a b aₛ bₛ c x₁ x₂ :
  let uₛ := interaction z a b aₛ bₛ c
  self_determination uₛ x₂ - self_determination uₛ x₁ =
  (x₂ - x₁) * ((a + aₛ + z) * (x₁ + x₂) + (b + bₛ)) := by
  simp_all [eval_2, self_determination, interaction]
  ring

theorem replace_average_and_difference (h : ℝ → ℝ → Prop) :
  ((∀ x₁ x₂, h ((x₁ + x₂)/2) (x₂ - x₁))) ↔ (∀ x dx, h x dx) := by
  · constructor
    · intro h₂ x dx
      specialize h₂ (x - dx/2) (x + dx/2)
      ring_nf at h₂
      assumption
    · intro h₂ x₁ x₂
      specialize h₂ ((x₁ + x₂)/2) (x₂ - x₁)
      assumption

theorem sign_equals (a a' : ℝ) :
  (0 < a → 0 < a') ∧ (a < 0 → a' < 0) ∧ (a = 0 → a' = 0) ↔ a.sign = a'.sign := by
  have h: a ≤ 0 ∧ a ≥ 0 ↔ a = 0 := by exact antisymm_iff
  have h₂: a' ≤ 0 ∧ a' ≥ 0 ↔ a' = 0 := by exact antisymm_iff
  rw [Real.sign, Real.sign]
  split_ifs
  all_goals {simp_all [Ne.symm, ne_of_lt, lt_asymm]}

theorem switch_neg_neg {a b : ℝ} (h : a < 0) : 0 < a * b ↔ b < 0 := by
  constructor
  all_goals {intro h₂; nlinarith}

theorem remove_dx (a a' : ℝ) :
  (∀ dx, (0 < dx * a → 0 < dx * a') ∧ (dx = 0 ∨ a = 0 → dx = 0 ∨ a' = 0)) ↔
  (0 < a → 0 < a') ∧ (a < 0 → a' < 0) ∧ (a = 0 → a' = 0) := by
  constructor
  · intro h
    have h₂ := h 1
    have h₃ := h (-1)
    simp_all
  · intro h dx
    obtain dx_neg | dx_0 | dx_pos := lt_trichotomy dx 0
    all_goals {simp_all [switch_neg_neg, Ne.symm, ne_of_gt]}

theorem not_always_positive (dx a z : ℝ) (h : dx ≠ 0) (h₂ : z ≠ 0) :
  ¬(∀xₛ, 0 < dx * (a + z * xₛ)) := by
  simp
  use (-(a + 1 / dx) / z)
  field_simp
  ring_nf
  field_simp

theorem not_always_zero (a z : ℝ) (h : z ≠ 0) :
  ¬(∀xₛ, a + z * xₛ = 0) := by
  simp
  use (-(a + 1) / z)
  field_simp

theorem double_half (a : ℝ) : a = 2 * (a / 2) := by ring

theorem diagonal_deriv (z a b aₛ bₛ c x : ℝ) :
  let uₛ := interaction z a b aₛ bₛ c
  eval_2 (pderiv 0 uₛ + pderiv 1 uₛ) x x =
    (a + aₛ) * (2 * x) + (b + bₛ) + 2 * z * x := by
  simp_all [eval_2, interaction]
  ring

theorem interaction_conditions (z a b aₛ bₛ c : ℝ) :
  let uₛ := interaction z a b aₛ bₛ c
  pareto (eval_2 uₛ) (self_determination uₛ) ↔
  ∀x,
    eval_2 (pderiv 0 (pderiv 1 uₛ)) x x ≠ 0 ∨
    (eval_2 (pderiv 1 uₛ) x x).sign = (eval_2 (pderiv 0 uₛ + pderiv 1 uₛ) x x).sign := by
  simp_all [partial_x_x_s, diagonal_deriv,
    pareto,
    strongly_prefers, indifferent,
    subjective_diff, reflexive_diff]
  simp_all [eval_2, interaction]
  set a' := a + aₛ
  set b' := b + bₛ
  conv in ∀ (x₁ x₂ : ℝ), _ =>
    intro x₁ x₂
    rw [double_half (x₁ + x₂)]
  rw [replace_average_and_difference fun x dx =>
    ((∀xₛ, 0 < dx * (a * (2 * x) + b + z * xₛ)) → 0 < dx * ((a' + z) * (2 * x) + b')) ∧
    ((∀xₛ, dx = 0 ∨ a * (2 * x) + b + z * xₛ = 0) → dx = 0 ∨ (a' + z) * (2 * x) + b' = 0)
  ]
  by_cases is_z_0 : z = 0
  · simp_all [remove_dx, sign_equals]
  · simp_all
    intro x dx
    by_cases dx_0 : dx = 0
    · simp_all
    · simp_all [not_always_positive, not_always_zero]
