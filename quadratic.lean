import SubjectiveEvaluations2.Basic

open Real

def quadratic (a b a_s b_s c w_s w_o : ℝ) :=
  a * w_o^2 + b * w_o +
  a_s * w_s^2 + b_s * w_s +
  c

theorem subjective_diff (a b a_s b_s c w_s x₁ x₂ : ℝ) :
  (quadratic a b a_s b_s c w_s x₂) -
  (quadratic a b a_s b_s c w_s x₁) =
  (x₂ - x₁) * (a * (x₁ + x₂) + b) := by
  simp_all [quadratic]
  ring

theorem reflexive_diff (a b a_s b_s c x₁ x₂) :
  (reflexive_method (quadratic a b a_s b_s c) x₂) -
  (reflexive_method (quadratic a b a_s b_s c) x₁) =
  (x₂ - x₁) * ((a + a_s) * (x₁ + x₂) + (b + b_s)) := by
  simp_all [reflexive_method, quadratic]
  ring

theorem replace_sum_and_difference
  (h : ℝ → ℝ → Prop) :
  ((∀ (x₁ x₂ : ℝ), h (x₂ - x₁) (x₁ + x₂))) ↔
  (∀ (dx x : ℝ), h dx x) := by
  · constructor
    · intro h2 dx x
      specialize h2 ((x - dx) / 2) ((x + dx) / 2)
      ring_nf at h2
      assumption
    · intro h2 x₁ x₂
      specialize h2 (x₂ - x₁) (x₁ + x₂)
      assumption

theorem negative_swap (a : ℝ) : (0 < -1 * a) ↔ (a < 0) := by
  simp_all

theorem drop_strong_dx (h : ℝ → ℝ) (h2 : ℝ → ℝ) :
  ((∀ (dx x : ℝ), 0 < dx * (h x) → 0 < dx * (h2 x))) ↔
  (∀ (x : ℝ), (0 < h x → 0 < h2 x)) ∧
  (∀ (x : ℝ), (h x < 0 → h2 x < 0)) := by
  · constructor
    · intro h2
      constructor
      · intro x
        specialize h2 1 x
        simp_all
      · intro x
        specialize h2 (-1) x
        simp only [negative_swap] at h2
        assumption
    · intro h2 dx x h3
      obtain ⟨h4, h5⟩ := h2
      specialize h4 x
      specialize h5 x
      obtain dx_neg | dx_0 | dx_pos := lt_trichotomy dx 0
      · apply mul_pos_of_neg_of_neg dx_neg
        simp_all [neg_iff_neg_of_mul_pos h3]
      · simp_all
      · simp_all

theorem drop_indifferent_dx (h : ℝ → Prop) (h2 : ℝ → Prop) :
  (∀ (dx x : ℝ), dx = 0 ∨ h x → dx = 0 ∨ h2 x) ↔
  (∀ (x : ℝ), h x → h2 x) := by
  · constructor
    · intro h3 x
      specialize h3 1 x
      simp_all
    · intro h3 dx x h4
      obtain dx_0 | other := h4
      · simp_all
      · simp_all

theorem factor_linear {a b x : ℝ} (h : a ≠ 0) : a * x + b = a * (x + b / a) := by
  field_simp
  ring

theorem swap_negative_times_negative {a b : ℝ} (h : a < 0) : 0 < a * b ↔ b < 0 := by
  · constructor
    · intro h2
      simp_all [neg_iff_neg_of_mul_pos h2]
    · intro h2
      exact mul_pos_of_neg_of_neg h h2

theorem solve_forall_greater {a b : ℝ} : (∀ x, a < x → b < x) ↔ b ≤ a := by
  constructor
  · intro h
    by_contra h'
    have a_lt_average : a < a * (1 / 2) + b * (1 / 2)
    · linarith
    have b_lt_average := h (a * (1 / 2) + b * (1 / 2)) a_lt_average
    linarith
  · intro h x a_lt_average
    linarith

theorem solve_forall_less {a b : ℝ} : (∀ x, x < a → x < b) ↔ a ≤ b := by
  constructor
  · intro h
    by_contra h'
    have average_lt_a : a * (1 / 2) + b * (1 / 2) < a
    · rw [← sub_pos]
      linarith
    have average_lt_b := h (a * (1 / 2) + b * (1 / 2)) average_lt_a
    linarith
  · intro h x average_lt_a
    linarith

theorem not_forall_constant (a b : ℝ) (h : a ≠ 0) : ¬(∀ x, a * x + b = 0) := by
  simp_all
  use (-(b + 1) / a)
  field_simp

theorem not_forall_positive (a b : ℝ) (h : a ≠ 0) : ¬(∀ x, 0 < a * x + b) := by
  simp_all
  use (-b / a)
  field_simp
  ring_nf
  linarith

theorem not_forall_greater_less (a b : ℝ) : ¬(∀ x > a, x < b) := by
  simp_all
  by_cases a_less_than_b : a < b
  · use b + 1
    simp_all
    linarith
  · use a + 1
    simp_all
    linarith

theorem not_forall_less_greater (a b : ℝ) : ¬(∀ x < a, x > b) := by
  simp_all
  by_cases a_less_than_b : a < b
  · use a - 1
    simp_all
    linarith
  · use b - 1
    simp_all
    linarith

def same_sign (a a' : ℝ) := (0 < a → 0 < a') ∧ (a < 0 → a' < 0) ∧ (a = 0 → a' = 0)

def same_vertex_x (a b a' b' : ℝ) := a * b' = a' * b

theorem forall_implies {h : Prop} (h2 : ℝ → Prop) (x' : ℝ) (h3 : h2 x') :
  ((∀ (x : ℝ), h2 x → h) ↔ h) := by
  constructor
  · intro h5
    specialize h5 x'
    simp_all
  · intro h5 x'
    simp_all

theorem forall_greater_implies {a b : ℝ} {h : Prop} (h2 : a ≠ 0) :
  (∀ (x : ℝ), 0 < a * x + b → h) ↔ h := by
  let is_positive_at := fun x => 0 < a * x + b
  let x' := (-b + 1) / a
  have h3 : is_positive_at x' := by
    simp_all [is_positive_at]
    have h4: a * ((-b + 1) / a) + b = 1 := by field_simp
    subst x'
    simp_all
  exact (forall_implies is_positive_at x' h3)

theorem forall_zero_implies {a b : ℝ} {h : Prop} (h2 : a ≠ 0) :
  (∀ (x : ℝ), a * x + b = 0 → h) ↔ h := by
  let is_zero_at := fun x => a * x + b = 0
  let x' := -b / a
  have h3 : is_zero_at x' := by
    subst x'
    simp_all [is_zero_at]
    field_simp
    ring_nf
  exact (forall_implies is_zero_at x' h3)

theorem solve_negative_slope (a b x : ℝ) (h : a < 0) : 0 < a * x + b ↔ x < -(b / a) := by
  simp_all [ne_of_lt, factor_linear, swap_negative_times_negative, ← lt_tsub_iff_right]

theorem solve_positive_slope (a b x : ℝ) (h : a > 0) : 0 < a * x + b ↔ -(b / a) < x := by
  simp_all [Ne.symm (ne_of_lt h), factor_linear, ← sub_lt_iff_lt_add]

theorem quadratic_preference_conditions {a b a' b' : ℝ} (is_a_0 : a ≠ 0) (is_a'_0 : a' ≠ 0) :
  (∀ (x : ℝ), 0 < a * x + b → 0 < a' * x + b') ↔
  if 0 < a then 0 ≤ a' ∧ (0 < a' → b / a ≤ b' / a') else
    a' ≤ 0 ∧ (a' < 0 → b' / a' ≤ b / a) := by
  obtain a_neg | a_pos := lt_or_gt_of_ne is_a_0
  · simp_all [solve_negative_slope]
    obtain a'_neg | a'_pos := lt_or_gt_of_ne is_a'_0
    · simp_all [le_of_lt, solve_negative_slope, solve_forall_less]
    · simp_all [solve_positive_slope, not_forall_less_greater, lt_asymm]
  · simp_all [solve_positive_slope]
    obtain a'_neg | a'_pos := lt_or_gt_of_ne is_a'_0
    · simp_all [solve_negative_slope, not_forall_greater_less]
    · simp_all [le_of_lt, solve_positive_slope, solve_forall_greater]

theorem preference_conditions (a b a' b' : ℝ) : (∀ (x : ℝ), 0 < a * x + b → 0 < a' * x + b') ↔
  (if a = 0 then
    (if a' = 0 then (0 < b → 0 < b') else b ≤ 0) else
    (a' = 0 → 0 < b') ∧
    if 0 < a then 0 ≤ a' ∧ (0 < a' → b / a ≤ b' / a') else
    a' ≤ 0 ∧ (a' < 0 → b' / a' ≤ b / a)
  ) := by
  by_cases is_a_0 : a = 0
  · by_cases is_a'_0 : a' = 0
    · simp_all
    · simp_all [← imp_forall_iff, not_forall_positive]
  · by_cases is_a'_0 : a' = 0
    · simp_all [forall_greater_implies]
    · simp_all [quadratic_preference_conditions]

theorem swap_linear (a b x : ℝ) :
  (a * x + b < 0) ↔ (0 < -a * x + -b) := by
  have h: a * x + b = -(-a * x + -b) := by ring
  simp_all [← lt_tsub_iff_right]

theorem indifference_conditions (a b a' b' : ℝ) : (∀ (x : ℝ), a * x + b = 0 → a' * x + b' = 0) ↔ (
  if a = 0 then
    (if a' = 0 then b = 0 → b' = 0 else ¬b = 0) else
    (if a' = 0 then b' = 0 else a' * b = b' * a)
) := by
  by_cases is_a_0 : a = 0
  · by_cases is_a'_0 : a' = 0
    · simp_all
    · simp_all [← imp_forall_iff, not_forall_constant]
  · by_cases is_a'_0 : a' = 0
    · simp_all [forall_zero_implies]
    · simp_all [factor_linear, ← eq_sub_iff_add_eq]
      field_simp

set_option maxHeartbeats 2000000 in -- takes a while --
theorem quadratic_conditions (a b a_s b_s c : ℝ) :
  (
    (same_sign a (a + a_s)) ∧
    if a = 0 then same_sign b (b + b_s) else
      same_vertex_x a b (a + a_s) (b + b_s)
  ) ↔
  strong_pareto (quadratic a b a_s b_s c)
    (reflexive_method (quadratic a b a_s b_s c)) ∧
  pareto_indifference (quadratic a b a_s b_s c)
    (reflexive_method (quadratic a b a_s b_s c)) := by
  set a' := a + a_s
  set b' := b + b_s
  simp_all [same_sign, same_vertex_x]
  simp_all [strong_pareto, pareto_indifference]
  simp_all only [strongly_prefers, weakly_prefers, indifferent]
  simp_all [subjective_diff, reflexive_diff]
  simp_all [le_iff_lt_or_eq]
  subst a' b'
  set a' := a + a_s
  set b' := b + b_s
  rw [
    replace_sum_and_difference (fun dx x =>
      0 < dx * (a * x + b) → 0 < dx * (a' * x + b')),
    replace_sum_and_difference (fun dx x =>
      (dx = 0 ∨ a * x + b = 0) → (dx = 0 ∨ a' * x + b' = 0)),
    drop_strong_dx (fun x => a * x + b) (fun x => a' * x + b'),
    drop_indifferent_dx (fun x => a * x + b = 0) (fun x => a' * x + b' = 0)
  ]
  conv in (∀ _, _ < 0 → _) =>
    intro x
    repeat rw [swap_linear]
  rw [preference_conditions, preference_conditions, indifference_conditions]
  simp_all
  by_cases is_a_0 : a = 0
  · by_cases is_a'_0 : a' = 0
    · simp_all [and_assoc]
    · simp_all
      intro h h2
      linarith
  · by_cases is_a'_0 : a' = 0
    · simp_all [antisymm_iff]
      intro h h2
      linarith
    · simp_all
      obtain a_neg | a_pos := lt_or_gt_of_ne is_a_0
      · simp_all [lt_asymm]
        obtain a'_neg | a'_pos := lt_or_gt_of_ne is_a'_0
        · simp_all [le_of_lt, antisymm_iff]
          field_simp
          ring_nf
          simp_all [eq_comm]
        · simp_all [lt_asymm]
      · simp_all [lt_asymm]
        obtain a'_neg | a'_pos := lt_or_gt_of_ne is_a'_0
        · simp_all [lt_asymm]
        · simp_all [le_of_lt, antisymm_iff]
          field_simp
          ring_nf
          simp_all [eq_comm]
