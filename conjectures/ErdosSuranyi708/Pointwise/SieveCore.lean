module

public import conjectures.ErdosSuranyi708.Statement
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


/-! The weight of an integer and the mass of an interval. -/

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve
open Finset

/-- Each occurrence of an active prime contributes a factor of one half. -/
noncomputable def weight (S : Finset ℕ) (t : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (∑ p ∈ S, t.factorization p)

noncomputable def mass (f : ℕ → ℝ) (x L : ℕ) : ℝ := ∑ t ∈ window x L, f t

def smooth (y t : ℕ) : Prop := ∀ r ∈ t.primeFactors, r ≤ y

instance (y t : ℕ) : Decidable (smooth y t) :=
  inferInstanceAs (Decidable (∀ r ∈ t.primeFactors, r ≤ y))

noncomputable def reserve (S : Finset ℕ) (y L : ℕ) : ℝ :=
  mass (fun t ↦ if smooth y t then weight S t else 0) 0 L

theorem weight_nonneg (S : Finset ℕ) (t : ℕ) : 0 ≤ weight S t := by
  unfold weight
  positivity

theorem weight_le_one (S : Finset ℕ) (t : ℕ) : weight S t ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

@[simp] theorem weight_empty (t : ℕ) : weight ∅ t = 1 := by simp [weight]
@[simp] theorem weight_one (S : Finset ℕ) : weight S 1 = 1 := by simp [weight]

theorem weight_mul (S : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weight S (a*b) = weight S a * weight S b := by
  simp [weight, Nat.factorization_mul ha hb, Finset.sum_add_distrib, pow_add]

theorem weight_prime_pow {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (i : ℕ) :
    weight S (p^i) = if p ∈ S then (1/2:ℝ)^i else 1 := by
  classical
  simp [weight, hp.factorization_pow, Finsupp.single_apply, Finset.sum_ite_eq]

theorem weight_insert {S : Finset ℕ} {p : ℕ} (hn : p ∉ S) (t : ℕ) :
    weight (insert p S) t = (1/2:ℝ)^(t.factorization p) * weight S t := by
  simp [weight, Finset.sum_insert hn, pow_add]

theorem mass_nonneg {f : ℕ → ℝ} (hf : ∀ t, 0 ≤ f t) (x L : ℕ) : 0 ≤ mass f x L :=
  Finset.sum_nonneg fun t _ ↦ hf t

@[simp] theorem mass_zero (f : ℕ → ℝ) (x : ℕ) : mass f x 0 = 0 := by simp [mass, window]

theorem mass_add_one (f : ℕ → ℝ) (x L : ℕ) :
    mass f x (L+1) = mass f x L + f (x+L+1) := by
  simp [mass, window, ← Nat.add_assoc, ← insert_Ioc_right_eq_Ioc_add_one, add_comm (f _)]

theorem mass_quotients (f : ℕ → ℝ) (x L : ℕ) {p : ℕ} (hp : 0 < p) :
    (∑ t ∈ window x L, if p ∣ t then f (t/p) else 0) =
      mass f (x/p) ((x+L)/p-x/p) := by
  classical
  have hx : x/p ≤ (x+L)/p := Nat.div_le_div_right (by omega)
  have hend : x / p + ((x+L)/p - x/p) = (x+L)/p := by omega
  rw [← sum_filter, mass]
  apply sum_bij' (fun t _ ↦ t/p) (fun j _ ↦ p*j)
  · intro t ht
    obtain ⟨hw, hd⟩ := mem_filter.mp ht
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hw
    have e := Nat.div_mul_cancel hd
    refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by rwa [e]), ?_⟩
    rw [hend]
    exact Nat.div_le_div_right h₂
  · intro j hj
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
    rw [hend] at h₂
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right ..⟩
    · simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hp).mp h₁
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp h₂
  · intro t ht
    simpa [Nat.mul_comm] using Nat.div_mul_cancel (mem_filter.mp ht).2
  · intro j _
    simp [hp.ne']
  · intro _ _
    rfl

/-- At a quotient t this is the weight lost when p*t acquires its p-factor. -/
noncomputable def loss (S : Finset ℕ) (p t : ℕ) : ℝ :=
  weight S t - weight (insert p S) t / 2

theorem weight_insert_le {S : Finset ℕ} {p : ℕ} (hn : p ∉ S) (t : ℕ) :
    weight (insert p S) t ≤ weight S t := by
  rw [weight_insert hn]
  exact mul_le_of_le_one_left (weight_nonneg _ _) (pow_le_one₀ (by norm_num) (by norm_num))

theorem loss_bounds {S : Finset ℕ} {p : ℕ} (hn : p ∉ S) (t : ℕ) :
    0 ≤ loss S p t ∧ loss S p t ≤ 1 := by
  have h₀ := weight_nonneg S t
  have h₁ := weight_nonneg (insert p S) t
  have h₂ := weight_insert_le hn t
  have h₃ := weight_le_one S t
  unfold loss
  constructor <;> linarith

private theorem new_point {S : Finset ℕ} {p t : ℕ} (hp : p.Prime) (hn : p ∉ S)
    (ht : 0 < t) :
    weight (insert p S) t = weight S t - (if p ∣ t then loss S p (t/p) else 0) := by
  by_cases hd : p ∣ t
  · obtain ⟨m,rfl⟩ := hd
    have hm : m ≠ 0 := by aesop
    have h₁ : weight S p = 1 := by
      simpa [hn] using (weight_prime_pow (S := S) hp 1)
    have h₂ : weight (insert p S) p = 1/2 := by
      simpa using (weight_prime_pow (S := insert p S) hp 1)
    simp [weight_mul _ hp.ne_zero hm, loss, h₁, h₂, hp.pos]
    ring
  · simp [hd, weight_insert hn, Nat.factorization_eq_zero_of_not_dvd hd]

/-- Adding p changes only its multiples. -/
theorem mass_insert {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ S) (x L : ℕ) :
    mass (weight (insert p S)) x L = mass (weight S) x L -
      mass (loss S p) (x/p) ((x+L)/p-x/p) := by
  rw [← mass_quotients _ _ _ hp.pos, mass, mass, ← sum_sub_distrib]
  exact sum_congr rfl fun t ht ↦ new_point hp hn (by have := (mem_Ioc.mp ht).1; omega)

/-- The loss itself satisfies a one-step dilation recurrence. -/
theorem mass_loss {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ S) (x L : ℕ) :
    mass (loss S p) x L = (mass (weight S) x L +
      mass (loss S p) (x/p) ((x+L)/p-x/p)) / 2 := by
  have he : mass (loss S p) x L =
      mass (weight S) x L - mass (weight (insert p S)) x L / 2 := by
    simp [loss, mass, sum_sub_distrib, div_eq_mul_inv, sum_mul]
  rw [he, mass_insert hp hn]
  ring

theorem smooth_mul_prime {p t : ℕ} (hp : p.Prime) (ht : t ≠ 0) :
    smooth p (p*t) ↔ smooth p t := by
  simp [smooth, Nat.primeFactors_mul hp.ne_zero ht, hp.primeFactors]

private theorem smooth_prev {p t : ℕ} (hd : ¬p ∣ t) :
    smooth p t ↔ smooth (p-1) t := by
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ (h q hq).trans (Nat.sub_le ..)⟩
  have hne : q ≠ p := fun eq ↦ hd (eq ▸ Nat.dvd_of_mem_primeFactors hq)
  have := h q hq
  omega

/-- Every new smooth input is p times a smooth quotient, including the further powers of p. -/
theorem reserve_insert {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ S) (L : ℕ) :
    reserve (insert p S) p L = reserve S (p-1) L + reserve (insert p S) p (L/p) / 2 := by
  let f := fun t ↦ if smooth p t then weight (insert p S) t else 0
  have he := mass_quotients f 0 L hp.pos
  simp only [Nat.zero_div, zero_add, tsub_zero] at he
  change mass f 0 L = _ + mass f 0 (L/p) / 2
  rw [← he, div_eq_mul_inv, sum_mul, mass, reserve, mass, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have htpos := (mem_Ioc.mp ht).1
  by_cases hd : p ∣ t
  · obtain ⟨m,rfl⟩ := hd
    have hm : m ≠ 0 := by aesop
    have h₁ : ¬smooth (p-1) (p*m) := by
      intro h
      have h' := h p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right .., htpos.ne'⟩)
      have := hp.pos
      omega
    have h₂ : weight (insert p S) p = 1/2 := by
      simpa using (weight_prime_pow (S := insert p S) hp 1)
    by_cases hs : smooth p m <;>
      simp [f, smooth_mul_prime hp hm, hs, h₁, weight_mul _ hp.ne_zero hm, h₂, hp.pos]; ring
  · simp [f, smooth_prev hd, hd, weight_insert hn, Nat.factorization_eq_zero_of_not_dvd hd]

end ErdosSuranyi708.GeometricSieve
