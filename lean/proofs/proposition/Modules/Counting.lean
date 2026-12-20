import Mathlib

open scoped BigOperators

namespace ProjectiveSpectrum

variable {P F H : Type*} [DecidableEq H]

noncomputable def term (e : P → F →₀ ℕ) (p : P) : MvPolynomial F ℤ :=
  MvPolynomial.monomial (e p) 1

noncomputable def wordPolynomial {m : ℕ} (e : P → F →₀ ℕ) (w : Fin m → P) :
    MvPolynomial F ℤ := MvPolynomial.monomial (∑ i, e (w i)) 1

theorem prod_term {m : ℕ} (e : P → F →₀ ℕ) (w : Fin m → P) :
    (∏ i, term e (w i)) = wordPolynomial e w := by
  classical
  rw [wordPolynomial]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, term, MvPolynomial.monomial_mul_monomial, one_mul]

theorem alternating_subsets (s : Finset H) :
    (∑ T ∈ s.powerset, (-1 : ℤ)^T.card) = if s = ∅ then 1 else 0 := by
  classical
  have eq := Finset.prod_sub (R := ℤ) (fun _ : H => 1) (fun _ => 1) s
  simp only [sub_self, Finset.prod_const_one, mul_one] at eq
  rw [← eq]
  by_cases h : s = ∅
  · simp [h]
  · have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
    obtain ⟨a,ha⟩ := hs
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero ha rfl

end ProjectiveSpectrum

namespace ProjectiveSpectrum
variable {P F H : Type*} [Fintype P] [DecidableEq P] [DecidableEq H]

theorem restricted_power (e : P → F →₀ ℕ) (s : Finset P) (m : ℕ) :
    (∑ p ∈ s, term e p)^m =
    ∑ w : Fin m → P, if ∀ i, w i ∈ s then wordPolynomial e w else 0 := by
  classical
  rw [← Finset.sum_filter, Finset.sum_pow']
  have h : Fintype.piFinset (fun _ : Fin m => s) =
      Finset.univ.filter (fun w : Fin m → P => ∀ i, w i ∈ s) := by
    ext w
    simp [Fintype.mem_piFinset]
  rw [h]
  apply Finset.sum_congr rfl
  intro w _
  exact prod_term e w

theorem sieve_polynomial (e : P → F →₀ ℕ) (Hset : Finset H) (rel : P → H → Prop)
    [DecidableRel rel] (m : ℕ) :
    (∑ T ∈ Hset.powerset,
      MvPolynomial.C ((-1 : ℤ)^T.card) *
        (∑ p ∈ Finset.univ.filter (fun p => ∀ h ∈ T, rel p h), term e p)^m)
      = ∑ w : Fin m → P, if ∀ h ∈ Hset, ¬ ∀ i, rel (w i) h then wordPolynomial e w else 0 := by
  classical
  simp_rw [restricted_power, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  let bad := Hset.filter (fun h => ∀ i, rel (w i) h)
  have hsub (T : Finset H) (hT : T ∈ Hset.powerset) :
      (∀ i, w i ∈ Finset.univ.filter (fun p => ∀ h ∈ T, rel p h)) ↔ T ⊆ bad := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_iff, bad]
    rw [Finset.mem_powerset] at hT
    constructor
    · intro h x hx
      exact ⟨hT hx, fun i => h i x hx⟩
    · intro h i x hx
      exact (h hx).2 i
  calc
    _ = ∑ T ∈ Hset.powerset, if T ⊆ bad then MvPolynomial.C ((-1 : ℤ)^T.card) * wordPolynomial e w else 0 := by
      apply Finset.sum_congr rfl
      intro T hT
      by_cases h : T ⊆ bad
      · rw [ite_eq_left ((hsub T hT).mpr h),ite_eq_left h]
      · rw [ite_eq_right (fun b => h ((hsub T hT).mp b)),ite_eq_right h,mul_zero]
    _ = ∑ T ∈ bad.powerset, MvPolynomial.C ((-1 : ℤ)^T.card) * wordPolynomial e w := by
      rw [← Finset.sum_filter]
      congr 1
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.filter_subset _ _), h⟩⟩
    _ = _ := by
      rw [← Finset.sum_mul, ← map_sum, alternating_subsets]
      have h : bad = ∅ ↔ ∀ h ∈ Hset, ¬ ∀ i, rel (w i) h := by
        simp [bad, Finset.filter_eq_empty_iff]
      by_cases hb : bad = ∅
      · rw [ite_eq_left hb,ite_eq_left (h.mp hb),map_one,one_mul]
      · rw [ite_eq_right hb,ite_eq_right (fun he => hb (h.mpr he)),map_zero,zero_mul]

end ProjectiveSpectrum

namespace ProjectiveSpectrum
variable {P F H : Type*} [Fintype P] [DecidableEq P] [DecidableEq F] [DecidableEq H]

theorem sieve_coeff (e : P → F →₀ ℕ) (Hset : Finset H) (rel : P → H → Prop)
    [DecidableRel rel] (m : ℕ) (a : F →₀ ℕ) :
    ((∑ T ∈ Hset.powerset,
      MvPolynomial.C ((-1 : ℤ)^T.card) *
        (∑ p ∈ Finset.univ.filter (fun p => ∀ h ∈ T, rel p h), term e p)^m) : MvPolynomial F ℤ).coeff a
    = ((Finset.univ.filter (fun w : Fin m → P =>
      (∀ h ∈ Hset, ¬ ∀ i, rel (w i) h) ∧ (∑ i, e (w i)) = a)).card : ℤ) := by
  classical
  rw [sieve_polynomial]
  simp only [MvPolynomial.coeff_sum]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : ∀ h ∈ Hset, ¬ ∀ i, rel (w i) h
  · rw [ite_eq_left h, wordPolynomial, MvPolynomial.coeff_monomial]
    by_cases ha : (∑ i, e (w i)) = a
    · rw [ite_eq_left ha, ite_eq_left ⟨h,ha⟩]
      simp
    · rw [ite_eq_right ha, ite_eq_right (fun he => ha he.2)]
  · rw [ite_eq_right h, ite_eq_right (fun he => h he.1)]
    simp

end ProjectiveSpectrum

namespace ProjectiveSpectrum
variable {P F H : Type*} [Fintype P] [DecidableEq P] [DecidableEq F] [DecidableEq H]

theorem budget_coeff (e : P → F →₀ ℕ) (Hset : Finset H) (rel : P → H → Prop)
    [DecidableRel rel] (n : ℕ) (a : F →₀ ℕ) :
    ((∑ T ∈ Hset.powerset, MvPolynomial.C ((-1 : ℤ)^T.card) *
        ∑ m ∈ Finset.range (n+1),
          (∑ p ∈ Finset.univ.filter (fun p => ∀ h ∈ T, rel p h), term e p)^m) : MvPolynomial F ℤ).coeff a
    = ∑ m ∈ Finset.range (n+1), ((Finset.univ.filter (fun w : Fin m → P =>
      (∀ h ∈ Hset, ¬ ∀ i, rel (w i) h) ∧ (∑ i, e (w i)) = a)).card : ℤ) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun m _ => sieve_coeff e Hset rel m a

end ProjectiveSpectrum
