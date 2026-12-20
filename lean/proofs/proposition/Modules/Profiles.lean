import Geometry
import Counting

namespace ProjectiveSpectrum
open scoped BigOperators

variable {P F : Type*} [Fintype F] [DecidableEq F]

noncomputable def encode (a : F → ℕ) : F →₀ ℕ :=
  ∑ x, Finsupp.single x (a x)

theorem encode_apply (a : F → ℕ) (x : F) : encode a x = a x := by
  classical
  simp [encode, Finsupp.finsetSum_apply, Finsupp.single_apply]

noncomputable def incidence (rel : P → F → Prop) (p : P) : F →₀ ℕ := by
  classical
  exact encode fun f => if rel p f then 1 else 0

noncomputable def countAt {m : ℕ} (rel : P → F → Prop) (w : Fin m → P) (f : F) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => rel (w i) f).card

omit [Fintype F] [DecidableEq F] in
theorem countAt_le {m : ℕ} (rel : P → F → Prop) (w : Fin m → P) (f : F) : countAt rel w f ≤ m := by
  classical
  unfold countAt
  simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin m))) (p := fun i => rel (w i) f)

theorem incidence_sum {m : ℕ} (rel : P → F → Prop) (w : Fin m → P) :
    (∑ i, incidence rel (w i)) = encode (countAt rel w) := by
  classical
  ext f
  simp only [Finsupp.finsetSum_apply, incidence, encode_apply, countAt, Finset.card_filter]

theorem encode_injective : Function.Injective (encode (F:=F)) := by
  intro a b h
  funext f
  simpa only [encode_apply] using congrArg (fun x : F →₀ ℕ => x f) h

end ProjectiveSpectrum

namespace ProjectiveSpectrum
variable {P F H : Type*} [Fintype P] [DecidableEq P] [DecidableEq F] [DecidableEq H]

noncomputable def countPolynomial (e : P → F →₀ ℕ) (Hset : Finset H) (rel : P → H → Prop) (n : ℕ) :
    MvPolynomial F ℤ := by
  classical
  exact ∑ T ∈ Hset.powerset, MvPolynomial.C ((-1 : ℤ)^T.card) *
    ∑ m ∈ Finset.range (n+1), (∑ p ∈ Finset.univ.filter (fun p => ∀ h ∈ T, rel p h), term e p)^m

theorem coeff_nonnegative (e : P → F →₀ ℕ) (Hset : Finset H) (rel : P → H → Prop)
    (n : ℕ) (a : F →₀ ℕ) : 0 ≤ (countPolynomial e Hset rel n).coeff a := by
  classical
  rw [countPolynomial,budget_coeff]
  positivity

theorem coeff_positive (e : P → F →₀ ℕ) (Hset : Finset H) (rel : P → H → Prop)
    (n : ℕ) (a : F →₀ ℕ) : 0 < (countPolynomial e Hset rel n).coeff a ↔
      ∃ m : ℕ, m ≤ n ∧ ∃ w : Fin m → P,
        (∀ h ∈ Hset, ¬ ∀ i, rel (w i) h) ∧ (∑ i, e (w i)) = a := by
  classical
  rw [countPolynomial,budget_coeff]
  simp only [Finset.sum_pos_iff_of_nonneg (fun _ _ => Int.natCast_nonneg _),
    Finset.mem_range, Int.natCast_pos, Finset.card_pos, Nat.lt_succ_iff]
  simp [Finset.Nonempty]

end ProjectiveSpectrum
