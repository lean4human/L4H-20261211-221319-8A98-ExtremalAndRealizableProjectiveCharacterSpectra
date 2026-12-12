import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] (k r n : ℕ),
      1 ≤ r → r ≤ k → k ≤ n →
      let V := Fin k → K
      let subspaces : Finset (Submodule K V) :=
        (Finset.univ : Finset V).powerset.image fun A =>
          Submodule.span K (↑A : Set V)
      let points : Finset (Submodule K V) :=
        subspaces.filter fun P => Module.finrank K (↥P) = 1
      let flats : Finset (Submodule K V) :=
        subspaces.filter fun U => Module.finrank K (↥U) = k - r
      let hyperplanes : Finset (Submodule K V) :=
        subspaces.filter fun H => Module.finrank K (↥H) = k - 1
      let spectrum : ∀ {m : ℕ}, (Fin m → ↥points) → Finset ℤ :=
        fun {m} v =>
          (Finset.univ : Finset (↥flats)).image fun U =>
            ((Finset.univ.filter fun i : Fin m => (v i).val ≤ U.val).card : ℤ)
      let realizes : Finset ℤ → Prop :=
        fun S =>
          ∃ (m : ℕ) (v : Fin m → ↥points),
            m ≤ n ∧ iSup (fun i => (v i).val) = ⊤ ∧ spectrum v = S
      let attainableSize : ℕ → Prop :=
        fun d => ∃ S : Finset ℤ, realizes S ∧ S.card = d
      let countingPolynomial : MvPolynomial (↥flats) ℤ :=
        hyperplanes.powerset.sum fun T =>
          let pointPolynomial : MvPolynomial (↥flats) ℤ :=
            (points.filter fun P => ∀ H ∈ T, P ≤ H).sum fun P =>
              MvPolynomial.monomial
                ((Finset.univ : Finset (↥flats)).sum fun U =>
                  Finsupp.single U (if P ≤ U.val then (1 : ℕ) else 0))
                (1 : ℤ)
          (MvPolynomial.C ((-1 : ℤ) ^ T.card) : MvPolynomial (↥flats) ℤ) *
            (Finset.range (n + 1)).sum (fun m => pointPolynomial ^ m)
      let profiles : Finset (↥flats → Fin (n + 1)) := Finset.univ
      let profileImage : (↥flats → Fin (n + 1)) → Finset ℤ :=
        fun a => (Finset.univ : Finset (↥flats)).image fun U => ((a U).val : ℤ)
      let profileCount : (↥flats → Fin (n + 1)) → ℤ :=
        fun a =>
          let exponent : (↥flats) →₀ ℕ :=
            (Finset.univ : Finset (↥flats)).sum fun U => Finsupp.single U (a U).val
          let polynomial : AddMonoidAlgebra ℤ (↥flats →₀ ℕ) := countingPolynomial
          by
            first
            | exact polynomial.coeff exponent
            | exact polynomial.toFinsupp exponent
            | exact polynomial exponent
      let extremalValue : ℕ :=
        ((Finset.Icc 1 flats.card).filter fun j =>
          0 < ((profiles.filter fun a => j ≤ (profileImage a).card).sum profileCount)).card
      ((2 ^ (k - r + 1) ≤ n - r + 1 ∧ ¬ attainableSize flats.card) →
        IsGreatest {d : ℕ | attainableSize d} extremalValue) ∧
      (∀ S : Finset ℤ, realizes S ↔
        0 < ((profiles.filter fun a => profileImage a = S).sum profileCount))
