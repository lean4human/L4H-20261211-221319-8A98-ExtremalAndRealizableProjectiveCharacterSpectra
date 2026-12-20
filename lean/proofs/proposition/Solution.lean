import Target
import Character

open ProjectiveSpectrum

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro K _ _ k r n hr hk hn
  have hk' : 1 ≤ k := hr.trans hk
  let F := ↥(flats K k r)
  let pc : (F → Fin (n+1)) → ℤ := originalCount
  have hp : pc = profileCount K k r n := funext originalCount_eq
  change ((2^(k-r+1) ≤ n-r+1 ∧ ¬ (∃ S : Finset ℤ, realizes K k r n S ∧ S.card=(flats K k r).card)) →
      IsGreatest {d : ℕ | ∃ S : Finset ℤ, realizes K k r n S ∧ S.card=d}
      ((Finset.Icc 1 (flats K k r).card).filter fun j =>
        0 < ((Finset.univ.filter fun a : F → Fin (n+1) => j ≤ (imageProfile a).card).sum pc)).card) ∧
    (∀ S : Finset ℤ, realizes K k r n S ↔
      0 < ((Finset.univ.filter fun a : F → Fin (n+1) => imageProfile a=S).sum pc))
  rw [hp]
  exact ⟨fun _ => extremal hk' hn,realizes_iff hk'⟩
