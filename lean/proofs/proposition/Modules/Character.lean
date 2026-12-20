import Profiles

namespace ProjectiveSpectrum

variable {K : Type*} [Field K] [Fintype K] {k r n : ℕ}

noncomputable def profileCount (K : Type*) [Field K] [Fintype K] (k r n : ℕ)
    (a : ↥(flats K k r) → Fin (n+1)) : ℤ := by
  classical
  exact (countPolynomial
    (incidence (fun (P : ↥(points K k)) (U : ↥(flats K k r)) => P.val ≤ U.val))
    (hyperplanes K k) (fun P H => P.val ≤ H) n).coeff
    (encode fun U => (a U).val)

noncomputable def imageProfile (a : ↥(flats K k r) → Fin (n+1)) : Finset ℤ := by
  classical
  exact Finset.univ.image fun U => ((a U).val : ℤ)

noncomputable def spectrum {m : ℕ} (w : Fin m → ↥(points K k)) (r : ℕ) : Finset ℤ := by
  classical
  exact Finset.univ.image fun U : ↥(flats K k r) => (countAt (fun P U => P.val ≤ U.val) w U : ℤ)

def realizes (K : Type*) [Field K] [Fintype K] (k r n : ℕ) (S : Finset ℤ) : Prop :=
  ∃ m : ℕ, ∃ w : Fin m → ↥(points K k), m ≤ n ∧ (⨆ i,(w i).val)=⊤ ∧ spectrum w r=S

theorem profile_nonneg (a : ↥(flats K k r) → Fin (n+1)) : 0 ≤ profileCount K k r n a := by
  classical
  exact coeff_nonnegative _ _ _ _ _

theorem profile_pos (hk : 1 ≤ k) (a : ↥(flats K k r) → Fin (n+1)) :
    0 < profileCount K k r n a ↔
      ∃ m : ℕ, m ≤ n ∧ ∃ w : Fin m → ↥(points K k),
        (⨆ i,(w i).val)=⊤ ∧ ∀ U : ↥(flats K k r),
          countAt (fun P U => P.val ≤ U.val) w U = (a U).val := by
  classical
  unfold profileCount
  rw [coeff_positive]
  constructor
  · rintro ⟨m,hm,w,hw,he⟩
    refine ⟨m,hm,w,(span_iff_sieve hk w).mpr hw,?_⟩
    rw [incidence_sum] at he
    exact congrFun (encode_injective he)
  · rintro ⟨m,hm,w,hw,he⟩
    refine ⟨m,hm,w,(span_iff_sieve hk w).mp hw,?_⟩
    rw [incidence_sum]
    exact congrArg encode (funext he)

theorem realizes_iff (hk : 1 ≤ k) (S : Finset ℤ) :
    realizes K k r n S ↔
      0 < ((Finset.univ.filter fun a : ↥(flats K k r) → Fin (n+1) => imageProfile a = S).sum (profileCount K k r n)) := by
  classical
  rw [Finset.sum_pos_iff_of_nonneg (fun a _ => profile_nonneg a)]
  constructor
  · rintro ⟨m,w,hm,hw,hS⟩
    let a (U : ↥(flats K k r)) : Fin (n+1) := ⟨countAt (fun P U => P.val ≤ U.val) w U,
      Nat.lt_succ_of_le ((countAt_le _ _ _).trans hm)⟩
    refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,(profile_pos hk a).mpr ⟨m,hm,w,hw,fun _=>rfl⟩⟩
    exact hS
  · rintro ⟨a,ha,hp⟩
    have ha' := (Finset.mem_filter.mp ha).2
    obtain ⟨m,hm,w,hw,he⟩ := (profile_pos hk a).mp hp
    refine ⟨m,w,hm,hw,?_⟩
    unfold spectrum imageProfile at *
    simpa only [he] using ha'

end ProjectiveSpectrum

namespace ProjectiveSpectrum
variable {K : Type*} [Field K] [Fintype K] {k r n : ℕ}

theorem threshold_pos (hk : 1 ≤ k) (j : ℕ) :
    0 < ((Finset.univ.filter fun a : ↥(flats K k r) → Fin (n+1) =>
      j ≤ (imageProfile a).card).sum (profileCount K k r n)) ↔
      ∃ S : Finset ℤ, realizes K k r n S ∧ j ≤ S.card := by
  classical
  rw [Finset.sum_pos_iff_of_nonneg (fun a _ => profile_nonneg a)]
  constructor
  · rintro ⟨a,ha,hp⟩
    refine ⟨imageProfile a, (realizes_iff hk _).mpr ?_,(Finset.mem_filter.mp ha).2⟩
    rw [Finset.sum_pos_iff_of_nonneg (fun a _ => profile_nonneg a)]
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,hp⟩
  · rintro ⟨S,hS,hj⟩
    rw [realizes_iff hk S,Finset.sum_pos_iff_of_nonneg (fun a _ => profile_nonneg a)] at hS
    obtain ⟨a,ha,hp⟩ := hS
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [(Finset.mem_filter.mp ha).2]⟩,hp⟩

theorem extremal (hk : 1 ≤ k) (hn : k ≤ n) :
    IsGreatest {d : ℕ | ∃ S : Finset ℤ, realizes K k r n S ∧ S.card=d}
      ((Finset.Icc 1 (flats K k r).card).filter fun j =>
         0 < ((Finset.univ.filter fun a : ↥(flats K k r) → Fin (n+1) =>
          j ≤ (imageProfile a).card).sum (profileCount K k r n))).card := by
  classical
  let A : Set ℕ := {d | ∃ S : Finset ℤ, realizes K k r n S ∧ S.card=d}
  have hbound : ∀ d ∈ A, d ≤ (flats K k r).card := by
    rintro d ⟨S,⟨m,w,hm,hw,hS⟩,rfl⟩
    rw [← hS]
    exact (Finset.card_image_le).trans (by simp)
  have hnon : A.Nonempty := by
    obtain ⟨w,hw⟩ := spanning_word (K:=K) k
    exact ⟨(spectrum w r).card,spectrum w r,⟨k,w,hn,hw,rfl⟩,rfl⟩
  have hb : A.Finite := (Set.finite_Iic (flats K k r).card).subset hbound
  obtain ⟨hmax,hle⟩ := hnon.isGreatest_csSup hb
  let D := sSup A
  have hd : D ≤ (flats K k r).card := hbound _ hmax
  have he : ((Finset.Icc 1 (flats K k r).card).filter fun j =>
         0 < ((Finset.univ.filter fun a : ↥(flats K k r) → Fin (n+1) =>
          j ≤ (imageProfile a).card).sum (profileCount K k r n))) = Finset.Icc 1 D := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_Icc,threshold_pos hk]
    constructor
    · rintro ⟨⟨hj,_⟩,S,hS,hj'⟩
      exact ⟨hj,hj'.trans (hle ⟨S,hS,rfl⟩)⟩
    · rintro ⟨hj,hj'⟩
      obtain ⟨S,hS,hSd⟩ := hmax
      exact ⟨⟨hj,hj'.trans hd⟩,S,hS,hSd.symm ▸ hj'⟩
  rw [he,Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  exact ⟨hmax,hle⟩

end ProjectiveSpectrum

namespace ProjectiveSpectrum
variable {K : Type*} [Field K] [Fintype K] {k r : ℕ}

theorem point_sum (T : Finset (Submodule K (V K k))) : by
  classical
  exact (∑ p ∈ (points K k).filter (fun p => ∀ h ∈ T,p≤h),
      MvPolynomial.monomial (encode fun U : ↥(flats K k r) => if p≤U.val then 1 else 0) (1:ℤ)) =
    ∑ p ∈ Finset.univ.filter (fun p : ↥(points K k) => ∀ h ∈ T,p.val≤h),
      term (incidence fun (p : ↥(points K k)) (U : ↥(flats K k r)) => p.val≤U.val) p := by
  classical
  apply Finset.sum_bij (fun p hp => (⟨p,(Finset.mem_filter.mp hp).1⟩ : ↥(points K k)))
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
  · intro a ha b hb he
    exact congrArg Subtype.val he
  · intro b hb
    exact ⟨b.val,Finset.mem_filter.mpr ⟨b.property,(Finset.mem_filter.mp hb).2⟩,Subtype.ext rfl⟩
  · intro p hp
    rfl

end ProjectiveSpectrum

namespace ProjectiveSpectrum
variable {K : Type*} [Field K] [Fintype K] {k r n : ℕ}

noncomputable def originalPointPolynomial (T : Finset (Submodule K (V K k))) :
    MvPolynomial (↥(flats K k r)) ℤ := by
  classical
  exact ∑ p ∈ (points K k).filter (fun p => ∀ h ∈ T,p≤h),
    MvPolynomial.monomial (encode fun U : ↥(flats K k r) => if p≤U.val then 1 else 0) 1

theorem originalPoint_eq (T : Finset (Submodule K (V K k))) : by
  classical
  exact originalPointPolynomial (r:=r) T =
    ∑ p ∈ Finset.univ.filter (fun p : ↥(points K k) => ∀ h ∈ T,p.val≤h),
      term (incidence fun (p : ↥(points K k)) (U : ↥(flats K k r)) => p.val≤U.val) p := by
  classical
  exact point_sum T

noncomputable def originalCount (a : ↥(flats K k r) → Fin (n+1)) : ℤ := by
  classical
  exact ((∑ T ∈ (hyperplanes K k).powerset,
    MvPolynomial.C ((-1 : ℤ)^T.card) *
    ∑ m ∈ Finset.range (n+1), (originalPointPolynomial (r:=r) T)^m) :
      MvPolynomial (↥(flats K k r)) ℤ).coeff (encode fun U => (a U).val)

theorem originalCount_eq (a : ↥(flats K k r) → Fin (n+1)) :
    originalCount a = profileCount K k r n a := by
  classical
  unfold originalCount profileCount countPolynomial
  simp_rw [originalPoint_eq]

end ProjectiveSpectrum
