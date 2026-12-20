import Counting

namespace ProjectiveSpectrum

variable {K : Type*} [Field K] {k : ℕ}
abbrev V (K : Type*) (k : ℕ) := Fin k → K

theorem proper_in_hyperplane (S : Submodule K (V K k)) (hS : S ≠ ⊤) :
    ∃ H : Submodule K (V K k), S ≤ H ∧ Module.finrank K H = k-1 := by
  obtain ⟨H,hH,hSH⟩ := (eq_top_or_exists_le_coatom S).resolve_left hS
  have hv : ∃ v : V K k, v ∉ H := by
    by_contra! h
    exact hH.ne_top (eq_top_iff.mpr fun v _ => h v)
  obtain ⟨v,hv⟩ := hv
  have hlt : H < H ⊔ Submodule.span K {v} := by
    apply lt_of_le_of_ne le_sup_left
    intro he
    apply hv
    rw [he]
    exact (le_sup_right : Submodule.span K {v} ≤ H ⊔ Submodule.span K {v}) (Submodule.subset_span (Set.mem_singleton v))
  have ht := hH.2 _ hlt
  have h := Submodule.finrank_sup_span_singleton (K:=K) hv
  rw [ht,finrank_top,Module.finrank_fin_fun] at h
  exact ⟨H,hSH,by omega⟩

theorem span_iff_no_hyperplane (hk : 1 ≤ k) {m : ℕ} (w : Fin m → Submodule K (V K k)) :
    (⨆ i,w i)=⊤ ↔ ∀ H : Submodule K (V K k), Module.finrank K H=k-1 → ¬ ∀ i,w i ≤ H := by
  constructor
  · intro h H hH hh
    have e : (⊤ : Submodule K (V K k)) ≤ H := h ▸ iSup_le hh
    have htop := top_le_iff.mp e
    rw [htop,finrank_top,Module.finrank_fin_fun] at hH
    omega
  · intro h
    by_contra hn
    obtain ⟨H,hH,hHd⟩ := proper_in_hyperplane _ hn
    exact h H hHd (fun i => (le_iSup w i).trans hH)

end ProjectiveSpectrum

namespace ProjectiveSpectrum

variable {K : Type*} [Field K] [Fintype K] {k : ℕ}

noncomputable def subspaces (K : Type*) [Field K] [Fintype K] (k : ℕ) :
    Finset (Submodule K (V K k)) := by
  classical
  exact (Finset.univ : Finset (V K k)).powerset.image fun A => Submodule.span K (↑A : Set (V K k))

theorem mem_subspaces (S : Submodule K (V K k)) : S ∈ subspaces K k := by
  classical
  unfold subspaces
  apply Finset.mem_image.mpr
  refine ⟨(S : Set (V K k)),?_,Submodule.span_eq S⟩
  change (S : Set (V K k)) ∈ ((Finset.univ : Finset (V K k)).powerset.sup fun a => ({(↑a : Set (V K k))} : Finset (Set (V K k))))
  rw [Finset.mem_sup]
  exact ⟨(S : Set (V K k)).toFinset,Finset.mem_powerset.mpr (Finset.subset_univ _),by simpa only [Finset.mem_singleton] using (Set.coe_toFinset (S : Set (V K k))).symm⟩



noncomputable def points (K : Type*) [Field K] [Fintype K] (k : ℕ) := by
  classical
  exact (subspaces K k).filter fun (P : Submodule K (V K k)) => Module.finrank K (↥P)=1

noncomputable def flats (K : Type*) [Field K] [Fintype K] (k r : ℕ) := by
  classical
  exact (subspaces K k).filter fun (U : Submodule K (V K k)) => Module.finrank K (↥U)=k-r

noncomputable def hyperplanes (K : Type*) [Field K] [Fintype K] (k : ℕ) := by
  classical
  exact (subspaces K k).filter fun (H : Submodule K (V K k)) => Module.finrank K (↥H)=k-1

theorem hyperplanes_spec (H : Submodule K (V K k)) :
    H ∈ hyperplanes K k ↔ Module.finrank K H=k-1 := by
  classical
  simp only [hyperplanes,Finset.mem_filter,mem_subspaces,true_and]

theorem points_spec (P : Submodule K (V K k)) :
    P ∈ points K k ↔ Module.finrank K P=1 := by
  classical
  simp only [points,Finset.mem_filter,mem_subspaces,true_and]

theorem span_iff_sieve (hk : 1 ≤ k) {m : ℕ} (w : Fin m → ↥(points K k)) :
    (⨆ i,(w i).val)=⊤ ↔ ∀ H ∈ hyperplanes K k, ¬ ∀ i,(w i).val ≤ H := by
  rw [span_iff_no_hyperplane hk]
  simp only [hyperplanes_spec]

theorem spanning_word (k : ℕ) :
    ∃ w : Fin k → ↥(points K k), (⨆ i,(w i).val)=⊤ := by
  classical
  let b := Pi.basisFun K (Fin k)
  let w (i : Fin k) : ↥(points K k) :=
    ⟨Submodule.span K {b i},(points_spec _).mpr (finrank_span_singleton (b.ne_zero i))⟩
  refine ⟨w,?_⟩
  change (⨆ i,Submodule.span K {b i})=⊤
  rw [← Submodule.span_iUnion]
  simpa only [Set.iUnion_singleton_eq_range] using b.span_eq

end ProjectiveSpectrum
