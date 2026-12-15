import StatementAudit

/-!
A second formulation of Erdős–Nathanson (1988), Part 3, Problem 3.

The question below has no project-specific symbols in its type. It uses
nondecreasing lists, including repeated terms, just as on page 1. The
lower bound on the maximum means that there exists a disjoint family
of at least the given size. This avoids any convention for suprema.

The second theorem isolates the finite-filler obstruction in the
comparison with Turturean. It does not depend on a result of his paper.
-/

namespace SourceCheck

/-- Even if we restrict attention to infinite sets of positive integers,
there is no logarithmic threshold entailing a minimal subbasis. -/
theorem no_threshold (h : ℕ) (hh : 3 ≤ h) :
    let rep := fun (A : Set ℕ) (n : ℕ) (l : List ℕ) =>
      l.length = h ∧ l.Pairwise (· ≤ ·) ∧ l.sum = n ∧ ∀ x ∈ l, x ∈ A
    let basis := fun A => ∃ N : ℕ, ∀ n ≥ N, ∃ l, rep A n l
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, A.Infinite → 0 ∉ A → basis A →
      (∃ N : ℕ, ∀ n ≥ N, ∃ L : Finset (List ℕ),
        c * Real.log n ≤ (L.card : ℝ) ∧ (∀ l ∈ L, rep A n l) ∧
        ∀ l ∈ L, ∀ m ∈ L, l ≠ m → List.Disjoint l m) →
      ∃ D ⊆ A, basis D ∧ ∀ B ⊂ D, ¬basis B := by
  classical
  intro rep basis
  let order : Multiset ℕ → List ℕ := Multiset.sort (· ≤ ·)
  have convert (A : Set ℕ) (n : ℕ) (u : Multiset ℕ)
      (hu : u.card = h) (hs : u.sum = n) (ha : ∀ x ∈ u, x ∈ A) :
      rep A n (order u) := by
    refine ⟨(Multiset.length_sort (s := u) (· ≤ ·)).trans hu, Multiset.sort_sorted _ u, ?_, ?_⟩
    · rw [← Multiset.sum_coe]
      exact (congrArg Multiset.sum (Multiset.sort_eq (· ≤ ·) u)).trans hs
    · exact fun x hx => ha x ((Multiset.mem_sort (· ≤ ·)).mp hx)
  have agree (A : Set ℕ) : basis A ↔
      ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, u.card = h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ A := by
    constructor
    · rintro ⟨N,hN⟩
      refine ⟨N,?_⟩
      intro n hn
      obtain ⟨l,hl,_,hs,ha⟩ := hN n hn
      exact ⟨l,(Multiset.coe_card _).trans hl,(Multiset.sum_coe _).trans hs,
        fun x hx => ha x (Multiset.mem_coe.mp hx)⟩
    · rintro ⟨N,hN⟩
      refine ⟨N,?_⟩
      intro n hn
      obtain ⟨u,hu,hs,ha⟩ := hN n hn
      exact ⟨order u,convert A n u hu hs ha⟩
  rintro ⟨c,hc,claim⟩
  obtain ⟨A,hinf,hpos,hA,_,⟨_,_,many⟩,_,_,smaller,_⟩ :=
    StatementAudit.disjoint_counterexample h hh
  obtain ⟨N,hN⟩ := many c hc
  have pack : ∀ n ≥ N, ∃ L : Finset (List ℕ), c * Real.log n ≤ (L.card : ℝ) ∧
      (∀ l ∈ L, rep A n l) ∧ ∀ l ∈ L, ∀ m ∈ L, l ≠ m → List.Disjoint l m := by
    intro n hn
    obtain ⟨F,_,hf,valid,separate⟩ := hN n hn
    refine ⟨F.image order,?_,?_,?_⟩
    · have injective : Function.Injective order := by
        intro u v he
        exact (Multiset.sort_eq (· ≤ ·) u).symm.trans
          ((congrArg (fun l : List ℕ => (l : Multiset ℕ)) he).trans
            (Multiset.sort_eq (· ≤ ·) v))
      rw [Finset.card_image_of_injective _ injective]
      exact hf
    · intro l hl
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨he,hs,_,ha⟩ := valid u hu
      exact convert A n u he hs ha
    · intro l hl m hm hne
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
      intro x hx hy
      exact hne (congrArg order (separate u hu v hv x
        ((Multiset.mem_sort (· ≤ ·)).mp hx) ((Multiset.mem_sort (· ≤ ·)).mp hy)))
  obtain ⟨D,hd,hbasis,hmin⟩ := claim A hinf hpos ((agree A).mpr hA) ⟨N,pack⟩
  obtain ⟨B,hsub,hB⟩ := smaller D hd ((agree D).mp hbasis)
  exact hmin B hsub ((agree B).mpr hB)

open DisjointBasis.Source

/-- For A contained in a dilation by M together with a finite filler F,
the disjoint count is bounded on all nonmultiples and hence on an
unbounded arithmetic progression. -/
theorem finite_fillers {h M : ℕ} (hh : 0 < h) (hM : 2 ≤ M)
    (A : Set ℕ) (F : Finset ℕ) (ha : ∀ x ∈ A, M ∣ x ∨ x ∈ F) :
    (∀ n : ℕ, ¬ M ∣ n → f A h n ≤ F.card) ∧
      ∀ N : ℕ, ∃ n ≥ N, f A h n ≤ F.card := by
  have bound (n : ℕ) (hn : ¬ M ∣ n) : f A h n ≤ F.card := by
    obtain ⟨G,hg,eq⟩ := attained hh A n
    rw [← eq]
    apply hg.bound
    intro u hu
    by_contra hit
    obtain ⟨_,hs,he⟩ := hg.1 u hu
    apply hn
    rw [← hs]
    exact Multiset.dvd_sum fun x hx => (ha x (he x hx)).resolve_right
      fun hF => hit ⟨x,hx,hF⟩
  refine ⟨bound,?_⟩
  intro N
  have := Nat.le_mul_of_pos_left N (show 0 < M by omega)
  refine ⟨M*N+1,by omega,bound _ ?_⟩
  intro hdiv
  have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right M N)).mpr hdiv)
  omega

/-- The same obstruction with no length restriction. In particular it
bounds disjoint families whose members can have different lengths ≤ h. -/
theorem finite_fillers_any_length {M n : ℕ} (hn : ¬ M ∣ n)
    (A : Set ℕ) (F : Finset ℕ) (ha : ∀ x ∈ A, M ∣ x ∨ x ∈ F)
    (U : Finset (Multiset ℕ))
    (valid : ∀ u ∈ U, u.sum = n ∧ ∀ x ∈ u, x ∈ A)
    (separate : ∀ u ∈ U, ∀ v ∈ U, ∀ x ∈ u, x ∈ v → u = v) :
    U.card ≤ F.card := by
  classical
  have pick : ∀ u : Multiset ℕ, ∃ x, u ∈ U → x ∈ u ∧ x ∈ F := by
    intro u
    by_cases hu : u ∈ U
    · have hit : ∃ x ∈ u, x ∈ F := by
        by_contra hno
        apply hn
        rw [← (valid u hu).1]
        exact Multiset.dvd_sum fun x hx => (ha x ((valid u hu).2 x hx)).resolve_right
          fun hF => hno ⟨x,hx,hF⟩
      obtain ⟨x,hx,hF⟩ := hit
      exact ⟨x,fun _ => ⟨hx,hF⟩⟩
    · exact ⟨0,fun h => (hu h).elim⟩
  choose p hp using pick
  apply Finset.card_le_card_of_injOn p (fun u hu => (hp u hu).2)
  intro u hu v hv he
  exact separate u hu v hv _ (hp u hu).1 (he.symm ▸ (hp v hv).1)

#print axioms no_threshold
#print axioms finite_fillers
#print axioms finite_fillers_any_length
end SourceCheck
