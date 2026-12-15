import StrictMain

/-!
Independent review probe for the strict extension (audits/strict-review).

It loads the compiled strict modules and the compiled original modules
read-only and derives consequences in the conventions of Erdős, Nathanson and
Tetali, Acta Arith. 69 (1995):
* p. 243 `r'_A(n)`: strict representations `0 < a₁ < ⋯ < a_k`, counted here
  as k-element finite sets of positive elements of A with sum n;
* p. 243 strict and ordinary asymptotic bases of order k, with exactly k terms;
* pp. 243–244 minimality: removing any single element destroys the property.
It also checks the order of the quantifiers on P, the growth clause shared with
the frozen theorem, and two small kernel decisions of the new finite search.
-/

namespace StrictReview
open DisjointBasis

/-- The new witness. -/
def A (h : ℕ) : Set ℕ := {n : ℕ | Strict.member h n = true}

theorem nodup_sum {u : Multiset ℕ} (hu : u.Nodup) : u.toFinset.sum id = u.sum := by
  rw [← Finset.sum_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hu]

/-! ## 1. Strict counts (ENT95 p. 243, the hypothesis on p. 257) -/

/-- `r'_A(n)`: k-element sets of positive elements of A with sum n. -/
def strictCount (h n : ℕ) : ℕ :=
  (((Finset.range (n+1)).powersetCard h).filter
    (fun s => s.sum id = n ∧ ∀ x ∈ s, 0 < x ∧ Strict.member h x = true)).card

/-- The strict count beats every multiple of log n, with strict inequality. -/
theorem strict_counts (h : ℕ) (hh : 3 ≤ h) :
    ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, C * Real.log n < (strictCount h n : ℝ) := by
  intro C hC
  obtain ⟨-, h0, -, pack⟩ := Strict.quantitative h hh
  obtain ⟨N, hN⟩ := pack (2*C) (by positivity)
  refine ⟨max N 2, fun n hn => ?_⟩
  obtain ⟨F, -, hlog, hval, -⟩ := hN n ((le_max_left _ _).trans hn)
  have hle : F.card ≤ strictCount h n := by
    unfold strictCount
    refine Finset.card_le_card_of_injOn (fun u => u.toFinset) ?_ ?_
    · intro u hu
      obtain ⟨hc, hs, hnd, hm⟩ := hval u (Finset.mem_coe.mp hu)
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro x hx
        rw [Multiset.mem_toFinset] at hx
        have := Multiset.le_sum_of_mem hx
        rw [Finset.mem_range]
        omega
      · rw [Multiset.toFinset_card_of_nodup hnd, hc]
      · rw [nodup_sum hnd, hs]
      · intro x hx
        have hxA := hm x (Multiset.mem_toFinset.mp hx)
        exact ⟨Nat.pos_of_ne_zero fun e => h0 (e ▸ hxA), hxA⟩
    · intro u hu v hv he
      have hnu := (hval u (Finset.mem_coe.mp hu)).2.2.1
      have hnv := (hval v (Finset.mem_coe.mp hv)).2.2.1
      have e : u.toFinset.val = v.toFinset.val := congrArg Finset.val he
      rwa [Multiset.toFinset_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnu,
        Multiset.dedup_eq_self.mpr hnv] at e
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hpos : 0 < Real.log n := Real.log_pos hn1
  have hcast : (F.card : ℝ) ≤ strictCount h n := by exact_mod_cast hle
  nlinarith [mul_pos hC hpos]

/-! ## 2. Strict bases and minimality (ENT95 pp. 243–244) -/

/-- Strict asymptotic basis of order k: k distinct positive summands from D. -/
def StrictBasis (D : Set ℕ) (k : ℕ) : Prop :=
  ∃ n₁ : ℕ, ∀ n ≥ n₁, ∃ s : Finset ℕ, s.card = k ∧ s.sum id = n ∧ ∀ x ∈ s, 0 < x ∧ x ∈ D

/-- Minimal strict basis: removing any one element destroys the property. -/
def MinimalStrict (D : Set ℕ) (k : ℕ) : Prop :=
  StrictBasis D k ∧ ∀ a ∈ D, ¬ StrictBasis (D \ {a}) k

theorem ent95_strict (h : ℕ) (hh : 3 ≤ h) :
    StrictBasis (A h) h ∧ ¬ ∃ D ⊆ A h, MinimalStrict D h := by
  obtain ⟨-, h0, -, -⟩ := Strict.quantitative h hh
  obtain ⟨hb, hdel, -⟩ := Strict.no_minimal_strict h hh
  have conv : ∀ D : Set ℕ, D ⊆ A h → ∀ N : ℕ, (∀ n ≥ N, ∃ u : Multiset ℕ, h ≤ u.card ∧
      u.card ≤ h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ D) → StrictBasis D h := by
    intro D hD N hN
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨u, h1, h2, hs, hnd, hm⟩ := hN n hn
    refine ⟨u.toFinset, ?_, ?_, fun x hx => ?_⟩
    · rw [Multiset.toFinset_card_of_nodup hnd]; omega
    · rw [nodup_sum hnd, hs]
    · have hxD := hm x (Multiset.mem_toFinset.mp hx)
      exact ⟨Nat.pos_of_ne_zero fun e => h0 (e ▸ hD hxD), hxD⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨N, hN⟩ := hb
    exact conv _ subset_rfl N hN
  · rintro ⟨D, hD, ⟨N, hN⟩, hmin⟩
    obtain ⟨s, hs, -, hm⟩ := hN N le_rfl
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    have haD := (hm a ha).2
    have hfin : (D \ {n : ℕ | Strict.member h n = true}).Finite :=
      Set.finite_empty.subset (fun x hx => (hx.2 (hD hx.1)).elim)
    have short : ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, 1 ≤ u.card ∧ u.card ≤ h ∧
        u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ D := by
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨t, ht, hts, htm⟩ := hN n hn
      exact ⟨t.val, show 1 ≤ t.card by omega, show t.card ≤ h by omega,
        (Finset.sum_val t).trans hts, t.nodup, fun x hx => (htm x hx).2⟩
    obtain ⟨M, hM⟩ := hdel D hfin short {a} (Set.finite_singleton a)
    exact hmin a haD (conv (D \ {a}) (fun x hx => hD hx.1) M hM)

/-! ## 3. Ordinary bases with nondecreasing tuples (ENT95 p. 243), same set -/

def OrdinaryBasis (D : Set ℕ) (k : ℕ) : Prop :=
  ∃ n₁ : ℕ, ∀ n ≥ n₁, ∃ l : List ℕ, l.length = k ∧ l.Pairwise (· ≤ ·) ∧ l.sum = n ∧
    ∀ x ∈ l, 0 < x ∧ x ∈ D

def MinimalOrdinary (D : Set ℕ) (k : ℕ) : Prop :=
  OrdinaryBasis D k ∧ ∀ a ∈ D, ¬ OrdinaryBasis (D \ {a}) k

theorem ent95_ordinary (h : ℕ) (hh : 3 ≤ h) :
    OrdinaryBasis (A h) h ∧ ¬ ∃ D ⊆ A h, MinimalOrdinary D h := by
  obtain ⟨-, h0, -, -⟩ := Strict.quantitative h hh
  obtain ⟨hb, hdel, -⟩ := Strict.every_rule h hh (fun _ => True) (fun _ _ _ => trivial)
  have conv : ∀ D : Set ℕ, D ⊆ A h → ∀ N : ℕ, (∀ n ≥ N, ∃ u : Multiset ℕ, h ≤ u.card ∧
      u.card ≤ h ∧ u.sum = n ∧ True ∧ ∀ x ∈ u, x ∈ D) → OrdinaryBasis D h := by
    intro D hD N hN
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨u, h1, h2, hs, -, hm⟩ := hN n hn
    refine ⟨u.sort (· ≤ ·), ?_, Multiset.sort_sorted _ u, ?_, fun x hx => ?_⟩
    · rw [Multiset.length_sort]; omega
    · rw [← Multiset.sum_coe, Multiset.sort_eq, hs]
    · have hxD := hm x ((Multiset.mem_sort _).mp hx)
      exact ⟨Nat.pos_of_ne_zero fun e => h0 (e ▸ hD hxD), hxD⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨N, hN⟩ := hb
    exact conv _ subset_rfl N hN
  · rintro ⟨D, hD, ⟨N, hN⟩, hmin⟩
    obtain ⟨l, hl, -, -, hm⟩ := hN N le_rfl
    obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (show 0 < l.length by omega)
    have haD := (hm a ha).2
    have hfin : (D \ {n : ℕ | Strict.member h n = true}).Finite :=
      Set.finite_empty.subset (fun x hx => (hx.2 (hD hx.1)).elim)
    have short : ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, 1 ≤ u.card ∧ u.card ≤ h ∧
        u.sum = n ∧ True ∧ ∀ x ∈ u, x ∈ D := by
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨q, hq, -, hqs, hqm⟩ := hN n hn
      exact ⟨q, by rw [Multiset.coe_card]; omega, by rw [Multiset.coe_card]; omega,
        by rw [Multiset.sum_coe]; exact hqs, trivial,
        fun x hx => (hqm x (Multiset.mem_coe.mp hx)).2⟩
    obtain ⟨M, hM⟩ := hdel D hfin short {a} (Set.finite_singleton a)
    exact hmin a haD (conv (D \ {a}) (fun x hx => hD hx.1) M hM)

/-! ## 4. One set before every rule P (order of quantifiers) -/

theorem one_set_all_rules (h : ℕ) (hh : 3 ≤ h) :
    ∃ S : Set ℕ, (∀ x ∈ S, 0 < x) ∧ ∀ P : Multiset ℕ → Prop,
      (∀ u, u.card = h → u.Nodup → P u) →
      ∀ D : Set ℕ, (D \ S).Finite →
        (∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, 1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧ P u ∧
          ∀ x ∈ u, x ∈ D) →
        ∀ F : Set ℕ, F.Finite →
          ∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, u.card = h ∧ u.sum = n ∧ P u ∧
            ∀ x ∈ u, x ∈ D \ F := by
  refine ⟨A h, ?_, fun P hP D hD hb F hF => ?_⟩
  · obtain ⟨-, h0, -, -⟩ := Strict.quantitative h hh
    intro x hx
    exact Nat.pos_of_ne_zero fun e => h0 (e ▸ hx)
  · obtain ⟨-, hdel, -⟩ := Strict.every_rule h hh P hP
    obtain ⟨N, hN⟩ := hdel D hD hb F hF
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨u, h1, h2, rest⟩ := hN n hn
    exact ⟨u, le_antisymm h2 h1, rest⟩

/-- An intermediate rule: each summand at most twice. -/
theorem at_most_twice (h : ℕ) (hh : 3 ≤ h) (D : Set ℕ) (hD : (D \ A h).Finite)
    (hb : ∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, 1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧
      (∀ x ∈ u, u.count x ≤ 2) ∧ ∀ x ∈ u, x ∈ D)
    (F : Set ℕ) (hF : F.Finite) :
    ∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, h ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧
      (∀ x ∈ u, u.count x ≤ 2) ∧ ∀ x ∈ u, x ∈ D \ F := by
  obtain ⟨-, hdel, -⟩ := Strict.every_rule h hh (fun u => ∀ x ∈ u, u.count x ≤ 2)
    (fun _ _ hn x _ => (Multiset.nodup_iff_count_le_one.mp hn x).trans (by norm_num))
  exact hdel D hD hb F hF

/-- ENT95's strict rule also forbids the summand 0, so it is not literally an
admissible P: it rejects distinct h-multisets containing 0. For finite
enlargements of A that contain 0, the deletion result still follows by
applying every_rule to D \ {0} with P = Nodup. -/
theorem positive_strict_rule (h : ℕ) (hh : 3 ≤ h) (D : Set ℕ) (hD : (D \ A h).Finite)
    (hb : ∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, 1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧
      (u.Nodup ∧ 0 ∉ u) ∧ ∀ x ∈ u, x ∈ D)
    (F : Set ℕ) (hF : F.Finite) :
    ∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, h ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧
      (u.Nodup ∧ 0 ∉ u) ∧ ∀ x ∈ u, x ∈ D \ F := by
  obtain ⟨-, hdel, -⟩ := Strict.every_rule h hh Multiset.Nodup (fun _ _ nd => nd)
  have hD' : ((D \ {0}) \ A h).Finite := hD.subset (fun x hx => ⟨hx.1.1, hx.2⟩)
  obtain ⟨N, hN⟩ := hb
  have hb' : ∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, 1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧
      u.Nodup ∧ ∀ x ∈ u, x ∈ D \ {0} := by
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨u, h1, h2, hs, ⟨hnd, h0⟩, hm⟩ := hN n hn
    exact ⟨u, h1, h2, hs, hnd, fun x hx => ⟨hm x hx, fun e => h0 (e ▸ hx)⟩⟩
  obtain ⟨M, hM⟩ := hdel (D \ {0}) hD' hb' F hF
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨u, h1, h2, hs, hnd, hm⟩ := hM n hn
  exact ⟨u, h1, h2, hs, ⟨hnd, fun h0 => (hm 0 h0).1.2 rfl⟩,
    fun x hx => ⟨(hm x hx).1.1, (hm x hx).2⟩⟩

/-! ## 5. Same growth clause as the frozen theorem -/

def Growth (S : Set ℕ) (h : ℕ) : Prop :=
  let k := h-1
  let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
  S.Infinite ∧ 0 ∉ S ∧ 0 < c ∧
    (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∃ F : Finset (Multiset ℕ),
      c * (Real.log n / Real.log (Real.log n))^k ≤ (F.card : ℝ) ∧
      C * Real.log n ≤ (F.card : ℝ) ∧
      (∀ u ∈ F, u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ S) ∧
      ∀ u ∈ F, ∀ v ∈ F, ∀ x ∈ u, x ∈ v → u = v)

theorem growth_new (h : ℕ) (hh : 3 ≤ h) : Growth (A h) h := Strict.quantitative h hh

theorem growth_frozen (h : ℕ) (hh : 3 ≤ h) : Growth {n | Effective.member h n = true} h := by
  obtain ⟨h1, h2, -, h4, h5, -⟩ := Effective.manuscript h hh
  exact ⟨h1, h2, h4, h5⟩

/-- The whole frozen Theorem 1 (Effective.manuscript) with the set abstracted. -/
def Manuscript (S : Set ℕ) (h : ℕ) : Prop :=
  let k := h-1
  let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
  let exactH := fun D : Set ℕ =>
    ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ,
      u.card = h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D
  let atMostH := fun D : Set ℕ =>
    ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ,
      1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D
  S.Infinite ∧ 0 ∉ S ∧ exactH S ∧ 0 < c ∧
    (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∃ F : Finset (Multiset ℕ),
      c * (Real.log n / Real.log (Real.log n))^k ≤ (F.card : ℝ) ∧
      C * Real.log n ≤ (F.card : ℝ) ∧
      (∀ u ∈ F, u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ S) ∧
      ∀ u ∈ F, ∀ v ∈ F, ∀ x ∈ u, x ∈ v → u = v) ∧
    ∀ D : Set ℕ, (D \ S).Finite → atMostH D → ∀ E : Set ℕ, E.Finite → exactH (D \ E)

/-- Shape check: the frozen theorem is exactly this statement for the old set. -/
theorem manuscript_frozen (h : ℕ) (hh : 3 ≤ h) :
    Manuscript {n | Effective.member h n = true} h := Effective.manuscript h hh

/-- The new set satisfies the entire frozen statement as well (P = True). -/
theorem manuscript_new (h : ℕ) (hh : 3 ≤ h) : Manuscript (A h) h := by
  obtain ⟨h1, h2, h3, h4⟩ := Strict.quantitative h hh
  obtain ⟨hb, hdel, -⟩ := Strict.every_rule h hh (fun _ => True) (fun _ _ _ => trivial)
  refine ⟨h1, h2, ?_, h3, h4, ?_⟩
  · obtain ⟨N, hN⟩ := hb
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨u, a1, a2, a3, -, a5⟩ := hN n hn
    exact ⟨u, le_antisymm a2 a1, a3, a5⟩
  · rintro D hD ⟨N, hN⟩ E hE
    have hb' : ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, 1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧
        True ∧ ∀ x ∈ u, x ∈ D := by
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨u, a1, a2, a3, a5⟩ := hN n hn
      exact ⟨u, a1, a2, a3, trivial, a5⟩
    obtain ⟨M, hM⟩ := hdel D hD hb' E hE
    refine ⟨M, fun n hn => ?_⟩
    obtain ⟨u, a1, a2, a3, -, a5⟩ := hM n hn
    exact ⟨u, le_antisymm a2 a1, a3, a5⟩

/-! ## 6. Kernel decisions of the finite search -/

/-- With the single requirement {1}, the old search accepts 2 = 1+1 ... -/
theorem old_force_accepts : Effective.Force ({{1}} : Family) 2 2 2 0 := by decide
/-- ... and the new search rejects it, since the two terms must be distinct. -/
theorem new_force_rejects : ¬ Strict.Force ({{1}} : Family) 2 2 2 0 := by decide
/-- The new search accepts 3 = 1+2 when both {1} and {2} must be met. -/
theorem new_force_accepts : Strict.Force ({{1}, {2}} : Family) 3 2 3 0 := by decide
/-- Small integers lie below the first cutoff. -/
theorem member_small : Strict.member 3 5 = false := by decide
/-- Staggered row starts for sorted centers 10, 10, 12 with e = 4. -/
theorem stagger_example : Strict.stagger 4 4 [10, 10, 12] = [14, 18, 24] := by decide
/-- A toy run of the whole new stage test at a = 1 (b = c = 1), which evaluates
the Shield search for one incoming set. Larger a are out of reach. -/
theorem toy_test : Strict.Test 3 1 ({{0}} : Family) (∅, ∅) := by decide
/-- The first candidate of the enumeration is selected in the toy case. -/
theorem toy_select : Strict.select 3 1 ({{0}} : Family) = (∅, ∅) := by decide

end StrictReview

set_option pp.fullNames true in
#check @DisjointBasis.Strict.every_rule
set_option pp.fullNames true in
#print DisjointBasis.Strict.Test
set_option pp.fullNames true in
#check @DisjointBasis.Strict.quantitative
set_option pp.fullNames true in
#check @DisjointBasis.Strict.no_minimal_strict

#print axioms StrictReview.strict_counts
#print axioms StrictReview.ent95_strict
#print axioms StrictReview.ent95_ordinary
#print axioms StrictReview.one_set_all_rules
#print axioms StrictReview.at_most_twice
#print axioms StrictReview.growth_new
#print axioms StrictReview.growth_frozen
#print axioms StrictReview.old_force_accepts
#print axioms StrictReview.new_force_rejects
#print axioms StrictReview.new_force_accepts
#print axioms StrictReview.member_small
#print axioms StrictReview.stagger_example
#print axioms StrictReview.positive_strict_rule
#print axioms StrictReview.toy_test
#print axioms StrictReview.toy_select
#print axioms StrictReview.manuscript_frozen
#print axioms StrictReview.manuscript_new
