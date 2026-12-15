import StrictMain

/-!
An independent consequence of the two expanded statements of the supplement.
Delete even infinitely many terms if, on every sufficiently long initial
interval, the number removed is at most half the guaranteed disjoint count.
Also allow any finite additions. The rule and lower length cutoff may be
arbitrary as in the supplement. This file is not used by the construction.
-/
namespace DeletionTest
open Finset
variable {A B : Set ℕ} {h n lo : ℕ} {G : Finset (Multiset ℕ)}

/-- The retained strict family loses at most one member per deleted integer.
Only deletions up to n matter. -/
theorem retain (hg : DisjointBasis.Source.Family A h n G)
    (nd : ∀ u ∈ G, u.Nodup) (W : Finset ℕ)
    (gone : ∀ x ∈ A, x ≤ n → x ∉ B → x ∈ W) :
    ∃ R : Finset (Multiset ℕ), DisjointBasis.Source.Family B h n R ∧
      (∀ u ∈ R, u.Nodup) ∧ G.card ≤ R.card + W.card := by
  classical
  let ok := fun u : Multiset ℕ => ∀ x ∈ u, x ∈ B
  let R := G.filter ok
  let L := G.filter (fun u => ¬ ok u)
  have ht : DisjointBasis.Source.Family A h n L := by
    refine ⟨fun u hu => hg.1 u (mem_filter.mp hu).1, ?_⟩
    intro u hu v hv hn
    exact hg.2 (mem_filter.mp hu).1 (mem_filter.mp hv).1 hn
  have hl : L.card ≤ W.card := by
    apply ht.bound W
    intro u hu
    obtain ⟨_,hs,hm⟩ := ht.1 u hu
    have hmiss : ¬∀ x ∈ u, x ∈ B := (mem_filter.mp hu).2
    push_neg at hmiss
    obtain ⟨x,hx,hxb⟩ := hmiss
    exact ⟨x,hx,gone x (hm x hx) ((Multiset.le_sum_of_mem hx).trans_eq hs) hxb⟩
  refine ⟨R,⟨?_,?_⟩,fun u hu => nd u (mem_filter.mp hu).1,?_⟩
  · intro u hu
    obtain ⟨hu,hb⟩ := mem_filter.mp hu
    exact ⟨(hg.1 u hu).1,(hg.1 u hu).2.1,hb⟩
  · intro u hu v hv hn
    exact hg.2 (mem_filter.mp hu).1 (mem_filter.mp hv).1 hn
  · exact (G.filter_card_add_filter_neg_card_eq_card ok).symm.le.trans (Nat.add_le_add_left hl _)

def accepted (P : Multiset ℕ → Prop) (B : Set ℕ) (lo h n : ℕ)
    (R : Finset (Multiset ℕ)) : Prop :=
  (∀ u ∈ R, lo ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧ P u ∧ ∀ x ∈ u, x ∈ B) ∧
    (R : Set (Multiset ℕ)).PairwiseDisjoint Multiset.toFinset

/-- The comparison applies even to mixed-length families. -/
theorem hit_bound (hp : 0 < h) (hl : lo ≤ h)
    (P : Multiset ℕ → Prop) (acc : ∀ u, u.card = h → u.Nodup → P u)
    (hg : DisjointBasis.Source.Family B h n G) (nd : ∀ u ∈ G, u.Nodup)
    {R : Finset (Multiset ℕ)} (hr : accepted P B lo h n R)
    (maximal : ∀ S, R ⊆ S → accepted P B lo h n S → S = R) :
    G.card ≤ R.card * h := by
  classical
  refine (hg.bound (R.biUnion Multiset.toFinset) ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun v hv =>
      v.toFinset_card_le.trans (hr.1 v hv).2.1)
  intro u hu
  obtain ⟨he,hs,hm⟩ := hg.1 u hu
  by_contra miss
  have free : ∀ v ∈ R, Disjoint u.toFinset v.toFinset := by
    intro v hv
    exact disjoint_left.mpr fun {x} hx hy =>
      miss ⟨x,Multiset.mem_toFinset.mp hx,mem_biUnion.mpr ⟨v,hv,hy⟩⟩
  have ok : accepted P B lo h n (insert u R) := by
    constructor
    · intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact ⟨hl.trans he.ge,he.le,hs,acc _ he (nd _ hu),hm⟩
      · exact hr.1 _ h
    · intro v hv w hw hne
      rcases mem_insert.mp hv with rfl|hv' <;> rcases mem_insert.mp hw with rfl|hw'
      · exact (hne rfl).elim
      · exact free _ hw'
      · exact (free _ hv').symm
      · exact hr.2 hv' hw' hne
  have inside : u ∈ R := (maximal _ (subset_insert _ _) ok) ▸ mem_insert_self _ _
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (hp.trans_eq he.symm)
  exact miss ⟨x,hx,mem_biUnion.mpr ⟨u,inside,Multiset.mem_toFinset.mpr hx⟩⟩

/-- The maximum is attained. No positivity assumption on the summands is needed. -/
theorem largest (P : Multiset ℕ → Prop) (B : Set ℕ) (lo h n : ℕ) (hl : 1 ≤ lo) :
    ∃ R, accepted P B lo h n R ∧
      (∀ S, accepted P B lo h n S → S.card ≤ R.card) ∧
      ∀ S, R ⊆ S → accepted P B lo h n S → S = R := by
  classical
  let sizes := {m : ℕ | ∃ R, accepted P B lo h n R ∧ R.card = m}
  have emp : 0 ∈ sizes :=
    ⟨∅, ⟨by simp, by intro v hv; exact (notMem_empty _ hv).elim⟩, rfl⟩
  have bdd : BddAbove sizes := by
    refine ⟨n+1,?_⟩
    rintro m ⟨F,hf,rfl⟩
    have pick : ∀ u : Multiset ℕ, ∃ x, u ∈ F → x ∈ u ∧ x ∈ range (n+1) := by
      intro u
      by_cases hu : u ∈ F
      · obtain ⟨he,_,hs,_⟩ := hf.1 u hu
        obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (hl.trans he)
        have hle : x ≤ n := (Multiset.le_sum_of_mem hx).trans_eq hs
        exact ⟨x,fun _ => ⟨hx,mem_range.mpr (Nat.lt_succ_of_le hle)⟩⟩
      · exact ⟨0,fun h => (hu h).elim⟩
    choose p hp using pick
    rw [← card_range (n+1)]
    apply card_le_card_of_injOn p (fun u hu => (hp u hu).2)
    intro u hu v hv he
    by_contra hne
    have hdis : Disjoint u.toFinset v.toFinset := hf.2 hu hv hne
    exact disjoint_left.mp hdis (Multiset.mem_toFinset.mpr (hp u hu).1)
      (Multiset.mem_toFinset.mpr (he.symm ▸ (hp v hv).1))
  obtain ⟨R,hh,eq⟩ := Nat.sSup_mem ⟨0,emp⟩ bdd
  have maxR : ∀ S, accepted P B lo h n S → S.card ≤ R.card := by
    intro S hs
    rw [eq]
    exact le_csSup bdd ⟨S,hs,rfl⟩
  exact ⟨R,hh,maxR,fun S hsub hs => (eq_of_subset_of_card_le hsub (maxR _ hs)).symm⟩

/-- The bound is simultaneous over rules and cutoffs. Even the deleted
values in [0,n] can depend on n. No upper bound on the number of additions
is needed for this count. -/
theorem packing_after_deletions (h : ℕ) (hh : 3 ≤ h) :
    let A := {x : ℕ | DisjointBasis.Strict.member h x = true}
    let k := h-1
    let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
    let r := fun n : ℕ => c * (Real.log n / Real.log (Real.log n))^k
    ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∀ B : Set ℕ, ∀ W : Finset ℕ,
      (∀ x ∈ A, x ≤ n → x ∉ B → x ∈ W) → 2 * (W.card : ℝ) ≤ r n →
      ∃ G : Finset (Multiset ℕ),
        DisjointBasis.Source.Family B h n G ∧ (∀ u ∈ G, u.Nodup) ∧
        r n ≤ (G.card : ℝ) + W.card ∧ (0 < G.card) ∧ C * Real.log n ≤ (G.card : ℝ) ∧
        ∀ P : Multiset ℕ → Prop, (∀ u, u.card = h → u.Nodup → P u) →
          ∀ lo, 1 ≤ lo → lo ≤ h →
          (∃ R, accepted P B lo h n R ∧ ∀ S, accepted P B lo h n S → S.card ≤ R.card) ∧
          ∀ R, accepted P B lo h n R →
            (∀ S, R ⊆ S → accepted P B lo h n S → S = R) →
             C * Real.log n ≤ (R.card : ℝ) ∧
             r n ≤ (R.card : ℝ) * h + W.card := by
  intro A k c r C hC
  have hp : 0 < h := by omega
  have hp' : 0 < (h : ℝ) := by exact_mod_cast hp
  obtain ⟨_,_,_,pack⟩ := DisjointBasis.Strict.quantitative h hh
  obtain ⟨N,hN⟩ := pack (2 * C * h) (by positivity)
  refine ⟨max 2 N,fun n hn B W gone small => ?_⟩
  obtain ⟨F,hq,hbig,hval,disj⟩ := hN n ((le_max_right _ _).trans hn)
  have hf : DisjointBasis.Source.Family A h n F := by
    refine ⟨fun u hu => ⟨(hval u hu).1,(hval u hu).2.1,(hval u hu).2.2.2⟩,?_⟩
    intro u hu v hv hne
    exact disjoint_left.mpr fun {x} hxu hxv =>
      hne (disj u hu v hv x (Multiset.mem_toFinset.mp hxu) (Multiset.mem_toFinset.mp hxv))
  obtain ⟨G,hg,nd,hsize⟩ := retain hf (fun u hu => (hval u hu).2.2.1) W gone
  have hc : r n ≤ (F.card : ℝ) := hq
  have loss : (F.card : ℝ) ≤ (G.card : ℝ) + W.card := by exact_mod_cast hsize
  have lower : (C * Real.log n) * h ≤ (G.card : ℝ) := by
    have half : 2 * (W.card : ℝ) ≤ (F.card : ℝ) := small.trans hc
    linarith
  have hl : (0:ℝ) < Real.log n := Real.log_pos (by exact_mod_cast
    (show 1 < n from (le_max_left 2 N).trans hn))
  have gpos : 0 < (G.card : ℝ) := lt_of_lt_of_le (by positivity) lower
  have ge : (1:ℝ) ≤ h := by exact_mod_cast hp
  refine ⟨G,hg,nd,hc.trans loss,by exact_mod_cast gpos,
    (le_mul_of_one_le_right (mul_pos hC hl).le ge).trans lower,?_⟩
  intro P acc lo hlb hub
  obtain ⟨S,hs,best,-⟩ := largest P B lo h n hlb
  refine ⟨⟨S,hs,best⟩,?_⟩
  intro R hr maxR
  have comp : (G.card : ℝ) ≤ R.card * (h : ℝ) := by
    exact_mod_cast hit_bound hp hub P acc hg nd hr maxR
  exact ⟨le_of_mul_le_mul_right (lower.trans comp) hp',
         (hc.trans loss).trans (add_le_add_right comp _)⟩

/-- A new set B can be obtained by infinitely many deletions plus finitely
many additions. The type uses library notions apart from Strict.member.
Any one B satisfying the prefix bound works for all rules and cutoffs. -/
theorem sparse_deletion (h : ℕ) (hh : 3 ≤ h) :
    let A := {x : ℕ | DisjointBasis.Strict.member h x = true}
    let k := h-1
    let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
    let r := fun n : ℕ => c * (Real.log n / Real.log (Real.log n))^k
    let covers := fun (P : Multiset ℕ → Prop) (D : Set ℕ) (lo : ℕ) =>
      ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, lo ≤ u.card ∧ u.card ≤ h ∧
        u.sum = n ∧ P u ∧ ∀ x ∈ u, x ∈ D
    ∀ B : Set ℕ, (B \ A).Finite →
      (∃ M : ℕ, ∀ n ≥ M, ∃ W : Finset ℕ, (∀ x ∈ A, x ≤ n → x ∉ B → x ∈ W) ∧
        2 * (W.card : ℝ) ≤ r n) →
      (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∃ G : Finset (Multiset ℕ),
        r n / 2 ≤ (G.card : ℝ) ∧ C * Real.log n ≤ (G.card : ℝ) ∧
        (∀ u ∈ G, u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ B) ∧
        ∀ u ∈ G, ∀ v ∈ G, ∀ x ∈ u, x ∈ v → u = v) ∧
      (∀ P : Multiset ℕ → Prop, (∀ u, u.card = h → u.Nodup → P u) →
        covers P B h ∧
        (∀ D ⊆ B, covers P D 1 → ∀ F : Set ℕ, F.Finite → covers P (D \ F) h) ∧
        (∀ lo, 1 ≤ lo → lo ≤ h → ¬∃ D ⊆ B, covers P D lo ∧ ∀ E ⊂ D, ¬covers P E lo)) := by
  intro A k c r covers B finite condition
  obtain ⟨M,hM⟩ := condition
  have outsider : ∀ D ⊆ B, (D \ A).Finite :=
    fun D sub => finite.subset fun _ hx => ⟨sub hx.1,hx.2⟩
  constructor
  · intro C hC
    obtain ⟨N,hN⟩ := packing_after_deletions h hh C hC
    refine ⟨max M N,fun n hn => ?_⟩
    obtain ⟨W,gone,small⟩ := hM n ((le_max_left _ _).trans hn)
    obtain ⟨G,hg,nd,lower,_,rate,_⟩ :=
      hN n ((le_max_right _ _).trans hn) B W gone small
    have hr : r n ≤ (G.card : ℝ) + W.card := lower
    refine ⟨G, by linarith, rate, ?_, ?_⟩
    · intro u hu
      obtain ⟨he,hs,hm⟩ := hg.1 u hu
      exact ⟨he,hs,nd u hu,hm⟩
    · intro u hu v hv x hx hy
      by_contra ne
      have hd : Disjoint u.toFinset v.toFinset := hg.2 hu hv ne
      exact disjoint_left.mp hd (Multiset.mem_toFinset.mpr hx) (Multiset.mem_toFinset.mpr hy)
  · intro P acc
    obtain ⟨_,keep,proper⟩ := DisjointBasis.Strict.every_rule h hh P acc
    refine ⟨?_,fun D sub => keep D (outsider D sub),?_⟩
    · obtain ⟨N,hN⟩ := packing_after_deletions h hh 1 (by norm_num)
      refine ⟨max M N,fun n hn => ?_⟩
      obtain ⟨W,gone,small⟩ := hM n ((le_max_left _ _).trans hn)
      obtain ⟨G,hg,nd,_,hp,_⟩ := hN n ((le_max_right _ _).trans hn) B W gone small
      obtain ⟨u,hu⟩ := card_pos.mp hp
      obtain ⟨he,hs,hm⟩ := hg.1 u hu
      exact ⟨u,he.ge,he.le,hs,acc _ he (nd u hu),hm⟩
    · rintro lo hl hu ⟨D,sub,hb,hmin⟩
      obtain ⟨E,he,hE⟩ := proper lo hl hu D (outsider D sub) hb
      exact hmin E he hE

#print axioms retain
#print axioms hit_bound
#print axioms largest
#print axioms packing_after_deletions
#print axioms sparse_deletion

/-- A computable infinite deletion set. Mark only the first occupied value
in each dyadic interval. This operation uses only a bounded prefix search. -/
def marked (h x : ℕ) : Bool :=
  DisjointBasis.Strict.member h x &&
  !(List.range x).any (fun y => DisjointBasis.Strict.member h y && (y.log2 == x.log2))

theorem marked_iff (h x : ℕ) :
    marked h x = true ↔
      DisjointBasis.Strict.member h x = true ∧
      ∀ y, y < x → DisjointBasis.Strict.member h y = true → y.log2 ≠ x.log2 := by
  have neg (b : Bool) : (!b) = true ↔ ¬ (b = true) := by cases b <;> decide
  simp only [marked, Bool.and_eq_true, neg, List.any_eq_true,
    List.mem_range, beq_iff_eq]
  simp only [not_exists, not_and, ne_eq]

theorem marked_infinite (h : ℕ) (hh : 3 ≤ h) :
    let A := {x : ℕ | DisjointBasis.Strict.member h x = true}
    let S := {x : ℕ | marked h x = true}
    S ⊆ A ∧ S.Infinite ∧ Set.InjOn Nat.log2 S := by
  intro A S
  obtain ⟨hinf,h0,_⟩ := DisjointBasis.Strict.quantitative h hh
  refine ⟨fun x hx => ((marked_iff _ _).mp hx).1,?_,?_⟩
  · apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨x,hx,big⟩ := hinf.exists_gt (2^(a.log2+1))
    let good := fun y : ℕ => DisjointBasis.Strict.member h y = true ∧ y.log2 = x.log2
    have ex : ∃ y, good y := ⟨x,hx,rfl⟩
    classical
    let z := Nat.find ex
    obtain ⟨hz,he⟩ := Nat.find_spec ex
    refine ⟨z,(marked_iff _ _).mpr ⟨hz,?_⟩,?_⟩
    · intro y hlt hy hlog
      exact (not_le_of_gt hlt) (Nat.find_min' ex ⟨hy,hlog.trans he⟩)
    · have nz : z ≠ 0 := fun e => h0 (e ▸ (show z ∈ A from hz))
      have nx : x ≠ 0 := Nat.ne_of_gt ((Nat.zero_le _).trans_lt big)
      have lg : a.log2+1 ≤ z.log2 := he.symm ▸ ((Nat.le_log2 nx).mpr big.le)
      exact Nat.lt_log2_self.trans_le ((Nat.le_log2 nz).mp lg)
  · intro x hx y hy he
    obtain ⟨hxm,hx'⟩ := (marked_iff _ _).mp hx
    obtain ⟨hym,hy'⟩ := (marked_iff _ _).mp hy
    rcases lt_trichotomy x y with hlt|eq|hgt
    · exact (hy' x hlt hxm he).elim
    · exact eq
    · exact (hx' y hgt hym he.symm).elim

/-- The threshold does not depend on which single entry of each dyadic
interval is removed. In particular one may remove all marked entries,
or any subset of them. -/
theorem dyadic_cost (h : ℕ) (hh : 3 ≤ h) :
    let A := {x : ℕ | DisjointBasis.Strict.member h x = true}
    let k := h-1
    let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
    ∃ M : ℕ, ∀ n ≥ M, ∀ B : Set ℕ, Set.InjOn Nat.log2 (A \ B) →
      ∃ W : Finset ℕ, (∀ x ∈ A, x ≤ n → x ∉ B → x ∈ W) ∧
        2 * (W.card : ℝ) ≤ c * (Real.log n / Real.log (Real.log n))^k := by
  classical
  intro A k c
  have hc : 0 < c := (DisjointBasis.Strict.quantitative h hh).2.2.1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp (DisjointBasis.rate_dominates_log hh
    (show 0 < 4 / (c * Real.log 2) by positivity))
  refine ⟨max M 2,fun n hn B inj => ?_⟩
  let W := (range (n+1)).filter (fun x => x ∈ A ∧ x ∉ B)
  refine ⟨W,fun x hx hle hb => mem_filter.mpr ⟨mem_range.mpr (by omega),hx,hb⟩,?_⟩
  have card : W.card ≤ n.log2+1 := by
    rw [←card_range (n.log2+1)]
    apply card_le_card_of_injOn Nat.log2
    · intro x hx
      have hle : x ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)
      rw [mem_coe, mem_range, Nat.lt_succ_iff, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right hle
    · exact inj.mono fun x hx => (mem_filter.mp hx).2
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have lp : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have lq : (n.log2 : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.log2_self_le (show n ≠ 0 by omega)
  have cr : (W.card : ℝ) ≤ n.log2 + (1:ℝ) := by exact_mod_cast card
  have ha : 2 * (W.card : ℝ) * Real.log 2 ≤ 4 * Real.log n := by
    linarith [mul_le_mul_of_nonneg_right cr h2.le]
  have hb := hM n ((le_max_left _ _).trans hn)
  change 4 / (c * Real.log 2) * Real.log n ≤ DisjointBasis.rate h n at hb
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hc h2)] at hb
  change 2 * (W.card : ℝ) ≤ c * DisjointBasis.rate h n
  apply le_of_mul_le_mul_right _ h2
  exact (ha.trans hb).trans_eq (by ring)

#print axioms marked_infinite
#print axioms dyadic_cost

/-- One computable infinite subcollection can be deleted in any pattern,
independently of the choices of rule or cutoff. Finite additions are allowed. -/
theorem arbitrary_subsets (h : ℕ) (hh : 3 ≤ h) :
    let A := {x : ℕ | DisjointBasis.Strict.member h x = true}
    let k := h-1
    let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
    let r := fun n : ℕ => c * (Real.log n / Real.log (Real.log n))^k
    let covers := fun (P : Multiset ℕ → Prop) (D : Set ℕ) (lo : ℕ) =>
      ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, lo ≤ u.card ∧ u.card ≤ h ∧
        u.sum = n ∧ P u ∧ ∀ x ∈ u, x ∈ D
    let S := {x : ℕ | marked h x = true}
    S ⊆ A ∧ S.Infinite ∧
      ∀ Z ⊆ S, ∀ E : Set ℕ, E.Finite →
      let B := (A \ Z) ∪ E
      (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∃ G : Finset (Multiset ℕ),
        r n / 2 ≤ (G.card : ℝ) ∧ C * Real.log n ≤ (G.card : ℝ) ∧
        (∀ u ∈ G, u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ B) ∧
        ∀ u ∈ G, ∀ v ∈ G, ∀ x ∈ u, x ∈ v → u = v) ∧
      (∀ P : Multiset ℕ → Prop, (∀ u, u.card = h → u.Nodup → P u) →
        covers P B h ∧
        (∀ D ⊆ B, covers P D 1 → ∀ F : Set ℕ, F.Finite → covers P (D \ F) h) ∧
        (∀ lo, 1 ≤ lo → lo ≤ h → ¬∃ D ⊆ B, covers P D lo ∧ ∀ E ⊂ D, ¬covers P E lo)) := by
  intro A k c r covers S
  obtain ⟨sub,inf,inj⟩ := marked_infinite h hh
  refine ⟨sub,inf,?_⟩
  intro Z hZ E hE B
  have added : (B \ A).Finite := hE.subset fun _ hx => hx.1.resolve_left (fun h => hx.2 h.1)
  have only : A \ B ⊆ S := by
    intro x hx
    apply hZ
    by_contra hn
    exact hx.2 (Or.inl ⟨hx.1,hn⟩)
  obtain ⟨M,hM⟩ := dyadic_cost h hh
  exact sparse_deletion h hh B added ⟨M,fun n hn => hM n hn B (inj.mono only)⟩

#print axioms arbitrary_subsets
end DeletionTest


