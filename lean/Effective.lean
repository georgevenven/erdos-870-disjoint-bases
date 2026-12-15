import IntegerChoice

/-!
An effective example, via an exhaustive search of finite certificates.
The complexity of this algorithm is prohibitive. It serves to specify
one set by finite enumeration. Classical choice occurs in proofs only.

The search uses two extreme completions of a stage. The smallest one
contains the new block and all incoming requirements. The largest one
contains every number outside the protected interval. These suffice for
the positive and negative tests, respectively.
-/

namespace DisjointBasis.Effective
open Finset IntegerChoice

def words (n h : ℕ) : Finset (List ℕ) :=
  Nat.rec (motive := fun _ => Finset (List ℕ)) {[]}
    (fun _ R => insert [] ((range (n+1)).biUnion fun v => R.image (v :: ·))) h

theorem mem_words {l : List ℕ} {n h : ℕ} (hl : l.length ≤ h) (hs : l.sum ≤ n) :
    l ∈ words n h := by
  induction h generalizing l with
  | zero =>
    have := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    simp [this, words]
  | succ h ih =>
    cases l with
    | nil => simp [words]
    | cons a l =>
      rw [List.sum_cons] at hs
      rw [List.length_cons] at hl
      change a::l ∈ insert [] ((range (n+1)).biUnion fun v => (words n h).image (v :: ·))
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨a, mem_range.mpr (by omega),
        mem_image.mpr ⟨l, ih (by omega) (by omega), rfl⟩⟩)

def small (B : Finset ℕ) (F : Family) := B ∪ F.biUnion id
def large (b : ℕ) (B : Finset ℕ) : Set ℕ := {x | x < b ∨ b^55 < x ∨ x ∈ B}

instance (x b : ℕ) (B : Finset ℕ) : Decidable (x ∈ large b B) := by
  change Decidable (x < b ∨ b^55 < x ∨ x ∈ B)
  infer_instance

theorem small_compatible {h a T : ℕ} {F : Family} (v : Valid h a T F) (B : Finset ℕ) :
    Compatible (jump a) F B (small B F) := by
  constructor
  · intro S hS x hx
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨S,hS,hx⟩))
  · intro x hx
    exact mem_union.mpr (.inl hx)
  · intro x hx hb _
    rcases mem_union.mp hx with hb' | hf
    · exact hb'
    obtain ⟨S,hS,hs⟩ := mem_biUnion.mp hf
    exact (not_lt_of_ge hb ((v.2 S hS).2 x hs).2).elim

theorem large_compatible {h a T : ℕ} {F : Family} (v : Valid h a T F) (B : Finset ℕ) :
    Compatible (jump a) F B (large (jump a) B) := by
  constructor
  · exact fun S hS x hx => Or.inl ((v.2 S hS).2 x hx).2
  · exact fun _ hx => Or.inr (Or.inr hx)
  · intro x hx hl hu
    exact (hx.resolve_left (not_lt_of_ge hl)).resolve_left (not_lt_of_ge hu)

theorem sandwich {b : ℕ} {F : Family} {B : Finset ℕ} {A : Set ℕ}
    (hc : Compatible b F B A) : (small B F : Set ℕ) ⊆ A ∧ A ⊆ large b B := by
  constructor
  · intro x hx
    rcases mem_union.mp hx with hb | hf
    · exact hc.subset hb
    obtain ⟨S,hS,hs⟩ := mem_biUnion.mp hf
    exact hc.includes S hS x hs
  · intro x hx
    by_cases hl : x < b
    · exact Or.inl hl
    by_cases hu : b^55 < x
    · exact Or.inr (Or.inl hu)
    exact Or.inr (Or.inr (hc.protect _ hx (by omega) (by omega)))

def Many (A : Finset ℕ) (h n T : ℕ) : Prop :=
  ∃ U ∈ (words n h).powerset, T ≤ 2^(h-1)*U.card ∧
    (∀ l ∈ U, (l.length = h ∧ l.sum = n ∧ ∀ x ∈ l, x ∈ A) ∧ l.Nodup) ∧
    ∀ l ∈ U, ∀ q ∈ U, ∀ x ∈ l, x ∈ q → l = q

instance (A : Finset ℕ) (h n T : ℕ) : Decidable (Many A h n T) := by
  unfold Many
  infer_instance

theorem many_iff {A : Finset ℕ} {h n T : ℕ} : Many A h n T ↔ Enough A h n T := by
  constructor
  · rintro ⟨U,_,hU,hv,hd⟩
    exact ⟨U.card,hU,U,le_rfl,hv,hd⟩
  · rintro ⟨m,hm,U,hU,hv,hd⟩
    refine ⟨U,mem_powerset.mpr ?_,hm.trans (Nat.mul_le_mul_left _ hU),hv,hd⟩
    intro l hl
    exact mem_words (hv l hl).1.1.le (hv l hl).1.2.1.le

def Safe (B : Finset ℕ) (b h n cutoff : ℕ) : Prop :=
  ∀ l ∈ words n h, l.length ≤ h → l.sum = n → (∀ x ∈ l, x ∈ large b B) →
    ∀ x ∈ l, cutoff ≤ x

instance (B : Finset ℕ) (b h n cutoff : ℕ) : Decidable (Safe B b h n cutoff) := by
  unfold Safe
  infer_instance

theorem safe_iff {B : Finset ℕ} {b h n cutoff : ℕ} :
    Safe B b h n cutoff ↔ Clean (large b B) h n cutoff :=
  ⟨fun hS l hl hs => hS l (mem_words hl hs.le) hl hs, fun hS l _ => hS l⟩

def Shield (B S : Finset ℕ) (b h : ℕ) : Prop :=
  ∃ y ∈ range (b^55+1), b ≤ y ∧ ∀ l ∈ words y h, l.length ≤ h →
    l.sum = y → (∀ x ∈ l, x ∈ large b B) → ∃ x ∈ l, x ∈ S

instance (B S : Finset ℕ) (b h : ℕ) : Decidable (Shield B S b h) := by
  unfold Shield
  infer_instance

theorem shield_iff {B S : Finset ℕ} {b h : ℕ} (hh : 0 < h) (hs : ∀ x ∈ S, x < b) :
    Shield B S b h ↔ Protected (large b B) h b S := by
  constructor
  · rintro ⟨y,_,hy,hp⟩
    exact ⟨y,hy,fun l hl he => hp l (mem_words hl he.le) hl he⟩
  · rintro ⟨y,hy,hp⟩
    have hu : y ≤ b^55 := by
      by_contra eh
      have hy' : y ∈ large b B := Or.inr (Or.inl (by omega))
      obtain ⟨x,hx,hS⟩ := hp [y] (by simpa using hh) (by simp) (by simpa using hy')
      have : x = y := List.mem_singleton.mp hx
      have := hs x hS
      omega
    exact ⟨y,mem_range.mpr (by omega),hy,fun l _ => hp l⟩

def Force (G : Family) (c h n cutoff : ℕ) : Prop :=
  ∀ D ∈ (range c).powerset, (∀ S ∈ G, ∃ x ∈ S, x ∈ D) →
    ∃ l ∈ words n h, l.length = h ∧ l.sum = n ∧ ∀ x ∈ l, x ∈ D ∧ cutoff ≤ x

instance (G : Family) (c h n cutoff : ℕ) : Decidable (Force G c h n cutoff) := by
  unfold Force
  infer_instance

theorem force_iff {G : Family} {c h n cutoff : ℕ} (hg : ∀ S ∈ G, ∀ x ∈ S, x < c) :
    Force G c h n cutoff ↔ Compels G h n cutoff := by
  constructor
  · intro hf D hd
    classical
    let d := (range c).filter (· ∈ D)
    have hit : ∀ S ∈ G, ∃ x ∈ S, x ∈ d := by
      intro S hs
      obtain ⟨x,hx,hy⟩ := hd S hs
      exact ⟨x,hx,mem_filter.mpr ⟨mem_range.mpr (hg S hs x hx),hy⟩⟩
    obtain ⟨l,_,hl,hs,hm⟩ := hf d (mem_powerset.mpr (filter_subset _ _)) hit
    exact ⟨l,hl,hs,fun x hx => ⟨(mem_filter.mp (hm x hx).1).2,(hm x hx).2⟩⟩
  · intro hf D _ hd
    obtain ⟨l,hl,he,hm⟩ := hf D hd
    exact ⟨l,mem_words hl.le he.le,hl,he,hm⟩

abbrev Candidate := Finset ℕ × Family

def Test (h a : ℕ) (F : Family) (q : Candidate) : Prop :=
  let b := jump a
  let c := jump b
  (∀ x ∈ q.1, floorAt h b ≤ x ∧ x < c) ∧
  (∀ S ∈ F, Shield q.1 S b h) ∧
  Valid h b (mass h b) q.2 ∧
  (∀ S ∈ q.2, ∀ x ∈ S, x ∈ q.1) ∧
  ∀ n ∈ range c, b ≤ n → Many (small q.1 F) h n (mass h a) ∧
    (Force q.2 c h n (floorAt h b) ∨ Safe q.1 b h n (safeAt h a))

instance (h a : ℕ) (F : Family) (q : Candidate) : Decidable (Test h a F q) := by
  unfold Test Valid LargeControl
  infer_instance

theorem test_iff {h a : ℕ} {F : Family} {q : Candidate}
    (hh : 3 ≤ h) (v : Valid h a (mass h a) F) :
    Test h a F q ↔ Stage h a (mass h a) (mass h (jump a)) F q.2 q.1 := by
  have lo (S) (hs : S ∈ F) : ∀ x ∈ S, x < jump a := fun x hx => ((v.2 S hs).2 x hx).2
  constructor
  · rintro ⟨hb,hp,hg,ho,hn⟩
    refine ⟨fun x hx => hb x hx, ?_, hg, ho, ?_⟩
    · intro A hc S hs
      obtain ⟨y,hy,protect⟩ := (shield_iff (by omega) (lo S hs)).mp (hp S hs)
      exact ⟨y,hy,fun l hl he ha => protect l hl he (fun x hx => (sandwich hc).2 (ha x hx))⟩
    · intro n hl hu A hc
      obtain ⟨many,other⟩ := hn n (mem_range.mpr hu) hl
      obtain ⟨m,hm,pack⟩ := many_iff.mp many
      refine ⟨⟨m,hm,pack.mono (sandwich hc).1 le_rfl⟩,?_⟩
      rcases other with hf | hs
      · exact Or.inl ((force_iff (fun S he x hx => ((hg.2 S he).2 x hx).2)).mp hf)
      · exact Or.inr (fun l ht he ha => safe_iff.mp hs l ht he (fun x hx => (sandwich hc).2 (ha x hx)))
  · intro st
    refine ⟨fun x hx => st.bounds x hx, ?_, st.valid, st.own, ?_⟩
    · exact fun S hs => (shield_iff (by omega) (lo S hs)).mpr
        (st.incoming _ (large_compatible v q.1) S hs)
    · intro n hu hl
      have up := mem_range.mp hu
      have hm := (st.handle n hl up _ (small_compatible v q.1)).1
      have ho := (st.handle n hl up _ (large_compatible v q.1)).2
      exact ⟨many_iff.mpr hm, ho.imp
        (force_iff (fun S he x hx => ((st.valid.2 S he).2 x hx).2)).mpr safe_iff.mpr⟩

def subsets {α : Type} [DecidableEq α] (u : List α) := u.sublists.map List.toFinset

theorem mem_subsets {α : Type} [DecidableEq α] {u : List α} {s : Finset α}
    (h : ∀ x ∈ s, x ∈ u) : s ∈ subsets u := by
  refine List.mem_map.mpr ⟨u.filter (· ∈ s),List.mem_sublists.mpr List.filter_sublist,?_⟩
  ext x
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun hx => ⟨h x hx,hx⟩⟩

def choices (a : ℕ) : List Candidate :=
  let sets := subsets (List.range (jump (jump a)))
  sets ×ˢ subsets sets

/-- The fallback is unreachable for every stage used below. -/
def select (h a : ℕ) (F : Family) : Candidate :=
  ((choices a).find? fun q => decide (Test h a F q)).getD (∅,∅)

theorem select_spec {h a : ℕ} {F : Family} (hh : 3 ≤ h) (ha : start h ≤ a)
    (v : Valid h a (mass h a) F) :
    Stage h a (mass h a) (mass h (jump a)) F (select h a F).2 (select h a F).1 := by
  obtain ⟨B,G,st⟩ := IntegerChoice.step hh ha v
  have found : ∃ q ∈ choices a, Test h a F q := by
    classical
    let C := (range (jump (jump a))).filter (· ∈ B)
    have eq : (C : Set ℕ) = B := by
      ext x
      exact ⟨fun hx => (mem_filter.mp hx).2,fun hx =>
        mem_filter.mpr ⟨mem_range.mpr (st.bounds x hx).2,hx⟩⟩
    refine ⟨(C,G),List.mem_product.mpr ⟨?_,?_⟩,(test_iff hh v).mpr ?_⟩
    · exact mem_subsets (fun x hx => List.mem_range.mpr (mem_range.mp (mem_filter.mp hx).1))
    · exact mem_subsets (fun S hs => mem_subsets (fun x hx =>
        List.mem_range.mpr ((st.valid.2 S hs).2 x hx).2))
    · change Stage h a _ _ F G (C : Set ℕ)
      rwa [eq]
  apply (test_iff hh v).mp
  unfold select
  cases he : (choices a).find? (fun q => decide (Test h a F q)) with
  | none =>
    obtain ⟨q,hq,hg⟩ := found
    exact (List.find?_eq_none.mp he q hq (decide_eq_true hg)).elim
  | some q =>
    have picked : decide (Test h a F q) = true := List.find?_some (p := fun p => decide (Test h a F p)) he
    exact of_decide_eq_true picked

def state (h i : ℕ) : ℕ × Family :=
  Nat.rec (motive := fun _ => ℕ × Family) (start h,∅)
    (fun _ p => (jump p.1,(select h p.1 p.2).2)) i

def block (h i : ℕ) := (select h (state h i).1 (state h i).2).1

theorem invariant {h : ℕ} (hh : 3 ≤ h) (i : ℕ) :
    start h ≤ (state h i).1 ∧
    Valid h (state h i).1 (mass h (state h i).1) (state h i).2 := by
  induction i with
  | zero => exact ⟨le_rfl,by simp [state,Valid]⟩
  | succ i ih => exact ⟨ih.1.trans (le_jump _),(select_spec hh ih.1 ih.2).valid⟩

def run {h : ℕ} (hh : 3 ≤ h) : Run h (mass h) where
  a i := (state h i).1
  F i := (state h i).2
  B i := block h i
  big i := le_trans (by have := start_big h; omega : 300*h ≤ start h) (invariant hh i).1
  first := rfl
  next _ := rfl
  stage i := select_spec hh (invariant hh i).1 (invariant hh i).2

/-- The decisions for all candidates and the iteration are by finite search.
The bound excludes all later blocks using their left endpoints. -/
def member (h n : ℕ) : Bool :=
  decide (floorAt h (jump (start h)) ≤ n) &&
    (List.range ((n+1)*(100*h))).any (fun i => decide (n ∈ block h i))

theorem membership {h : ℕ} (hh : 3 ≤ h) (n : ℕ) :
    member h n = true ↔ n ∈ (run hh).union := by
  simp only [member,Bool.and_eq_true,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨_,i,_,hx⟩
    exact ⟨i,hx⟩
  · rintro ⟨i,hx⟩
    have hi : i ≤ (run hh).a i := (run hh).growing (by omega) |>.id_le i
    have hl := ((run hh).stage i).bounds n hx
    have hu : jump ((run hh).a i) < (n+1)*(100*h) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 100*h)).mp (Nat.lt_succ_of_le hl.1)
    have hb : start h ≤ (run hh).a i := (invariant hh i).1
    exact ⟨(Nat.div_le_div_right (jump_mono hb)).trans hl.1,i,(hi.trans (le_jump _)).trans_lt hu,hx⟩

theorem effective_counterexample (h : ℕ) (hh : 3 ≤ h) :
    Counterexample {n : ℕ | member h n = true} h := by
  have he : {n : ℕ | member h n = true} = (run hh).union := Set.ext (membership hh)
  rw [he]
  exact every_run hh _

#print axioms test_iff
#print axioms select_spec
#print axioms membership
#print axioms effective_counterexample
end DisjointBasis.Effective
namespace DisjointBasis
open Finset

/-- Even if finitely many extra elements, including zero, are offered, every
asymptotic basis for lengths 1 through h is already an exact-h basis after
any finite deletion. The ambient set is enlarged below K to permit padding
a hypothetical short exceptional representation by a single zero. -/
theorem Run.finite_changes {h : ℕ} {mass : ℕ → ℕ} (s : Run h mass) (hh : 0 < h)
    (D : Set ℕ) (hd : (D \ s.union).Finite) (hb : Basis D 1 h)
    (F : Set ℕ) (hf : F.Finite) : Basis (D \ F) h h := by
  obtain ⟨N,hN⟩ := hb
  have fin := hf.union hd
  let K := fin.toFinset.sup id + 1
  have avoid : ∀ x, K ≤ x → x ∉ F ∪ (D \ s.union) := by
    intro x hx hx'
    have he : x ≤ fin.toFinset.sup id := le_sup (f := id) (fin.mem_toFinset.mpr hx')
    exact (not_lt_of_ge he) hx
  let A := s.union ∪ {x : ℕ | x < K}
  have incl : D ⊆ A := by
    intro x hx
    by_cases he : x < K
    · exact Or.inr he
    exact Or.inl (Classical.byContradiction fun han => avoid x (by omega) (Or.inr ⟨hx,han⟩))
  have compat (j : ℕ) (hK : K ≤ jump (s.a j)) :
      Compatible (jump (s.a j)) (s.F j) (s.B j) A := by
    have c := s.compat hh j
    refine ⟨fun S hs x hx => Or.inl (c.includes S hs x hx),fun x hx => Or.inl (c.subset hx),?_⟩
    intro x hx hl hu
    exact c.protect x (hx.resolve_right (not_lt_of_ge (hK.trans hl))) hl hu
  let L := max N (K*(300*h))
  refine ⟨max (jump (s.a 0)) (jump (jump L)),?_⟩
  intro n hn
  obtain ⟨i,hl,hu⟩ := s.locate hh (le_trans (le_max_left _ _) hn)
  have hL : L ≤ s.a i := le_of_not_gt (by
    intro hi
    have hx := (jump_mono (jump_mono hi.le)).trans ((le_max_right _ _).trans hn)
    exact (not_lt_of_ge hx) hu)
  have hK : K ≤ safeAt h (s.a i) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 300*h)).mpr ((le_max_right _ _).trans hL)
  have hNa : N ≤ s.a i := (le_max_left _ _).trans hL
  have hK' : K ≤ jump (s.a i) := hK.trans ((Nat.div_le_self _ _).trans (le_jump _))
  rcases ((s.stage i).handle n hl hu _ (compat i hK')).2 with ordinary | exceptional
  · have hmeet : ∀ S ∈ s.F (i+1), Meets D S := by
      intro S hS
      have hc := compat (i+1) (by rw [s.next]; exact hK'.trans (le_jump _))
      obtain ⟨y,hy,hprotect⟩ := (s.stage (i+1)).incoming _ hc S hS
      have hiy := (le_jump _).trans hy
      rw [s.next] at hiy
      obtain ⟨l,_,hℓ,hs,hm⟩ := hN y ((hNa.trans (le_jump _)).trans hiy)
      obtain ⟨x,hx,hxs⟩ := hprotect l hℓ hs (fun x hx => incl (hm x hx))
      exact ⟨x,hxs,hm x hx⟩
    obtain ⟨l,he,hs,hm⟩ := ordinary D hmeet
    refine ⟨l,he.ge,he.le,hs,?_⟩
    intro x hx
    exact ⟨(hm x hx).1,fun hx' => avoid x (hK.trans ((safe_le_floor hh _).trans
      (hm x hx).2)) (Or.inl hx')⟩
  · obtain ⟨l,_,hℓ,hs,hm⟩ := hN n ((hNa.trans (le_jump _)).trans hl)
    have full : h ≤ l.length := by
      by_contra he
      have hz : 0 ∈ A := Or.inr (Nat.zero_lt_succ _)
      have hit := exceptional (0::l) (by simp only [List.length_cons]; omega) (by simp [hs])
        (by simp only [List.forall_mem_cons]; exact ⟨hz,fun x hx => incl (hm x hx)⟩)
        0 (List.mem_cons_self ..)
      exact (Nat.not_succ_le_zero _) (hK.trans hit)
    have clean := exceptional l hℓ hs (fun x hx => incl (hm x hx))
    exact ⟨l,full,hℓ,hs,fun x hx => ⟨hm x hx,fun he => avoid x (hK.trans (clean x hx)) (Or.inl he)⟩⟩

theorem Effective.finite_changes (h : ℕ) (hh : 3 ≤ h) (D : Set ℕ)
    (hd : (D \ {n : ℕ | Effective.member h n = true}).Finite) (hb : Basis D 1 h)
    (F : Set ℕ) (hf : F.Finite) : Basis (D \ F) h h := by
  rw [show {n : ℕ | Effective.member h n = true} = (Effective.run hh).union from
    Set.ext (Effective.membership hh)] at hd
  exact (Effective.run hh).finite_changes (by omega) D hd hb F hf

#print axioms Effective.finite_changes
end DisjointBasis

namespace DisjointBasis.Effective

/-- Theorem 1 with the concrete algorithm and the constant printed in Section 3.
Apart from the function being certified, only library notions occur here.
All bases allow repetitions. The large disjoint families use distinct terms. -/
theorem manuscript (h : ℕ) (hh : 3 ≤ h) :
    let A := {n : ℕ | member h n = true}
    let k := h-1
    let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
    let exactH := fun D : Set ℕ =>
      ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ,
        u.card = h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D
    let atMostH := fun D : Set ℕ =>
      ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ,
        1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D
    A.Infinite ∧ 0 ∉ A ∧ exactH A ∧ 0 < c ∧
      (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∃ F : Finset (Multiset ℕ),
        c * (Real.log n / Real.log (Real.log n))^k ≤ (F.card : ℝ) ∧
        C * Real.log n ≤ (F.card : ℝ) ∧
        (∀ u ∈ F, u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ A) ∧
        ∀ u ∈ F, ∀ v ∈ F, ∀ x ∈ u, x ∈ v → u = v) ∧
      ∀ D : Set ℕ, (D \ A).Finite → atMostH D → ∀ E : Set ℕ, E.Finite → exactH (D \ E) := by
  classical
  intro A k c exactH atMostH
  let s := run hh
  have eq : A = s.union := Set.ext (membership hh)
  have hp : 0 < h := by omega
  have hc : c = (factor h)⁻¹ := by
    change ((14400 * cost (h-1))^(h-1))⁻¹ = _
    unfold factor
    rw [← mul_pow]
    ring
  have pos : 0 < c := hc.symm ▸ inv_pos.mpr (factor_pos h)
  have ha := effective_counterexample h hh
  refine ⟨?_, fun h0 => (lt_irrefl _) (ha.positive _ h0),
    Source.exact_iff.mpr ha.exact_basis, pos, ?_, ?_⟩
  · intro hf
    obtain ⟨N,hN⟩ := ha.short_deletion A (fun _ he => he) ha.short_basis A hf
    obtain ⟨l, hl, _, _, hm⟩ := hN N le_rfl
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos hl
    exact (hm x hx).2 (hm x hx).1
  · intro C hC
    obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp
      (rate_dominates_log hh (show 0 < C/c by positivity))
    obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp
      ((compare_scales h).and (IntegerChoice.dominates hh))
    refine ⟨max M (max (jump (s.a 0)) (jump (jump L))),?_⟩
    intro n hn
    have hnm := (le_max_left _ _).trans hn
    have hn' := (le_max_right _ _).trans hn
    obtain ⟨a,hl,hu,m,hm,pack⟩ := s.supply hp ((le_max_left _ _).trans hn')
    have hLa : L ≤ a := le_of_not_gt fun hlt =>
      (not_lt_of_ge ((jump_mono (jump_mono hlt.le)).trans ((le_max_right _ _).trans hn'))) hu
    obtain ⟨hupp,hvol⟩ := hL a hLa
    have ha' : c * rate h n ≤ m := by
      rw [hc]
      exact (inv_mul_le_iff₀ (factor_pos h)).mpr (hupp n hl hu m (hvol.trans hm))
    rw [← eq] at pack
    obtain ⟨F,hF,valid,nd⟩ := Source.unordered hp pack
    have hq : c * rate h n ≤ (F.card : ℝ) := ha'.trans (by exact_mod_cast hF)
    have hlog := hM n hnm
    rw [div_mul_eq_mul_div, div_le_iff₀ pos, mul_comm _ c] at hlog
    refine ⟨F,hq,hlog.trans hq,?_,?_⟩
    · intro u hu
      obtain ⟨he,hs,hm'⟩ := valid.1 u hu
      exact ⟨he,hs,nd u hu,hm'⟩
    · intro u hu v hv x hxu hxv
      by_contra hne
      have hd : Disjoint u.toFinset v.toFinset := valid.2 hu hv hne
      exact Finset.disjoint_left.mp hd (Multiset.mem_toFinset.mpr hxu)
        (Multiset.mem_toFinset.mpr hxv)
  · rintro D hd ⟨N,hN⟩ E hE
    apply Source.exact_iff.mpr
    apply finite_changes h hh D hd _ E hE
    apply Source.atMost_iff.mp
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨u,h₁,h₂,hs,hm⟩ := hN n hn
    exact ⟨u.card,h₁,h₂,u,rfl,hs,hm⟩

#print axioms manuscript
end DisjointBasis.Effective

