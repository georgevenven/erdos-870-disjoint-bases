import StrictStage

/-!
This search requires distinct terms in the forcing test. It uses the same
integer start, candidate enumeration and computable bounds as Effective.
It defines a new witness. No equality with the earlier witness is assumed.
-/

namespace DisjointBasis.Strict
open Finset IntegerChoice
open DisjointBasis.Effective (words mem_words Candidate choices mem_subsets
  Shield shield_iff Many many_iff Safe safe_iff small sandwich large_compatible small_compatible)

def Force (G : Family) (c h n cutoff : ℕ) : Prop :=
  ∀ D ∈ (range c).powerset, (∀ S ∈ G, ∃ x ∈ S, x ∈ D) →
    ∃ l ∈ words n h, l.length = h ∧ l.sum = n ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ D ∧ cutoff ≤ x

instance (G : Family) (c h n cutoff : ℕ) : Decidable (Force G c h n cutoff) := by
  unfold Force
  infer_instance

theorem force_iff {G : Family} {c h n cutoff : ℕ} (hg : ∀ S ∈ G, ∀ x ∈ S, x < c) :
    Force G c h n cutoff ↔ ForcesDistinct G h n cutoff := by
  constructor
  · intro hf D hd
    classical
    let d := (range c).filter (· ∈ D)
    have hit : ∀ S ∈ G, ∃ x ∈ S, x ∈ d := by
      intro S hs
      obtain ⟨x,hx,hy⟩ := hd S hs
      exact ⟨x,hx,mem_filter.mpr ⟨mem_range.mpr (hg S hs x hx),hy⟩⟩
    obtain ⟨l,_,hl,hs,nd,hm⟩ := hf d (mem_powerset.mpr (filter_subset _ _)) hit
    exact ⟨l,⟨hl,hs,fun x hx => ⟨(mem_filter.mp (hm x hx).1).2,(hm x hx).2⟩⟩,nd⟩
  · intro hf D _ hd
    obtain ⟨l,⟨hl,he,hm⟩,nd⟩ := hf D hd
    exact ⟨l,mem_words hl.le he.le,hl,he,nd,hm⟩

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
    Test h a F q ↔ StrongStage h a (mass h a) (mass h (jump a)) F q.2 q.1 := by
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

/-- The fallback is unreachable for every stage used below. -/
def select (h a : ℕ) (F : Family) : Candidate :=
  ((choices a).find? fun q => decide (Test h a F q)).getD (∅,∅)

theorem select_spec {h a : ℕ} {F : Family} (hh : 3 ≤ h) (ha : start h ≤ a)
    (v : Valid h a (mass h a) F) :
    StrongStage h a (mass h a) (mass h (jump a)) F (select h a F).2 (select h a F).1 := by
  obtain ⟨B,G,st⟩ := strong_step hh ha v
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
    · change StrongStage h a _ _ F G (C : Set ℕ)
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
  stage i := (select_spec hh (invariant hh i).1 (invariant hh i).2).forget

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
end DisjointBasis.Strict
