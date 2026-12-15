import StrictMain

/-!
Check the "least order" convention directly, for both specified sets.
The abstract stage conditions themselves imply unboundedly many genuine
holes for every shorter length, even after arbitrary finite additions.
-/
namespace OrderCheck
open DisjointBasis Finset

def wide (A : Set ℕ) (b : ℕ) : Set ℕ :=
  {x | x ∈ A ∨ x < b ∨ b^55 < x}

variable {h : ℕ} {mass : ℕ → ℕ}

theorem room (s : Run h mass) (hh : 0 < h) (i : ℕ) :
    Compatible (jump (s.a i)) (s.F i) (s.B i) (wide s.union (jump (s.a i))) := by
  have hc := s.compat hh i
  refine ⟨fun S hS x hx => Or.inl (hc.includes S hS x hx),fun x hx => Or.inl (hc.subset hx),?_⟩
  intro x hx lo hi
  rcases hx with hx|hx|hx
  · exact hc.protect x hx lo hi
  · exact False.elim ((not_lt_of_ge lo) hx)
  · exact False.elim ((not_lt_of_ge hi) hx)

theorem even_list (l : List ℕ) (he : ∀ x ∈ l, x % 2 = 0) : l.sum % 2 = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons]
    have first := he x (by simp)
    have tail := ih fun y hy => he y (List.mem_cons_of_mem _ hy)
    omega

theorem sum_round (S : Finset ℕ) (l : List ℕ) :
    let g := fun x => if x ∈ S then x-1 else x
    (l.map g).sum ≤ l.sum ∧ l.sum ≤ (l.map g).sum + l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro g
    have hp : g x ≤ x ∧ x ≤ g x + 1 := by unfold g; split <;> omega
    obtain ⟨le,ge⟩ := ih
    change (l.map g).sum ≤ l.sum at le
    change l.sum ≤ (l.map g).sum + l.length at ge
    rw [List.map_cons,List.sum_cons,List.sum_cons,List.length_cons]
    omega

/-- An unrestricted lower interval allows every occurrence in an all-odd
control set to be moved down by one. All lost units fit in one extra term. -/
theorem odd_protection {A : Set ℕ} {S : Finset ℕ} {b : ℕ}
    (hh : 0 < h) (hb : h ≤ b) (area : ∀ x ∈ S, h ≤ x ∧ x < b)
    (odd : ∀ x ∈ S, x % 2 ≠ 0) (pro : Protected (wide A b) h b S) :
    ∃ y, b ≤ y ∧ y ≤ b^55 ∧
      ∀ l : List ℕ, l.length < h → l.sum = y → ¬∀ x ∈ l, x ∈ wide A b := by
  obtain ⟨y,hy,cover⟩ := pro
  refine ⟨y,hy,?_,?_⟩
  · by_contra! tooBig
    obtain ⟨x,hx,hs⟩ := cover [y] (by simp; omega) (by simp)
      (by intro x hx; rw [List.mem_singleton.mp hx]; exact Or.inr (Or.inr tooBig))
    have := (area x hs).2
    have := List.mem_singleton.mp hx
    omega
  · intro l len sum inc
    let g := fun x => if x ∈ S then x-1 else x
    let r := l.sum - (l.map g).sum
    obtain ⟨lo,hi⟩ := sum_round S l
    change (l.map g).sum ≤ l.sum at lo
    change l.sum ≤ (l.map g).sum + l.length at hi
    have hr : r < h := by unfold r; omega
    have pos : ∀ x ∈ l, g x ∈ wide A b ∧ g x ∉ S := by
      intro x hx
      by_cases hs : x ∈ S
      · rw [show g x = x-1 by simp [g,hs]]
        have up := (area x hs).2
        refine ⟨Or.inr (Or.inl (by omega)),?_⟩
        intro hs'
        have := odd x hs
        have := odd (x-1) hs'
        omega
      · simpa [g,hs] using inc x hx
    have rep : (r::l.map g).sum = y := by
      rw [List.sum_cons]
      unfold r
      omega
    obtain ⟨x,hx,hs⟩ := cover (r::l.map g) (by simp; omega) rep (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Or.inr (Or.inl (by omega))
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      exact (pos z hz).1)
    rcases List.mem_cons.mp hx with hxr|hx
    · have := (area x hs).1
      omega
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact (pos z hz).2 hs

/-- At an odd target, meeting every outgoing set with even terms is
impossible. Either we already have a protected gap or the following
stage protects an all-odd set. -/
theorem stage_gap (s : Run h mass) (hh : 0 < h) (i : ℕ)
    (large : h * (100*h) ≤ s.a i) :
    ∃ b ≥ jump (s.a i), ∃ y, b ≤ y ∧ y ≤ b^55 ∧
      ∀ l : List ℕ, l.length < h → l.sum = y → ¬∀ x ∈ l, x ∈ wide s.union b := by
  let a := s.a i
  let b := jump a
  have hb : h ≤ floorAt h b :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 100*h)).mpr (large.trans (le_jump a))
  have safe : 1 ≤ safeAt h a :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 300*h)).mpr (by simpa using s.big i)
  have big : 300*h ≤ b := (s.big i).trans (le_jump a)
  have hp : 0 < b := by omega
  have nxt : jump (s.a (i+1)) = jump b := by rw [s.next]
  have bx : 2*b+1 ≤ b^55 := by
    have h4 : 4 ≤ b := by omega
    have sq : 2*b+1 ≤ b^2 := by nlinarith
    exact sq.trans (Nat.pow_le_pow_right hp (by decide : 2 ≤ 55))
  have upper : 2*b+1 < jump b := bx.trans_lt
    (Nat.pow_lt_pow_right (show 1 < b by omega) (by decide : 55 < 60))
  have handle := ((s.stage i).handle (2*b+1) (by change b ≤ 2*b+1; omega)
    upper _ (room s hh i)).2
  rcases handle with regular|exceptional
  · let evens := {x : ℕ | x % 2 = 0}
    have miss : ¬∀ S ∈ s.F (i+1), Meets evens S := by
      intro hit
      obtain ⟨l,_,hs,hm⟩ := regular evens hit
      have he := even_list l fun x hx => (hm x hx).1
      omega
    push_neg at miss
    obtain ⟨S,hs,miss⟩ := miss
    have odd : ∀ x ∈ S, x % 2 ≠ 0 := fun x hx he => miss ⟨x,hx,he⟩
    have area : ∀ x ∈ S, h ≤ x ∧ x < jump b := by
      intro x hx
      obtain ⟨low,high⟩ := ((s.stage i).valid.2 S hs).2 x hx
      exact ⟨hb.trans low,high⟩
    have protectedAt := (s.stage (i+1)).incoming _ (room s hh (i+1)) S hs
    rw [nxt] at protectedAt
    exact ⟨jump b,le_jump b,odd_protection hh ((show h ≤ b by omega).trans (le_jump b))
      area odd protectedAt⟩
  · refine ⟨b,le_rfl,2*b+1,by omega,bx,?_⟩
    intro l len sum inc
    have zero : 0 ∈ wide s.union b := Or.inr (Or.inl hp)
    have hsafe : safeAt h a ≤ 0 :=
      exceptional (0::l) (by simp; omega) (by simp [sum])
        (by simpa only [List.forall_mem_cons] using And.intro zero inc)
        0 (List.mem_cons_self ..)
    omega

/-- A hole has to use an outsider x of size at least the 55th root of y.
Both the outsider and y can be taken above any prescribed lower bound. -/
theorem big_gaps (s : Run h mass) (hh : 0 < h) (L : ℕ) :
    ∃ y ≥ L, ∀ l : List ℕ, l.length < h → l.sum = y →
      ∃ x ∈ l, x ∉ s.union ∧ L ≤ x ∧ y ≤ x^55 := by
  let i := max L (h * (100*h))
  have li := (s.growing hh).id_le i
  obtain ⟨b,hb,y,hy,top,miss⟩ :=
    stage_gap s hh i ((le_max_right _ _).trans li)
  have lb : L ≤ b := (le_max_left _ _).trans (li.trans ((le_jump _).trans hb))
  refine ⟨y,lb.trans hy,?_⟩
  intro l len sum
  have outsider := miss l len sum
  push_neg at outsider
  obtain ⟨x,hx,ho⟩ := outsider
  have ha : b ≤ x := le_of_not_gt fun he => ho (Or.inr (Or.inl he))
  exact ⟨x,hx,fun he => ho (Or.inl he),lb.trans ha,top.trans (Nat.pow_le_pow_left ha _)⟩

/-- This is stronger than failing to be a basis of each separate lower
order. Even the union of all shorter sumsets misses infinitely many targets.
The bound applies uniformly to finite additions and arbitrary deletions. -/
theorem true_order (h : ℕ) (hh : 3 ≤ h) :
    ∀ A : Set ℕ, (A = {n | Effective.member h n = true} ∨
                  A = {n | Strict.member h n = true}) →
      (∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ,
        u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ A) ∧
      (∀ L : ℕ, ∃ y ≥ L, ∀ u : Multiset ℕ, u.card < h → u.sum = y →
        ∃ x ∈ u, x ∉ A ∧ L ≤ x ∧ y ≤ x^55) ∧
      (∀ D : Set ℕ, (D \ A).Finite → ∀ N : ℕ, ∃ n ≥ N,
        ¬∃ u : Multiset ℕ, u.card < h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D) := by
  intro A casesA
  have pos : 0 < h := by omega
  have gaps (L : ℕ) : ∃ y ≥ L, ∀ u : Multiset ℕ, u.card < h → u.sum = y →
        ∃ x ∈ u, x ∉ A ∧ L ≤ x ∧ y ≤ x^55 := by
    obtain ⟨s,he⟩ : ∃ s : Run h (IntegerChoice.mass h), A = s.union := by
      rcases casesA with rfl|rfl
      · exact ⟨Effective.run hh, Set.ext (Effective.membership hh)⟩
      · exact ⟨Strict.run hh, Set.ext (Strict.membership hh)⟩
    obtain ⟨y,hy,short⟩ := big_gaps s pos L
    refine ⟨y,hy,?_⟩
    intro u lt sum
    obtain ⟨x,hx,m⟩ := short u.toList (by simpa)
      (by rw [← Multiset.sum_coe,Multiset.coe_toList,sum])
    rw [he]
    exact ⟨x,Multiset.mem_toList.mp hx,m⟩
  refine ⟨?_,gaps,?_⟩
  · obtain ⟨N,hN⟩ : ∃ N : ℕ, ∀ n ≥ N, ∃ F : Finset (Multiset ℕ),
        1 * Real.log n ≤ (F.card : ℝ) ∧
        (∀ u ∈ F, u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ A) := by
      rcases casesA with rfl|rfl
      · obtain ⟨M,hM⟩ := (Effective.manuscript h hh).2.2.2.2.1 1 (by norm_num)
        refine ⟨M,fun n hn => ?_⟩
        obtain ⟨F,_,c,v,_⟩ := hM n hn
        exact ⟨F,c,v⟩
      · obtain ⟨M,hM⟩ := (Strict.quantitative h hh).2.2.2 1 (by norm_num)
        refine ⟨M,fun n hn => ?_⟩
        obtain ⟨F,_,c,v,_⟩ := hM n hn
        exact ⟨F,c,v⟩
    refine ⟨max 2 N,fun n hn => ?_⟩
    obtain ⟨F,hc,v⟩ := hN n ((le_max_right _ _).trans hn)
    have hlog := Real.log_pos (show (1:ℝ) < n by
      exact_mod_cast (show 1 < n from (le_max_left 2 N).trans hn))
    rw [one_mul] at hc
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < F.card by exact_mod_cast hlog.trans_le hc)
    exact ⟨u,v _ hu⟩
  · intro D hd N
    obtain ⟨K,hK⟩ := hd.bddAbove
    obtain ⟨y,hy,miss⟩ := gaps (max N (K+1))
    refine ⟨y,(le_max_left _ _).trans hy,?_⟩
    rintro ⟨u,lt,sum,inside⟩
    obtain ⟨x,hx,out,lb,_⟩ := miss u lt sum
    have : x ≤ K := hK (show x ∈ D \ A from ⟨inside x hx,out⟩)
    omega

#print axioms odd_protection
#print axioms stage_gap
#print axioms big_gaps
#print axioms true_order
end OrderCheck

