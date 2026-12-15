import Disjoint.Zones

/-!
The interval arithmetic behind the construction. At a protected integer any
representation, padded to length h by zeros, has r terms near 3328U. The
three remaining terms must be one low point and one of each inserted kind.
-/

namespace DisjointBasis.Explicit

namespace Grid
variable (g : Grid)

def Fits (z : ℤ) : Prop :=
  1664*g.U+2*g.W-g.highCut ≤ z ∧ z ≤ 1664*g.U-2*g.W+g.lowCut

def RawRange (x : ℤ) : Prop :=
  (0 ≤ x ∧ x ≤ 128*g.U-g.highCut) ∨ (256*g.U+g.lowCut ≤ x ∧ x ≤ 320*g.U) ∨
    (704*g.U ≤ x ∧ x ≤ 768*g.U) ∨ (968*g.U ≤ x ∧ x ≤ 1024*g.U-g.highCut)

theorem raw_range {x : ℤ} (h : g.Raw x) : g.RawRange x := by
  unfold Raw Low at h
  unfold RawRange
  omega

set_option maxHeartbeats 1200000 in
theorem raw_three {x y z : ℤ} (hx : g.Raw x) (hy : g.Raw y) (hz : g.Raw z) :
    ¬ g.Fits (x+y+z) := by
  have h1 := g.raw_range hx
  have h2 := g.raw_range hy
  have h3 := g.raw_range hz
  have hw := g.Wpos
  have hu := g.Upos
  have hc := g.cuts
  clear hx hy hz
  unfold RawRange at h1 h2 h3
  unfold Fits
  omega

theorem raw_two {x y z : ℤ} (hx : g.Raw x) (hy : g.Raw y)
    (hz : (495*g.U ≤ z ∧ z ≤ 497*g.U) ∨ (1167*g.U ≤ z ∧ z ≤ 1169*g.U)) :
    ¬ g.Fits (x+y+z) := by
  have h1 := g.raw_range hx
  have h2 := g.raw_range hy
  have hw := g.Wpos
  have hu := g.Upos
  have hc := g.cuts
  clear hx hy
  unfold RawRange at h1 h2
  unfold Fits
  omega

theorem raw_left_left {x y z : ℤ} (hx : g.Raw x) (hy : g.LeftTerm y) (hz : g.LeftTerm z) :
    ¬ g.Fits (x+y+z) := by
  have := g.raw_range hx
  have h1 := g.left_range hy
  have h2 := g.left_range hz
  have hw := g.Wpos
  have hu := g.Upos
  have hc := g.cuts
  unfold RawRange at this
  unfold Fits
  omega

end Grid

namespace Table
variable {g : Grid} (t : Table g)

theorem identify_low {v p q : ℤ} (hv : t.Minor v) (hp : g.LeftTerm p) (hq : t.RightTerm q)
    (hf : g.Fits (v+p+q)) : g.Low v := by
  have := g.left_range hp
  have := t.right_range hq
  have := g.cuts
  have := g.Wpos
  have := g.Upos
  unfold Grid.Fits at hf
  rcases hv with h | h | h
  · rcases h with h | h | h | h
    · exact h
    all_goals omega
  · have := g.left_range h
    omega
  · have := t.right_range h
    omega

theorem two_right {x y z : ℤ} (hx : t.RightTerm x) (hy : t.RightTerm y) (hz : t.Minor z) :
    ¬ g.Fits (x+y+z) := by
  have := t.right_range hx
  have := t.right_range hy
  have := t.minor_range hz
  have := g.cuts
  have := g.Wpos
  have := g.Upos
  unfold Grid.Fits
  omega

theorem three_left {x y z : ℤ} (hx : g.LeftTerm x) (hy : g.LeftTerm y) (hz : g.LeftTerm z) :
    ¬ g.Fits (x+y+z) := by
  have := g.left_range hx
  have := g.left_range hy
  have := g.left_range hz
  have := g.cuts
  have := g.Wpos
  have := g.Upos
  unfold Grid.Fits
  omega

def Recognized (l : List ℤ) : Prop :=
  ∃ v p q, l.Perm [v,p,q] ∧ g.Low v ∧ g.LeftTerm p ∧ t.RightTerm q

private theorem recognize_aux {v p q : ℤ} {l : List ℤ} (hl : l.Perm [v,p,q])
    (hv : t.Minor v) (hp : g.LeftTerm p) (hq : t.RightTerm q)
    (hf : g.Fits (v+p+q)) : t.Recognized l :=
  ⟨v,p,q,hl,t.identify_low hv hp hq hf,hp,hq⟩

theorem recognize {x y z : ℤ} (hx : t.Minor x) (hy : t.Minor y) (hz : t.Minor z)
    (hf : g.Fits (x+y+z)) : t.Recognized [x,y,z] := by
  have h1 : g.Fits (x+z+y) := by rw [add_right_comm]; exact hf
  have h2 : g.Fits (y+x+z) := by rw [add_comm y x]; exact hf
  have h3 : g.Fits (y+z+x) := by rw [add_right_comm]; exact h2
  have h4 : g.Fits (z+x+y) := by rw [add_comm z x]; exact h1
  have h5 : g.Fits (z+y+x) := by rw [add_right_comm]; exact h4
  have xy : [x,y,z].Perm [y,x,z] := List.Perm.swap _ _ _
  have yz : [x,y,z].Perm [x,z,y] := List.Perm.cons _ (List.Perm.swap _ _ _)
  have yzx : [x,y,z].Perm [y,z,x] := xy.trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  have zxy : [x,y,z].Perm [z,x,y] := yz.trans (List.Perm.swap _ _ _)
  have zyx : [x,y,z].Perm [z,y,x] := zxy.trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  rcases hx with a | a | a <;> rcases hy with b | b | b <;> rcases hz with c | c | c
  · exact (g.raw_three a b c hf).elim
  · exact (g.raw_two a b (.inl (g.left_range c)) hf).elim
  · exact (g.raw_two a b (.inr (t.right_range c)) hf).elim
  · exact (g.raw_two a c (.inl (g.left_range b)) h1).elim
  · exact (g.raw_left_left a b c hf).elim
  · exact t.recognize_aux (.refl _) (.inl a) b c hf
  · exact (g.raw_two a c (.inr (t.right_range b)) h1).elim
  · exact t.recognize_aux yz (.inl a) c b h1
  · exact (t.two_right b c (.inl a) h3).elim
  · exact (g.raw_two b c (.inl (g.left_range a)) h3).elim
  · exact (g.raw_left_left b a c h2).elim
  · exact t.recognize_aux xy (.inl b) a c h2
  · exact (g.raw_left_left c a b h4).elim
  · exact (three_left a b c hf).elim
  · exact t.recognize_aux (.refl _) (.inr (.inl a)) b c hf
  · exact t.recognize_aux zxy (.inl c) a b h4
  · exact t.recognize_aux yz (.inr (.inl a)) c b h1
  · exact (t.two_right b c (.inr (.inl a)) h3).elim
  · exact (g.raw_two b c (.inr (t.right_range a)) h3).elim
  · exact t.recognize_aux yzx (.inl b) c a h3
  · exact (t.two_right a c (.inl b) h1).elim
  · exact t.recognize_aux zyx (.inl c) b a h5
  · exact t.recognize_aux yzx (.inr (.inl b)) c a h3
  · exact (t.two_right a c (.inr (.inl b)) h1).elim
  · exact (t.two_right a b (.inl c) hf).elim
  · exact (t.two_right a b (.inr (.inl c)) hf).elim
  · exact (t.two_right a b (.inr (.inr c)) hf).elim

private theorem split_terms (l : List ℤ) (hl : ∀ x ∈ l, t.Minor x ∨ g.Pad x) :
    ∃ u v : List ℤ, l.Perm (u ++ v) ∧ (∀ x ∈ u, t.Minor x) ∧ (∀ x ∈ v, g.Pad x) := by
  induction l with
  | nil => exact ⟨[],[],.refl _,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨u,v,hp,hu,hv⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rcases hl x (by simp) with hx | hx
    · exact ⟨x::u,v,hp.cons x,by simpa using And.intro hx hu,hv⟩
    · exact ⟨u,x::v,(hp.cons x).trans List.perm_middle.symm,hu,by simpa using And.intro hx hv⟩

private theorem pad_count {u v : List ℤ} (hu : ∀ x ∈ u, t.Minor x) (hv : ∀ x ∈ v, g.Pad x)
    (hlen : u.length + v.length = g.r+3)
    (hs : Near (u.sum+v.sum) g.Y g.W) : v.length = g.r ∧ g.Fits u.sum := by
  have hl := v.card_nsmul_le_sum _ (fun x hx => (g.pad_range (hv x hx)).1)
  have hr := v.sum_le_card_nsmul _ (fun x hx => (g.pad_range (hv x hx)).2)
  have hu1 := u.card_nsmul_le_sum _ (fun x hx => (t.minor_range (hu x hx)).1)
  have hu2 := u.sum_le_card_nsmul _ (fun x hx => (t.minor_range (hu x hx)).2)
  simp only [nsmul_eq_mul,mul_zero] at hl hr hu1 hu2
  have hp := g.pad_bound
  have hn : (v.length:ℤ) ≤ g.h := by unfold Grid.h; omega
  have hm : (v.length:ℤ)*(g.H*g.M+g.w) ≤ g.U :=
    (mul_le_mul_of_nonneg_right hn (add_nonneg (mul_nonneg g.Hpos.le g.Mpos.le) g.wpos.le)).trans hp
  have hm' : (v.length:ℤ)*(g.L*g.M+g.w) ≤ g.U :=
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right g.cap_chain.2.2.1 g.Mpos.le) le_rfl)
      (Int.natCast_nonneg _)).trans hm
  have hwu : g.W ≤ g.U := by have := g.small; have := g.Wpos; omega
  unfold Near Grid.Y at hs
  have he : v.length = g.r := by
    unfold Grid.d at hs hl hr
    have hlen' : (u.length:ℤ)+v.length = (g.r:ℤ)+3 := by omega
    rcases lt_trichotomy v.length g.r with h | h | h
    · have hlt := mul_le_mul_of_nonneg_right (by omega : (v.length:ℤ)+1 ≤ g.r) g.Upos.le
      linarith only [hs.1,hr,hm,hwu,hu2,hlt,congrArg (· * g.U) hlen',g.Upos]
    · exact h
    · have hlt := mul_le_mul_of_nonneg_right (by omega : (g.r:ℤ)+1 ≤ v.length) g.Upos.le
      linarith only [hs.2,hl,hm',hwu,hu1,hlt,g.Upos]
  rw [he] at hl hr
  refine ⟨he,?_⟩
  unfold Grid.Fits Grid.highCut Grid.lowCut
  constructor <;> linarith only [hs.1,hs.2,hl,hr]

theorem decompose {l : List ℤ} (hlen : l.length = g.r+3)
    (hs : Near l.sum g.Y g.W) (hl : ∀ x ∈ l, t.Allowed x ∧ 0 ≤ x) :
    ∃ v p q ws, l.Perm (v::p::q::ws) ∧ g.Low v ∧ g.LeftTerm p ∧ t.RightTerm q ∧
      ws.length = g.r ∧ ∀ x ∈ ws, g.Pad x := by
  have hu : ∀ x ∈ l, t.Minor x ∨ g.Pad x := by
    intro x hx
    rcases (hl x hx).1 with h | h | h
    · exact .inl h
    · exact .inr h
    · have := List.single_le_sum (fun y hy => (hl y hy).2) x hx
      have := g.small
      have := g.Upos
      unfold Near at hs
      omega
  obtain ⟨u,w,hp,h1,h2⟩ := t.split_terms l hu
  rw [hp.sum_eq,List.sum_append] at hs
  rw [hp.length_eq,List.length_append] at hlen
  obtain ⟨hk,hf⟩ := t.pad_count h1 h2 hlen hs
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (show u.length = 3 by omega)
  rw [List.sum_cons,List.sum_cons,List.sum_singleton,←add_assoc] at hf
  obtain ⟨v,p,q,hperm,hv,hp',hq⟩ := t.recognize (h1 x (by simp))
    (h1 y (by simp)) (h1 z (by simp)) hf
  exact ⟨v,p,q,w,hp.trans (hperm.append_right w),hv,hp',hq,hk,h2⟩

#print axioms decompose
end Table
end DisjointBasis.Explicit
