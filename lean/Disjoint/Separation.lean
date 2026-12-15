import Disjoint.Geometry

/-!
Eliminate mixed sums. The first gaps enforce the index of a target. The
isolated seeds serve other integers in its neighborhood. The last gaps
force exact agreement of the coefficients of M.
-/

namespace DisjointBasis.Explicit
namespace Grid
variable (g : Grid)

theorem multiple_gap {v j : ℤ} (hv : g.Low v) (hj : j ≤ g.J)
    (he : Near v (j*g.M) (4*g.Z)) : j = 0 := by
  rcases lt_trichotomy j 0 with hn | hn | hn
  · have hh := mul_le_mul_of_nonneg_right (show j ≤ -1 by omega) g.Mpos.le
    have := g.mLarge
    have := g.Zpos
    have := hv.1
    unfold Near at he
    omega
  · exact hn
  · exact (hv.2.2.2.2 j hn hj he).elim

theorem near_seed {v s : ℤ} (hv : g.Low v) (hs : g.Isolated s)
    (he : Near v s (6*g.W)) : v = s := by
  have hb := g.seed_bounds hs
  have hw := g.Wpos
  have hd : 16*(g.b+1)*g.W = 16*g.b*g.W + 16*g.W := by ring
  unfold Near at he
  rcases hv.2.2.2.1 (by omega) (by omega) with h | h
  · have := g.small
    have := g.wpos
    unfold Near at h
    omega
  · obtain ⟨i,_,_,rfl⟩ := hs
    obtain ⟨j,_,_,rfl⟩ := h
    suffices i = j by rw [this]
    unfold seed at he
    rcases lt_trichotomy i j with hlt | hlt | hlt
    · have h := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) hw.le
      linarith
    · exact hlt
    · have h := mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) hw.le
      linarith

theorem near_dense {v : ℤ} (hv : g.Low v) (he : Near v g.Z (6*g.W)) :
    Near v g.Z g.w := by
  have hw := g.Wpos
  have hb := mul_nonneg g.bpos.le hw.le
  have hd : 16*(g.b+1)*g.W = 16*(g.b*g.W) + 16*g.W := by ring
  unfold Near at he
  rcases hv.2.2.2.1 (by omega) (by omega) with h | h
  · exact h
  · have := g.seed_bounds h
    omega

end Grid

namespace Table
variable {g : Grid} (t : Table g)

/-- A contribution from the right term prescribed for another target cannot
    change which old set is met at the current target. -/
theorem cross_target {i j n s v : ℤ} (hi : t.active i) (hj : t.active j)
    (hn : Near n (g.target i) g.narrow) (hs : t.cell j s) (hv : g.Low v)
    (he : v = s+n-g.target j) :
    g.safe ≤ v ∧ (n = g.target i → t.cell i v) := by
  have hval := t.val j hj s hs
  have h0 := hv.1
  have hm := g.edge
  have hw := g.w_le_narrow
  have hw' := g.wpos
  have hp := g.pLarge
  have hsm := g.small
  have hlo := g.safePos
  unfold Near at hn
  rcases lt_trichotomy i j with h | h | h
  · have hlt := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) g.ppos.le
    rw [add_mul,one_mul] at hlt
    unfold Grid.target at hn he
    omega
  · subst j
    constructor
    · omega
    · intro heq
      rwa [show v = s by omega]
  · have hlt := mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) g.ppos.le
    rw [add_mul,one_mul] at hlt
    constructor
    · unfold Grid.target at hn he
      omega
    · intro heq
      have hi' := t.idx i hi
      have hj' := t.idx j hj
      apply False.elim
      apply hv.2.2.1 (i-j) (by omega) (by omega)
      unfold Near
      rw [sub_mul]
      unfold Grid.target at he heq
      omega

private theorem special_case {i n n₀ s v : ℤ} (hi : t.active i)
    (hn : Near n (g.target i) g.narrow) (hn' : Near n g.Y g.W)
    (h₀ : g.Broad n₀) (kind : t.Special n₀ s) (hv : g.Low v)
    (he : v = s+n-n₀) :
    g.safe ≤ v ∧ (n = g.target i → t.cell i v) := by
  rcases kind with ⟨j,hj,rfl,hs⟩ | ⟨hs,hc⟩
  · exact t.cross_target hi hj hn hs hv he
  · have hw := g.Wpos
    unfold Grid.Broad Near at h₀
    unfold Near at hn'
    have eq := g.near_seed hv hs (by unfold Near; omega)
    have := g.seed_bounds hs
    have := g.small
    have := g.edge
    have := g.w_le_narrow
    have := g.late
    have := g.wpos
    refine ⟨by omega,?_⟩
    intro h
    exact (hc ⟨i,hi,by omega⟩).elim

theorem resolve_low {i n n₀ s j e k u v : ℤ} (hi : t.active i)
    (hn : Near n (g.target i) g.narrow) (hv : g.Low v)
    (ht : g.Tier ((g.r:ℤ)+1) k u) (hp : t.Permit n₀ s j e)
    (he : v = s+n-n₀+(j-k)*g.M-e-u) :
    g.safe ≤ v ∧ (n = g.target i → t.cell i v) := by
  have hn' := t.exceptional_bound (show t.Exceptional n from ⟨i,hi,hn⟩)
  have hk : (g.r:ℤ)+1 ≤ g.h := by unfold Grid.h; omega
  obtain ⟨hs,hs',hj,hj',he₁,he₂⟩ := t.permit_bounds hp
  obtain ⟨hkl,hku,hu₁,hu₂⟩ := g.tier_bound hk ht
  have h0 := hp.1
  have hsm := g.small
  have hw := g.wpos
  have hJ := g.Jpos
  have hmatch : j-k = 0 := by
    apply g.multiple_gap hv (by omega)
    unfold Grid.Broad Near at h0
    unfold Near at hn' ⊢
    omega
  rw [hmatch,zero_mul] at he
  rcases hp.2.2.2.2.2 with ⟨hspec,hcap,ee⟩ | ⟨hfar,eq⟩
  · have hu := g.tier_exact hk ht (by omega) (by omega)
    exact t.special_case hi hn hn' h0 hspec hv (by omega)
  · have hv' : Near v g.Z (6*g.W) := by
      unfold Grid.Broad Near at h0
      unfold Near at hn' ⊢
      omega
    have hsmall := g.near_dense hv hv'
    have hx := g.edge
    have := g.late
    unfold Near at hsmall
    refine ⟨by omega,?_⟩
    intro hc
    have huw := ht.2.2.1
    have huw' := ht.2.2.2.1
    have bound : g.narrow = ((g.r:ℤ)+1)*g.w+4*g.w := by
      unfold Grid.narrow Grid.h
      ring
    rw [neg_mul] at huw
    exact (hfar ⟨i,hi,by unfold Near; omega⟩).elim

theorem analyze {i n : ℤ} {l : List ℤ} (hi : t.active i)
    (hn : Near n (g.target i) g.narrow) (hlen : l.length = g.r+3) (hs : l.sum = n)
    (hl : ∀ x ∈ l, t.Allowed x ∧ 0 ≤ x) :
    (∀ x ∈ l, g.safe ≤ x) ∧ (n = g.target i → ∃ x ∈ l, t.cell i x) := by
  have hn' := t.exceptional_bound (show t.Exceptional n from ⟨i,hi,hn⟩)
  obtain ⟨v,p,q,ws,perm,hv,hp,hq,hw,hws⟩ := t.decompose hlen (by rwa [hs]) hl
  have hqr := t.right_range hq
  have hpr := g.left_range hp
  obtain ⟨n₀,s,j,e,hperm,hq⟩ := hq
  obtain ⟨k₀,u₀,ht₀,hsum⟩ := g.pad_sum hws
  rw [hw] at ht₀ hsum
  obtain ⟨kp,up,hd,hp⟩ := hp
  have htotal := g.tier_add (Int.natCast_nonneg _) ht₀ hd
  have hsum' := perm.sum_eq
  simp only [List.sum_cons] at hsum'
  have he : v = s+n-n₀+(j-(k₀+kp))*g.M-e-(u₀+up) := by
    unfold Grid.Y at hq
    linarith only [hs,hsum,hsum',hp,hq]
  obtain ⟨hmin,hcell⟩ := t.resolve_low hi hn hv htotal hperm he
  refine ⟨?_,fun hc => ⟨v,perm.mem_iff.mpr (by simp),hcell hc⟩⟩
  intro x hx
  have hsmall : g.safe ≤ g.U := by
    have := g.small
    have := g.safePos
    have := g.late
    have := g.edge
    have := g.wpos
    omega
  have hx' := perm.mem_iff.mp hx
  simp only [List.mem_cons] at hx'
  rcases hx' with rfl | rfl | rfl | hx'
  · exact hmin
  · have := g.Upos
    omega
  · have := g.Upos
    omega
  · have := g.pad_large (hws x hx')
    have := g.Upos
    omega

/-- Zeros may be used to pad short lists. The positive conclusion eliminates
    them automatically. -/
theorem analyze_short {i n : ℤ} {l : List ℤ} (hi : t.active i)
    (hn : Near n (g.target i) g.narrow) (hlen : l.length ≤ g.r+3) (hs : l.sum = n)
    (hl : ∀ x ∈ l, t.Allowed x ∧ 0 ≤ x) :
    (∀ x ∈ l, g.safe ≤ x) ∧ (n = g.target i → ∃ x ∈ l, t.cell i x) := by
  let u := l ++ List.replicate (g.r+3-l.length) (0:ℤ)
  have hu : u.length = g.r+3 := by simp only [u,List.length_append,List.length_replicate]; omega
  have hs' : u.sum = n := by simp [u,List.sum_replicate,hs]
  have hu' : ∀ x ∈ u, t.Allowed x ∧ 0 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hl x h
    · rw [(List.mem_replicate.mp h).2]
      exact ⟨t.past le_rfl g.bpos.le,le_rfl⟩
  obtain ⟨hm,hc⟩ := t.analyze hi hn hu hs' hu'
  refine ⟨fun x hx => hm x (List.mem_append_left _ hx),?_⟩
  intro hn'
  obtain ⟨x,hx,hc'⟩ := hc hn'
  refine ⟨x,?_,hc'⟩
  have hpos := g.safePos.trans_le (hm x hx)
  rcases List.mem_append.mp hx with h | h
  · exact h
  · have := (List.mem_replicate.mp h).2
    omega

#print axioms analyze_short
end Table
end DisjointBasis.Explicit
