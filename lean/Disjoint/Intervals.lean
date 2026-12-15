import Disjoint.Zones

/-! Integer box calculus and the reduction to the natural-number list of rows. -/
namespace DisjointBasis.Explicit.Table
variable {g : Grid} (t : Table g)

def WindowI (x : ℤ) : Prop := ∀ y, Near y x g.w → t.Zone y

def BoxI (m : ℕ) (n : ℤ) : Prop :=
  ∃ l : List ℤ, l.length = m ∧ l.sum = n ∧ ∀ x ∈ l, t.WindowI x

def Covers (m : ℕ) (l u : ℤ) : Prop := l ≤ u ∧ ∀ x, l ≤ x → x ≤ u → t.BoxI m x

theorem two_add {a b : ℕ} {x y : ℤ} (hx : t.BoxI a x) (hy : t.BoxI b y) :
    t.BoxI (a+b) (x+y) := by
  obtain ⟨l,hl,hs,hw⟩ := hx
  obtain ⟨r,hr,hs',hw'⟩ := hy
  refine ⟨l ++ r,by simp [hl,hr],by simp [hs,hs'],?_⟩
  intro z hz
  exact (List.mem_append.mp hz).elim (hw z) (hw' z)

theorem one_term {x : ℤ} (hx : t.WindowI x) : t.BoxI 1 x :=
  ⟨[x],rfl,by simp,by simpa using hx⟩

theorem copies (m : ℕ) {x : ℤ} (hx : t.WindowI x) : t.BoxI m (m*x) := by
  refine ⟨List.replicate m x,by simp,by simp [List.sum_replicate],?_⟩
  intro y hy
  rwa [(List.mem_replicate.mp hy).2]

theorem Covers.trim {t : Table g} {a b x y : ℤ} {m : ℕ}
    (h : t.Covers m a b) (hl : a ≤ x) (hu : y ≤ b) (he : x ≤ y) : t.Covers m x y :=
  ⟨he,fun z hx hy => h.2 z (hl.trans hx) (hy.trans hu)⟩

theorem Covers.join {t : Table g} {a b x y : ℤ} {m : ℕ}
    (h : t.Covers m a b) (k : t.Covers m x y) (hl : x ≤ b) (hu : a ≤ y) :
    t.Covers m a y := by
  refine ⟨hu,?_⟩
  intro z hz hz'
  by_cases he : z ≤ b
  · exact h.2 z hz he
  · exact k.2 z (by omega) hz'

theorem Covers.add {t : Table g} {a b x y : ℤ} {m n : ℕ}
    (h : t.Covers m a b) (k : t.Covers n x y) : t.Covers (m+n) (a+x) (b+y) := by
  refine ⟨add_le_add h.1 k.1,?_⟩
  intro z hl hu
  have := h.1
  have := k.1
  let v := min b (z-x)
  have hv : a ≤ v ∧ v ≤ b ∧ x ≤ z-v ∧ z-v ≤ y := by dsimp [v]; omega
  have he := t.two_add (h.2 _ hv.1 hv.2.1) (k.2 _ hv.2.2.1 hv.2.2.2)
  rwa [show v+(z-v) = z by omega] at he

theorem Covers.plus {t : Table g} {a b x : ℤ} {m n : ℕ}
    (h : t.Covers m a b) (k : t.BoxI n x) : t.Covers (m+n) (a+x) (b+x) :=
  h.add (x := x) (y := x) ⟨le_rfl,fun _ hl hu => (le_antisymm hu hl).symm ▸ k⟩

theorem window_zone {x : ℤ} (h : t.WindowI x) : g.w ≤ x ∧ t.Zone x := by
  have hf := (h (x-g.w) (by unfold Near; have := g.wpos; omega)).1
  have := g.fpos
  exact ⟨by omega,h _ (Near.self g.wpos.le)⟩

theorem toFullBox {h w n m b : ℕ} (hw : (w:ℤ) = g.w) (hm : (m:ℤ) = g.f)
    (hb : (b:ℤ) = g.c) (hbox : t.BoxI h n) :
    FullBox (fun x => x ∈ t.terms ∧ m ≤ x ∧ x < b) w h n := by
  obtain ⟨l,hl,hs,hz⟩ := hbox
  let r := l.map Int.toNat
  have he : r.map (Nat.cast : ℕ → ℤ) = l := by
    rw [show r = _ from rfl,List.map_map]
    apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
    intro x hx
    exact Int.toNat_of_nonneg (g.wpos.le.trans (t.window_zone (hz x hx)).1)
  refine ⟨r,by simp [r,hl],?_,?_⟩
  · have e : (r.sum:ℤ) = n := by rw [Nat.cast_list_sum,he,hs]
    omega
  · intro x hx
    have hx' : (x:ℤ) ∈ l := he ▸ (List.mem_map.mpr ⟨x,hx,rfl⟩ : (x:ℤ) ∈ r.map Nat.cast)
    have hi := hz _ hx'
    have := (t.window_zone hi).1
    refine ⟨by omega,?_⟩
    intro y h1 h2
    have ha := hi y (by unfold Near; omega)
    exact ⟨ha,by have := ha.1; omega,by have := ha.2.1; omega⟩

/-- Raw rows are all below the upper endpoint, also when h=3. -/
theorem low_zone {x : ℤ} (hf : g.f ≤ x) (hx : g.Low x) : t.Zone x := by
  have hb := hx.2.1
  have := g.cuts
  have := g.Wpos
  have := g.room
  have := g.y_lower
  have := g.Upos
  exact ⟨hf,by omega,.inl (.inl (.inl hx))⟩

theorem raw_zone {x : ℤ} (hf : g.f ≤ x) (hx : g.Raw x) : t.Zone x := by
  have := g.raw_bound hx
  have := g.room
  have := g.y_lower
  have := g.Upos
  exact ⟨hf,by omega,.inl (.inl hx)⟩

theorem left_zone {x : ℤ} (hx : g.LeftTerm x) : t.Zone x := by
  have := g.left_range hx
  have := g.room
  have := g.y_lower
  have := g.Upos
  have := g.zero_lower
  exact ⟨by omega,by omega,.inl (.inr (.inl hx))⟩

theorem right_zone {x : ℤ} (hx : t.RightTerm x) : t.Zone x := by
  have := t.right_range hx
  have := g.room
  have := g.y_lower
  have := g.Upos
  have := g.zero_lower
  exact ⟨by omega,by omega,.inl (.inr (.inr hx))⟩

theorem pad_zone {x : ℤ} (hx : g.Pad x) : t.Zone x := by
  have := g.pad_large hx
  have := g.Upos
  have := g.zero_lower
  have hc : 10000*g.h*g.U ≤ g.c := g.endLarge
  have hd := mul_le_mul_of_nonneg_right g.hge g.Upos.le
  exact ⟨by omega,by linarith, .inr (.inl hx)⟩

theorem repeat_small : t.WindowI (4*g.f) := by
  intro y hy
  have := g.w_le_f
  have := g.f_le_b
  have := g.wpos
  unfold Near at hy
  exact t.low_zone (by omega) (g.before_low (by omega) (by omega))

#print axioms toFullBox
end DisjointBasis.Explicit.Table
