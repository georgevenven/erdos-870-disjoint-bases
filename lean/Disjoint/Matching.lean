import Disjoint.Box

/-!
A representation is a list of naturals with the indicated length and sum.
When testing the basis property, repeated summands are allowed. The lower bound
uses a family whose lists are internally repetition-free and are pairwise
disjoint even as sets of summands.
-/

namespace DisjointBasis
open Finset

def Represents (A : Set ℕ) (h n : ℕ) (l : List ℕ) : Prop :=
  l.length = h ∧ l.sum = n ∧ ∀ x ∈ l, x ∈ A

def Packing (A : Set ℕ) (h n m : ℕ) : Prop :=
  ∃ F : Finset (List ℕ), m ≤ F.card ∧
    (∀ l ∈ F, Represents A h n l ∧ l.Nodup) ∧
    ∀ l ∈ F, ∀ q ∈ F, ∀ x ∈ l, x ∈ q → l = q

theorem Packing.mono {A B : Set ℕ} {h n m k : ℕ}
    (p : Packing A h n m) (hs : A ⊆ B) (hk : k ≤ m) : Packing B h n k := by
  obtain ⟨F, hf, hv, hd⟩ := p
  refine ⟨F, hk.trans hf, ?_, hd⟩
  intro l hl
  obtain ⟨⟨he, hq, hm⟩, hu⟩ := hv l hl
  exact ⟨⟨he, hq, fun x hx => hs (hm x hx)⟩, hu⟩

theorem Packing.witness {A : Set ℕ} {h n m : ℕ}
    (p : Packing A h n m) (hm : 0 < m) : ∃ l, Represents A h n l := by
  obtain ⟨F, hf, hv, _⟩ := p
  obtain ⟨l, hl⟩ := card_pos.mp (lt_of_lt_of_le hm hf)
  exact ⟨l, (hv l hl).1⟩

/-- Packing by repeated avoidance of the union of all previous supports. -/
theorem pack_of_avoid {A : Set ℕ} {h n m : ℕ} (hh : 0 < h)
    (ha : ∀ S : Finset ℕ, S.card < m*h →
      ∃ l, Represents A h n l ∧ l.Nodup ∧ ∀ x ∈ l, x ∉ S) :
    Packing A h n m := by
  induction m with
  | zero => exact ⟨∅, Nat.zero_le _, by simp, by simp⟩
  | succ m ih =>
    have hp : m * h < (m+1) * h := by rw [Nat.succ_mul]; omega
    obtain ⟨F,hf,hv,hd⟩ := ih (fun S hS => ha S (hS.trans hp))
    by_cases hbig : m+1 ≤ F.card
    · exact ⟨F,hbig,hv,hd⟩
    have he : F.card = m := by omega
    have hc := card_biUnion_le_card_mul F List.toFinset h (fun l hl => by
      rw [List.toFinset_card_of_nodup (hv l hl).2, (hv l hl).1.1])
    rw [he] at hc
    obtain ⟨q, hq, hu, dis⟩ := ha _ (lt_of_le_of_lt hc hp)
    have sep : ∀ l ∈ F, ∀ x ∈ q, x ∉ l := by
      intro l hl x hx hx'
      exact dis x hx (mem_biUnion.mpr ⟨l, hl, List.mem_toFinset.mpr hx'⟩)
    have hnew : q ∉ F := by
      intro hc'
      have hqpos : 0 < q.length := hq.1.symm ▸ hh
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hqpos
      exact sep q hc' x hx hx
    refine ⟨insert q F, by rw [card_insert_of_notMem hnew, he], ?_, ?_⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact ⟨hq,hu⟩
      · exact hv l hl
    · intro l hl r hr x hx hx'
      rcases mem_insert.mp hl with rfl | hlf <;> rcases mem_insert.mp hr with rfl | hrf
      · rfl
      · exact (sep _ hrf x hx hx').elim
      · exact (sep _ hlf x hx' hx).elim
      · exact hd _ hlf _ hrf x hx hx'

/-- The symmetric integer window of radius w about a lies inside the zone. -/
def Window (zone : ℕ → Prop) (w a : ℕ) : Prop :=
  w ≤ a ∧ ∀ x, a ≤ x+w → x ≤ a+w → zone x

def FullBox (zone : ℕ → Prop) (w h n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length = h ∧ l.sum = n ∧ ∀ a ∈ l, Window zone w a

def width (h T : ℕ) : ℕ := 4 * (h * (T+1) + 1) * h

private theorem fresh_pair {S : Finset ℕ} {V a b : ℕ}
    (hV : 2*S.card + 1 < V) (ha : V ≤ a) :
    ∃ v < V, b+v ∉ S ∧ a-v ∉ S ∧ b+v ≠ a-v := by
  let L := S.image (fun x => x-b)
  let R := S.image (fun x => a-x)
  have hL : L.card ≤ S.card := card_image_le
  have hR : R.card ≤ S.card := card_image_le
  have hu := card_union_le L R
  have hi := card_insert_le ((a-b)/2) (L ∪ R)
  have he : (insert ((a-b)/2) (L ∪ R)).card < (range V).card := by
    rw [card_range]
    omega
  obtain ⟨v, hv, hb⟩ := exists_mem_notMem_of_card_lt_card he
  have hv' := mem_range.mp hv
  simp only [mem_insert, mem_union, not_or] at hb
  refine ⟨v, hv', ?_, ?_, by omega⟩
  · intro hm
    exact hb.2.1 (mem_image.mpr ⟨b+v, hm, by simp⟩)
  · intro hm
    exact hb.2.2 (mem_image.mpr ⟨a-v, hm, by omega⟩)

/-- Choose distinct points using only rightward offsets in the prefix.
    The last row compensates for the sum of the offsets. -/
private theorem fresh_rows {zone : ℕ → Prop} {V : ℕ} (bs : List ℕ) (a : ℕ)
    (S : Finset ℕ) (hn : bs ≠ []) (hV : 2*(S.card+bs.length)+1 < V)
    (ha : V*bs.length ≤ a)
    (hza : ∀ u ≤ V*bs.length, zone (a-u))
    (hz : ∀ b ∈ bs, ∀ v < V, zone (b+v)) :
    ∃ l : List ℕ, l.length = bs.length+1 ∧ l.sum = bs.sum+a ∧
      l.Nodup ∧ ∀ x ∈ l, zone x ∧ x ∉ S := by
  induction bs generalizing a S with
  | nil => contradiction
  | cons b bs ih =>
    simp only [List.length_cons, Nat.mul_succ] at ha hza hV
    obtain ⟨v, hv, h1, h2, hd⟩ := fresh_pair (b := b) (S := S) (V := V) (a := a)
      (by omega) (by omega)
    have hzb := hz b (by simp) v hv
    by_cases he : bs = []
    · subst bs
      refine ⟨[b+v,a-v], rfl, by simp; omega, by simpa using hd, ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hzb,h1⟩
      · exact ⟨hza v (by omega),h2⟩
    have hs := card_insert_le (b+v) S
    have hz' : ∀ u ≤ V*bs.length, zone (a-v-u) := by
      intro u hu
      rw [Nat.sub_sub]
      exact hza _ (by omega)
    obtain ⟨l, hl, hsum, hn', hm⟩ := ih (a-v) (insert (b+v) S) he (by omega)
      (by omega) hz' (fun c hc => hz c (List.mem_cons_of_mem _ hc))
    refine ⟨(b+v)::l, by simp [hl], by simp only [List.sum_cons]; omega,
      List.nodup_cons.mpr ⟨?_,hn'⟩, ?_⟩
    · intro hx
      exact (hm _ hx).2 (mem_insert_self _ _)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hzb,h1⟩
      · exact ⟨(hm x hx).1, fun hs' => (hm x hx).2 (mem_insert_of_mem hs')⟩

theorem FullBox.pack {A : Set ℕ} {zone : ℕ → Prop} {w h n T : ℕ}
    (box : FullBox zone w h n) (hz : ∀ x, zone x → x ∈ A)
    (hh : 2 ≤ h) (hw : width h T ≤ w) : Packing A h n T := by
  obtain ⟨l,hl,hs,hm⟩ := box
  cases l with
  | nil => simp at hl; omega
  | cons a bs =>
    rw [List.length_cons] at hl
    rw [List.sum_cons, Nat.add_comm] at hs
    have ha := hm a (by simp)
    let V := 4*(h*(T+1)+1)
    have hV : V*h ≤ w := hw
    have hw' := le_trans (Nat.mul_le_mul_left V (by omega : bs.length ≤ h)) hV
    apply pack_of_avoid (by omega)
    intro S hS
    have hbs : bs ≠ [] := by intro e; simp [e] at hl; omega
    have hv : 2*(S.card+bs.length)+1 < V := by
      dsimp [V]
      rw [Nat.mul_succ h T, Nat.mul_comm h T]
      omega
    obtain ⟨q,hq,he,hu,hd⟩ := fresh_rows bs a S hbs hv (le_trans hw' ha.1)
      (fun u hu => ha.2 (a-u) (by omega) (by omega))
      (fun b hb v hv => (hm b (List.mem_cons_of_mem _ hb)).2 (b+v) (by
        have := Nat.le_mul_of_pos_right V (show 0 < h by omega)
        omega) (by
        have := Nat.le_mul_of_pos_right V (show 0 < h by omega)
        omega))
    exact ⟨q,⟨hq.trans hl, he.trans hs, fun x hx => hz x (hd x hx).1⟩,hu,
      fun x hx => (hd x hx).2⟩

#print axioms FullBox.pack
end DisjointBasis
