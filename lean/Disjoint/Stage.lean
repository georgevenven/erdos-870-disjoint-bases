import Disjoint.Matching

/-!
A finite stage. Adjacent endpoints are a, b = a^60 and c = b^60. Integers in
[b,c) are served now. Incoming finite sets are subsets of the preceding layer.
Only membership on [b,b^55] needs to be protected from the other stages.
-/

namespace DisjointBasis
open Finset

def jump (a : ℕ) := a ^ 60
def floorAt (h a : ℕ) := a / (100*h)
def safeAt (h a : ℕ) := a / (300*h)
def Enough (A : Set ℕ) (h n T : ℕ) : Prop :=
  ∃ m, T ≤ 2^(h-1) * m ∧ Packing A h n m

abbrev Family := Finset (Finset ℕ)

def Valid (h a T : ℕ) (F : Family) : Prop :=
  F.card ≤ (jump a)^2 ∧
  ∀ S ∈ F, LargeControl T (h-1) (fun x => floorAt h a ≤ x ∧ x < jump a) S

def Includes (A : Set ℕ) (F : Family) : Prop := ∀ S ∈ F, ∀ x ∈ S, x ∈ A

structure Compatible (b : ℕ) (F : Family) (B A : Set ℕ) : Prop where
  includes : Includes A F
  subset : B ⊆ A
  protect : ∀ x ∈ A, b ≤ x → x ≤ b^55 → x ∈ B

def Protected (A : Set ℕ) (h b : ℕ) (S : Finset ℕ) : Prop :=
  ∃ y ≥ b, ∀ l : List ℕ, l.length ≤ h → l.sum = y → (∀ x ∈ l, x ∈ A) →
    ∃ x ∈ l, x ∈ S

def Clean (A : Set ℕ) (h n cutoff : ℕ) : Prop :=
  ∀ l : List ℕ, l.length ≤ h → l.sum = n → (∀ x ∈ l, x ∈ A) → ∀ x ∈ l, cutoff ≤ x

def InLayer (h b : ℕ) (B : Set ℕ) (x : ℕ) : Prop :=
  x ∈ B ∧ floorAt h b ≤ x ∧ x < jump b

/-- Arithmetic conditions needed from a single new layer. -/
structure Layer (h a T w : ℕ) (F : Family) (B : Set ℕ) : Prop where
  bounds : ∀ x ∈ B, floorAt h (jump a) ≤ x ∧ x < jump (jump a)
  incoming : ∀ A, Compatible (jump a) F B A → ∀ S ∈ F, Protected A h (jump a) S
  handle : ∀ n, jump a ≤ n → n < jump (jump a) →
    FullBox (InLayer h (jump a) B) w h n ∨
    ∀ A, Compatible (jump a) F B A → Enough A h n T ∧ Clean A h n (safeAt h a)

/-- Requests made now, for protection in the next layer. -/
def Compels (F : Family) (h n cutoff : ℕ) : Prop :=
  ∀ D : Set ℕ, (∀ S ∈ F, Meets D S) →
    ∃ l, Represents {x | x ∈ D ∧ cutoff ≤ x} h n l

structure Stage (h a T T' : ℕ) (F G : Family) (B : Set ℕ) : Prop where
  bounds : ∀ x ∈ B, floorAt h (jump a) ≤ x ∧ x < jump (jump a)
  incoming : ∀ A, Compatible (jump a) F B A → ∀ S ∈ F, Protected A h (jump a) S
  valid : Valid h (jump a) T' G
  own : Includes B G
  handle : ∀ n, jump a ≤ n → n < jump (jump a) →
    ∀ A, Compatible (jump a) F B A → Enough A h n T ∧
      (Compels G h n (floorAt h (jump a)) ∨ Clean A h n (safeAt h a))

theorem FullBox.controls {zone : ℕ → Prop} {w h n T t : ℕ}
    (box : FullBox zone w h n) (hh : 2 ≤ h) (hw : width h T ≤ w)
    (ht : 0 < t) (htk : T = t^(h-1)) :
    Forces (LargeControl T (h-1) zone) ((4*T+1)^(t*(h-1)))
      (fun D => ∃ l, Represents {x | x ∈ D ∧ zone x} h n l) := by
  obtain ⟨l,hl,hs,hm⟩ := box
  cases l with
  | nil => simp at hl; omega
  | cons a bs =>
    rw [List.length_cons] at hl
    rw [List.sum_cons, Nat.add_comm] at hs
    have hk : bs.length = h-1 := by omega
    have ht' : 4*T ≤ 4*(h*(T+1)+1) := by
      have := Nat.le_mul_of_pos_left (T+1) (by omega : 0 < h)
      omega
    have hw' : 4*T*bs.length ≤ w := (Nat.mul_le_mul ht' (by omega : bs.length ≤ h)).trans hw
    have ba := hm a (by simp)
    have h4 : 4*T ≤ w :=
      (Nat.le_mul_of_pos_right (4*T) (by omega : 0 < bs.length)).trans hw'
    rw [←hk] at htk ⊢
    have hf := force_box (a := a) (zone := zone) bs ht htk (hw'.trans ba.1)
      (fun u hu => ba.2 _ (by omega) (by omega))
      (fun b hb v hv => (hm b (List.mem_cons_of_mem _ hb)).2 _ (by omega) (by omega))
    apply hf.mono le_rfl
    rintro D ⟨q,hq,hz,he⟩
    exact ⟨q,hq.trans hl,he.trans hs,hz⟩

theorem Layer.toStage {h a T T' t w : ℕ} {F : Family} {B : Set ℕ}
    (layer : Layer h a T w F B) (hh : 2 ≤ h) (hw : width h T' ≤ w)
    (ht : 0 < t) (htk : T' = t^(h-1)) (hT : T ≤ T')
    (hn : (4*T'+1)^(t*(h-1)) ≤ jump (jump a)) :
    ∃ G : Family, Stage h a T T' F G B := by
  classical
  let b := jump a
  let c := jump b
  let Z := InLayer h b B
  have per : ∀ n, ∃ H : Family, H.card ≤ c ∧ (∀ S ∈ H, LargeControl T' (h-1) Z S) ∧
      (b ≤ n → n < c → ∀ A, Compatible b F B A → Enough A h n T ∧
        (Compels H h n (floorAt h b) ∨ Clean A h n (safeAt h a))) := by
    intro n
    by_cases hn' : b ≤ n ∧ n < c
    · rcases layer.handle n hn'.1 hn'.2 with hb | hb
      · obtain ⟨H,hc,hv,hD⟩ := hb.controls hh hw ht htk
        refine ⟨H,hc.trans hn,hv,?_⟩
        intro _ _ A hA
        have hp : Packing A h n T' := hb.pack (fun _ hx => hA.subset hx.1) hh hw
        refine ⟨⟨T',hT.trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)),hp⟩,
          Or.inl ?_⟩
        intro D hd
        obtain ⟨l,hl,hs,hm⟩ := hD D hd
        exact ⟨l,hl,hs,fun x hx => ⟨(hm x hx).1,(hm x hx).2.2.1⟩⟩
      · refine ⟨∅,by simp,by simp,?_⟩
        intro _ _ A hA
        exact ⟨(hb A hA).1, Or.inr (hb A hA).2⟩
    · exact ⟨∅,by simp,by simp,fun hl hu => (hn' ⟨hl,hu⟩).elim⟩
  choose H hH using per
  let G := (range c).biUnion H
  have hv : ∀ S ∈ G, LargeControl T' (h-1) Z S := by
    intro S hs
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hs
    exact (hH i).2.1 S hi
  refine ⟨G,layer.bounds,layer.incoming,⟨?_,?_⟩,?_,?_⟩
  · have hc := card_biUnion_le_card_mul (range c) H c (fun i _ => (hH i).1)
    rw [card_range, ←pow_two] at hc
    exact hc
  · exact fun S hs => ⟨(hv S hs).1,fun x hx => ((hv S hs).2 x hx).2⟩
  · exact fun S hs x hx => ((hv S hs).2 x hx).1
  · intro n hn1 hn2 A hA
    obtain ⟨hp,ho⟩ := (hH n).2.2 hn1 hn2 A hA
    refine ⟨hp,ho.imp_left ?_⟩
    intro help D hD
    exact help D (fun S hs => hD S (mem_biUnion.mpr ⟨n,mem_range.mpr hn2,hs⟩))

#print axioms FullBox.controls
#print axioms Layer.toStage
end DisjointBasis
