import Disjoint.Separation
import Disjoint.PackSpecial

/-!
Assign incoming sets to indices. The union of the integer zones meets the
abstract finite-stage interface. This argument works for any ambient set
which respects the protected interval.
-/

namespace DisjointBasis.Explicit
open Finset

structure AtScale (g : Grid) (a w : ℕ) : Prop where
  b : g.b = (jump a : ℤ)
  c : g.c = (jump (jump a) : ℤ)
  f : g.f = (floorAt (g.r+3) (jump a) : ℤ)
  old : g.old = (floorAt (g.r+3) a : ℤ)
  safe : g.safe = (safeAt (g.r+3) a : ℤ)
  radius : g.w = (w:ℤ)
  protectedRange : g.Y+g.W ≤ ((jump a)^55 : ℤ)

noncomputable def rank (F : Family) (S : Finset ℕ) : ℤ :=
  if h : S ∈ F then ((F.equivFin ⟨S,h⟩).val : ℤ)+1 else 0

theorem rank_inj {F : Family} {S T : Finset ℕ} (hS : S ∈ F) (hT : T ∈ F)
    (he : rank F S = rank F T) : S = T := by
  rw [rank,dif_pos hS,rank,dif_pos hT] at he
  have h : F.equivFin ⟨S,hS⟩ = F.equivFin ⟨T,hT⟩ := Fin.ext (by omega)
  exact congrArg Subtype.val (F.equivFin.injective h)

namespace AtScale

variable {g : Grid} {a w T : ℕ} {F : Family} (sc : AtScale g a w)

noncomputable def book (sc : AtScale g a w) (v : Valid (g.r+3) a T F) : Table g where
  active i := ∃ S ∈ F, rank F S = i
  cell i s := ∃ S ∈ F, rank F S = i ∧ ∃ x ∈ S, (x:ℤ) = s
  idx := by
    rintro i ⟨S,hS,rfl⟩
    have h := (F.equivFin ⟨S,hS⟩).isLt
    have hh : (F.card:ℤ) ≤ g.b*g.b := by
      rw [sc.b,←pow_two]
      exact_mod_cast v.1
    rw [rank,dif_pos hS]
    omega
  val := by
    rintro i _ s ⟨S,hS,_,x,hx,rfl⟩
    have := (v.2 S hS).2 x hx
    rw [sc.old,sc.b]
    omega

theorem analyze_nat (sc : AtScale g a w) {t : Table g} {A : Set ℕ}
    (hc : Compatible (jump a) F t.terms A) {i : ℤ} {n : ℕ} (hi : t.active i)
    (hn : Near n (g.target i) g.narrow)
    (l : List ℕ) (hl : l.length ≤ g.r+3) (hs : l.sum = n) (hm : ∀ x ∈ l, x ∈ A) :
    (∀ x ∈ l, safeAt (g.r+3) a ≤ x) ∧ ((n:ℤ) = g.target i → ∃ x ∈ l, t.cell i x) := by
  have hn' := t.exceptional_bound (show t.Exceptional n from ⟨i,hi,hn⟩)
  have lim : (n:ℤ) ≤ ((jump a)^55:ℤ) := hn'.2.trans sc.protectedRange
  have hr : ∀ x ∈ l.map (Nat.cast : ℕ → ℤ), t.Allowed x ∧ 0 ≤ x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hy' : y ≤ n := (List.le_sum_of_mem hy).trans_eq hs
    refine ⟨?_,Int.natCast_nonneg _⟩
    by_cases he : jump a ≤ y
    · have hu : (y:ℤ) ≤ ((jump a)^55:ℤ) :=
        (show (y:ℤ) ≤ n by exact_mod_cast hy').trans lim
      exact (hc.protect y (hm y hy) he (by exact_mod_cast hu)).2.2
    · exact t.past (Int.natCast_nonneg y) (by rw [sc.b]; omega)
  obtain ⟨clean,hit⟩ := t.analyze_short hi hn (by simpa using hl :
    (l.map (Nat.cast : ℕ → ℤ)).length ≤ g.r+3) (by rw [←Nat.cast_list_sum,hs]) hr
  constructor
  · intro x hx
    have hx' := clean x (List.mem_map.mpr ⟨x,hx,rfl⟩)
    rw [sc.safe] at hx'
    exact_mod_cast hx'
  · intro he
    obtain ⟨x,hx,hc'⟩ := hit he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨y,hy,hc'⟩

theorem protects (sc : AtScale g a w) (v : Valid (g.r+3) a T F) {A : Set ℕ}
    (hc : Compatible (jump a) F (sc.book v).terms A) :
    ∀ S ∈ F, Protected A (g.r+3) (jump a) S := by
  intro S hS
  let t := sc.book v
  let i := rank F S
  have hi : t.active i := ⟨S,hS,rfl⟩
  have he := g.target_bounds (t.idx i hi).1 (t.idx i hi).2
  have hb : (jump a : ℤ) ≤ g.target i := by
    rw [← sc.b]
    have := g.small
    have := g.y_lower
    have := g.bpos
    omega
  let n := (g.target i).toNat
  have hn : (n:ℤ) = g.target i := Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans hb)
  have hnear : Near n (g.target i) g.narrow := hn.symm ▸ Near.self (g.wpos.le.trans g.w_le_narrow)
  refine ⟨n,by omega,?_⟩
  intro l hl hs hm
  obtain ⟨x,hx,hcell⟩ := (sc.analyze_nat hc hi hnear l hl hs hm).2 hn
  obtain ⟨S',hS',hi',y,hy,he'⟩ := hcell
  have eq := rank_inj hS' hS hi'
  have hy' : y = x := by omega
  exact ⟨x,hx,by rwa [←eq,←hy']⟩

theorem enough (sc : AtScale g a w) (v : Valid (g.r+3) a T F) (hT : T ≤ jump a)
    {A : Set ℕ} (hc : Compatible (jump a) F (sc.book v).terms A) {n : ℕ}
    (hn : (sc.book v).Exceptional n) : Enough A (g.r+3) n T := by
  let t := sc.book v
  have hnear := t.exceptional_bound hn
  have hb : g.Broad n := by
    have := g.Wpos
    unfold Grid.Broad Near
    unfold Near at hnear
    omega
  by_cases he : t.Center n
  · obtain ⟨i,hi,hn'⟩ := he
    obtain ⟨S,hS,hidx⟩ := hi
    have hs : ∀ x ∈ S, t.cell i x ∧ x ∈ A := fun x hx =>
      ⟨⟨S,hS,hidx,x,hx,rfl⟩,hc.includes S hS x hx⟩
    have hi' : t.active i := ⟨S,hS,hidx⟩
    exact ⟨S.card,(v.2 S hS).1,t.pack_center hc.subset hb hi' hn' S hs⟩
  · exact ⟨T,Nat.le_mul_of_pos_left _ (pow_pos (by decide) _),
      t.pack_seeds hc.subset hb he T (by rw [sc.b]; exact_mod_cast hT)⟩

theorem layer (sc : AtScale g a w) (v : Valid (g.r+3) a T F) (hT : T ≤ jump a) :
    Layer (g.r+3) a T w F (sc.book v).terms := by
  refine ⟨?_,fun A hc => sc.protects v hc,?_⟩
  · intro x hx
    have h1 := hx.1
    have h2 := hx.2.1
    rw [sc.f] at h1
    rw [sc.c] at h2
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  · intro n hl hu
    let t := sc.book v
    by_cases he : t.Exceptional n
    · right
      intro A hc
      refine ⟨sc.enough v hT hc he,?_⟩
      obtain ⟨i,hi,hn⟩ := he
      exact fun l h1 h2 h3 => (sc.analyze_nat hc hi hn l h1 h2 h3).1
    · left
      have hn1 : g.b ≤ (n:ℤ) := by rw [sc.b]; exact_mod_cast hl
      have hn2 : (n:ℤ) < g.c := by rw [sc.c]; exact_mod_cast hu
      exact t.toFullBox sc.radius.symm sc.f.symm sc.c.symm (t.ordinary hn1 hn2 he)

#print axioms layer
end AtScale
end DisjointBasis.Explicit
