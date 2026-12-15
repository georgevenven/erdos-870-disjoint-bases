import Disjoint.Parameters

/-!
Statement in the unordered convention of Erdős and Nathanson (1988), pp. 1,
5–6 and 8. Multisets allow repetitions. Disjointness is imposed on supports.
The maximum is taken over actual finite families, is bounded and is attained.
-/
namespace DisjointBasis.Source
open Finset
noncomputable section

def Represents (A : Set ℕ) (h n : ℕ) (u : Multiset ℕ) : Prop :=
  u.card = h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ A

def Family (A : Set ℕ) (h n : ℕ) (F : Finset (Multiset ℕ)) : Prop :=
  (∀ u ∈ F, Represents A h n u) ∧
  (F : Set (Multiset ℕ)).PairwiseDisjoint Multiset.toFinset

def sizes (A : Set ℕ) (h n : ℕ) : Set ℕ :=
  {m | ∃ F : Finset (Multiset ℕ), Family A h n F ∧ F.card = m}

/-- Maximum number of disjoint representations, including those with repeated entries. -/
def f (A : Set ℕ) (h n : ℕ) : ℕ := sSup (sizes A h n)

def AsymptoticBasis (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, Represents A h n u

def AtMostBasis (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, ∃ j, 1 ≤ j ∧ j ≤ h ∧ ∃ u : Multiset ℕ, Represents A j n u

def MinimalFor (P : Set ℕ → Prop) (D : Set ℕ) : Prop :=
  P D ∧ ∀ E : Set ℕ, E ⊂ D → ¬ P E

variable {A : Set ℕ} {h n m : ℕ} {F : Finset (Multiset ℕ)}

theorem from_list {l : List ℕ} (hl : DisjointBasis.Represents A h n l) :
    Represents A h n l :=
  ⟨(Multiset.coe_card _).trans hl.1,(Multiset.sum_coe _).trans hl.2.1,
    fun x hx => hl.2.2 x (Multiset.mem_coe.mp hx)⟩

theorem to_list {u : Multiset ℕ} (hu : Represents A h n u) :
    DisjointBasis.Represents A h n u.toList := by
  refine ⟨u.length_toList.trans hu.1,?_,fun x hx => hu.2.2 x (Multiset.mem_toList.mp hx)⟩
  rw [←Multiset.sum_coe,Multiset.coe_toList,hu.2.1]

theorem exact_iff : AsymptoticBasis A h ↔ Basis A h h := by
  constructor
  · rintro ⟨N,hh⟩
    refine ⟨N,?_⟩
    intro x hx
    obtain ⟨u,hu⟩ := hh _ hx
    obtain ⟨he,hs,hm⟩ := to_list hu
    exact ⟨u.toList,he.ge,he.le,hs,hm⟩
  · rintro ⟨N,hh⟩
    refine ⟨N,?_⟩
    intro x hx
    obtain ⟨l,hl,hu,hs,hm⟩ := hh _ hx
    exact ⟨l,from_list ⟨hu.antisymm hl,hs,hm⟩⟩

theorem atMost_iff : AtMostBasis A h ↔ Basis A 1 h := by
  constructor
  · rintro ⟨N,hh⟩
    refine ⟨N,?_⟩
    intro x hx
    obtain ⟨j,h1,h2,u,hu⟩ := hh _ hx
    obtain ⟨he,hs,hm⟩ := to_list hu
    exact ⟨u.toList,by omega,by omega,hs,hm⟩
  · rintro ⟨N,hh⟩
    refine ⟨N,?_⟩
    intro x hx
    obtain ⟨l,hl,hu,hs,hm⟩ := hh _ hx
    exact ⟨l.length,hl,hu,l,from_list ⟨rfl,hs,hm⟩⟩

theorem Family.bound (hf : Family A h n F) (S : Finset ℕ)
    (hit : ∀ u ∈ F, ∃ x ∈ u, x ∈ S) : F.card ≤ S.card := by
  classical
  have pick : ∀ u, ∃ x, u ∈ F → x ∈ u ∧ x ∈ S := by
    intro u
    by_cases hu : u ∈ F
    · obtain ⟨x,hx,hx'⟩ := hit u hu
      exact ⟨x,fun _ => ⟨hx,hx'⟩⟩
    · exact ⟨0,fun h => (hu h).elim⟩
  choose p hp using pick
  apply card_le_card_of_injOn p (fun u hu => (hp u hu).2)
  intro u hu v hv he
  by_contra hne
  have hdis : Disjoint u.toFinset v.toFinset := hf.2 hu hv hne
  exact disjoint_left.mp hdis (Multiset.mem_toFinset.mpr (hp u hu).1)
    (Multiset.mem_toFinset.mpr (he.symm ▸ (hp v hv).1))

theorem bounded_sizes (hh : 0 < h) (A : Set ℕ) (n : ℕ) : BddAbove (sizes A h n) := by
  refine ⟨n+1,?_⟩
  rintro m ⟨F,hf,rfl⟩
  rw [←card_range (n+1)]
  apply hf.bound
  intro u hu
  obtain ⟨he,hs,_⟩ := hf.1 u hu
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero
    (Multiset.card_pos.mp (show 0 < u.card by omega))
  have := Multiset.le_sum_of_mem hx
  exact ⟨x,hx,mem_range.mpr (by omega)⟩

theorem attained (hh : 0 < h) (A : Set ℕ) (n : ℕ) :
    ∃ F : Finset (Multiset ℕ), Family A h n F ∧ F.card = f A h n := by
  have h0 : 0 ∈ sizes A h n :=
    ⟨∅,⟨by simp,by intro u hu; exact (notMem_empty _ hu).elim⟩,rfl⟩
  exact Nat.sSup_mem ⟨0,h0⟩ (bounded_sizes hh A n)

theorem le_max (hh : 0 < h) (hf : Family A h n F) : F.card ≤ f A h n :=
  le_csSup (bounded_sizes hh A n) ⟨F,hf,rfl⟩

theorem unordered (hh : 0 < h) (p : Packing A h n m) :
    ∃ F : Finset (Multiset ℕ), m ≤ F.card ∧ Family A h n F ∧ ∀ u ∈ F, u.Nodup := by
  obtain ⟨L,hL,hv,hd⟩ := p
  let toM := fun l : List ℕ => (l : Multiset ℕ)
  have inj : Set.InjOn toM (L : Set (List ℕ)) := by
    intro l hl q hq he
    have hpos := (hv l hl).1.1
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < l.length by omega)
    have hx' : x ∈ toM q := he ▸ (Multiset.mem_coe.mpr hx : x ∈ toM l)
    exact hd l hl q hq x hx (Multiset.mem_coe.mp hx')
  refine ⟨L.image toM,by rw [card_image_iff.mpr inj]; exact hL,⟨?_,?_⟩,?_⟩
  · intro u hu
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
    exact from_list (hv l hl).1
  · intro u hu v hv' hne
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv'
    apply disjoint_left.mpr
    intro x hx hx'
    exact hne (congrArg toM (hd l hl q hq x (Multiset.mem_coe.mp (Multiset.mem_toFinset.mp hx))
      (Multiset.mem_coe.mp (Multiset.mem_toFinset.mp hx'))))
  · intro u hu
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
    exact Multiset.coe_nodup.mpr (hv l hl).2

theorem packing_le_f (hh : 0 < h) (p : Packing A h n m) : m ≤ f A h n := by
  obtain ⟨_,hm,hf,_⟩ := unordered hh p
  exact hm.trans (le_max hh hf)

theorem transfer {P : Set ℕ → Prop} {lo : ℕ} (hl : 0 < lo) (s : Stable A lo h)
    (e : ∀ D, P D ↔ Basis D lo h) :
    (∀ D ⊆ A, P D → ∀ E : Set ℕ, E.Finite → P (D \ E)) ∧
      (∀ D ⊆ A, ¬MinimalFor P D) := by
  constructor
  · exact fun D hd hb E he => (e _).mpr (s D hd ((e D).mp hb) E he)
  · rintro D hd ⟨hb,hmin⟩
    exact s.no_minimal hl D hd ⟨(e D).mp hb,fun E hE he => hmin E hE ((e E).mpr he)⟩

/-- One positive set for each order. Quantifiers for all large integers,
    all constants, all subbases and all finite deletions are external to the
    construction. The symbol f is the attained maximum defined above. -/
theorem erdos_nathanson (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℕ, (∀ x ∈ A, 0 < x) ∧ AsymptoticBasis A h ∧ AtMostBasis A h ∧
      (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
        c * (Real.log n / Real.log (Real.log n))^(h-1) ≤ (f A h n : ℝ)) ∧
      (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, C * Real.log n ≤ (f A h n : ℝ)) ∧
      (∀ D ⊆ A, AsymptoticBasis D h → ∀ E : Set ℕ, E.Finite → AsymptoticBasis (D \ E) h) ∧
      (∀ D ⊆ A, AtMostBasis D h → ∀ E : Set ℕ, E.Finite → AtMostBasis (D \ E) h) ∧
      (∀ D ⊆ A, ¬MinimalFor (fun B => AsymptoticBasis B h) D) ∧
      (∀ D ⊆ A, ¬MinimalFor (fun B => AtMostBasis B h) D) := by
  obtain ⟨A,ha⟩ := assemble hh (Explicit.supply h hh)
  have hp : 0 < h := by omega
  have ex := transfer (P := fun B => AsymptoticBasis B h) hp ha.exact_deletion (fun _ => exact_iff)
  have sh := transfer (P := fun B => AtMostBasis B h) (by decide : 0 < 1) ha.short_deletion
    (fun _ => atMost_iff)
  refine ⟨A,ha.positive,exact_iff.mpr ha.exact_basis,atMost_iff.mpr ha.short_basis,
    ?_,?_,ex.1,sh.1,ex.2,sh.2⟩
  · obtain ⟨c,hc,N,hN⟩ := ha.count
    refine ⟨c,hc,N,?_⟩
    intro n hn
    obtain ⟨m,hm,pack⟩ := hN n hn
    exact hm.trans (by exact_mod_cast packing_le_f hp pack)
  · intro C hC
    obtain ⟨N,hN⟩ := ha.all_constants C hC
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨m,hm,pack⟩ := hN n hn
    exact hm.trans (by exact_mod_cast packing_le_f hp pack)

#print axioms attained
#print axioms erdos_nathanson
end
end DisjointBasis.Source
