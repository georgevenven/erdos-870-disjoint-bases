import Disjoint.Source

/-!
The abstract in the 1988 paper uses a maximum. Its Theorems 4 and 5 use
the word maximal. The lower bound holds for every inclusion-maximal family.
-/
namespace DisjointBasis.Source
open Finset
noncomputable section

def MaximalFamily (A : Set ℕ) (h n : ℕ) (F : Finset (Multiset ℕ)) : Prop :=
  Family A h n F ∧ ∀ G : Finset (Multiset ℕ), F ⊆ G → Family A h n G → G = F

variable {A : Set ℕ} {h n : ℕ} {F : Finset (Multiset ℕ)}

theorem exists_maximal (hh : 0 < h) (A : Set ℕ) (n : ℕ) :
    ∃ F, MaximalFamily A h n F ∧ F.card = f A h n := by
  obtain ⟨G,hg,hc⟩ := attained hh A n
  refine ⟨G,⟨hg,?_⟩,hc⟩
  intro H hgh hh'
  exact (eq_of_subset_of_card_le hgh ((le_max hh hh').trans hc.ge)).symm

theorem maximal_hits (hh : 0 < h) (hm : MaximalFamily A h n F)
    {u : Multiset ℕ} (hu : Represents A h n u) :
    ∃ x ∈ u, x ∈ F.biUnion Multiset.toFinset := by
  by_contra hmiss
  have hnot : u ∉ F := by
    intro hf
    have hp := hu.1
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero
      (Multiset.card_pos.mp (show 0 < u.card by omega))
    exact hmiss ⟨x,hx,mem_biUnion.mpr ⟨u,hf,Multiset.mem_toFinset.mpr hx⟩⟩
  have hd : ∀ v ∈ F, Disjoint u.toFinset v.toFinset := by
    intro v hv
    exact disjoint_left.mpr (fun {x} hx hx' =>
      hmiss ⟨x,Multiset.mem_toFinset.mp hx,mem_biUnion.mpr ⟨v,hv,hx'⟩⟩)
  have he : Family A h n (insert u F) := by
    constructor
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hu
      · exact hm.1.1 v hv
    · intro v hv w hw hne
      rcases mem_insert.mp hv with rfl | hv' <;> rcases mem_insert.mp hw with rfl | hw'
      · exact (hne rfl).elim
      · exact hd _ hw'
      · exact (hd _ hv').symm
      · exact hm.1.2 hv' hw' hne
  have hi := hm.2 _ (subset_insert _ _) he
  exact hnot (hi ▸ mem_insert_self u F)

theorem maximal_card (hh : 0 < h) (hm : MaximalFamily A h n F) :
    f A h n ≤ F.card*h := by
  obtain ⟨G,hg,hc⟩ := attained hh A n
  rw [← hc]
  have he := hg.bound (F.biUnion Multiset.toFinset) (fun u h => maximal_hits hh hm (hg.1 u h))
  exact he.trans (card_biUnion_le_card_mul _ _ _ (fun v hv =>
    v.toFinset_card_le.trans_eq (hm.1.1 v hv).1))

theorem maximal_quantitative (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℕ, AsymptoticBasis A h ∧ (∀ D ⊆ A, ¬MinimalFor (fun B => AsymptoticBasis B h) D) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ F, MaximalFamily A h n F →
        c * (Real.log n / Real.log (Real.log n))^(h-1) ≤ (F.card:ℝ) := by
  obtain ⟨A,_,ha,_,⟨c,hc,N,hN⟩,_,_,_,hmin,_⟩ := erdos_nathanson h hh
  have hp : 0 < h := by omega
  have hp' : (0:ℝ) < h := by exact_mod_cast hp
  refine ⟨A,ha,hmin,c/h,by positivity,N,?_⟩
  intro n hn F hf
  rw [div_mul_eq_mul_div,div_le_iff₀ hp']
  exact (hN n hn).trans (by exact_mod_cast maximal_card hp hf)

#print axioms exists_maximal
#print axioms maximal_card
#print axioms maximal_quantitative
end
end DisjointBasis.Source
