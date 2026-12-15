import Disjoint.Middle

/-! Convert the explicit tuples, indexed by the earlier set or by distinct
isolated seeds, to a packing of lists of naturals. -/

namespace DisjointBasis.Explicit
open Finset

namespace Grid
def ntuple (g : Grid) (n : ℕ) (s : ℤ) := (g.tuple n s).map Int.toNat
end Grid

namespace Table
variable {g : Grid} (t : Table g)

theorem zone_nat {x : ℤ} (hx : t.Zone x) : 0 ≤ x ∧ x.toNat ∈ t.terms := by
  have he := g.fpos.le.trans hx.1
  exact ⟨he,by change t.Zone (x.toNat:ℤ); rwa [Int.toNat_of_nonneg he]⟩

theorem tuple_mem {A : Set ℕ} (hA : t.terms ⊆ A) {n s : ℤ} (hn : g.Broad n)
    (hs : t.Special n s) (hin : s.toNat ∈ A) :
    ∀ x ∈ g.tuple n s, 0 ≤ x ∧ x.toNat ∈ A := by
  have hv := t.special_positive hs
  have from_zone : ∀ y, t.Zone y → 0 ≤ y ∧ y.toNat ∈ A :=
    fun y hy => ⟨(t.zone_nat hy).1,hA (t.zone_nat hy).2⟩
  intro x hx
  simp only [Grid.tuple,List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | h
  · exact ⟨hv.1,hin⟩
  · exact from_zone _ (t.left_zone (g.front_ok hv.1 hv.2))
  · exact from_zone _ (t.right_zone (t.back_ok hn hs))
  · exact from_zone _ (t.pad_zone (g.pads_ok hv.1 hv.2 h))

theorem tuple_cast {n : ℕ} {s : ℤ} (hn : g.Broad n) (hs : t.Special n s) :
    (g.ntuple n s).map (Nat.cast : ℕ → ℤ) = g.tuple n s := by
  rw [Grid.ntuple,List.map_map]
  apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
  intro x hx
  exact Int.toNat_of_nonneg (t.tuple_mem (A := Set.univ) (fun _ _ => trivial)
    hn hs trivial x hx).1

theorem ntuple_info {A : Set ℕ} (hA : t.terms ⊆ A) {n : ℕ} {s : ℤ} (hn : g.Broad n)
    (hs : t.Special n s) (hin : s.toNat ∈ A) :
    Represents A (g.r+3) n (g.ntuple n s) ∧ (g.ntuple n s).Nodup := by
  have hc := t.tuple_cast hn hs
  refine ⟨⟨by simp [Grid.ntuple,Grid.tuple_length],?_,?_⟩,?_⟩
  · have hsum : ((g.ntuple n s).sum:ℤ) = n := by
      rw [Nat.cast_list_sum,hc,Grid.tuple_sum]
    omega
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (t.tuple_mem hA hn hs hin y hy).2
  · apply List.Nodup.of_map (Nat.cast : ℕ → ℤ)
    rw [hc]
    exact t.tuple_nodup hn hs

theorem pack_special {A : Set ℕ} (hA : t.terms ⊆ A) {n : ℕ} (hn : g.Broad n)
    (S : Finset ℤ) (hs : ∀ s ∈ S, t.Special n s ∧ s.toNat ∈ A) :
    Packing A (g.r+3) n S.card := by
  have inj : ∀ s ∈ S, ∀ u ∈ S, ∀ x ∈ g.ntuple n s, x ∈ g.ntuple n u → s = u := by
    intro s h1 u h2 x hx hx'
    apply t.tuple_disjoint (x := (x:ℤ)) hn (hs s h1).1 (hs u h2).1
    · rw [←t.tuple_cast hn (hs s h1).1]
      exact List.mem_map.mpr ⟨x,hx,rfl⟩
    · rw [←t.tuple_cast hn (hs u h2).1]
      exact List.mem_map.mpr ⟨x,hx',rfl⟩
  refine ⟨S.image (g.ntuple n),?_,?_,?_⟩
  · apply le_of_eq
    symm
    apply card_image_iff.mpr
    intro s h1 u h2 he
    have hmem : s.toNat ∈ g.ntuple n s := List.mem_map.mpr ⟨s,by simp [Grid.tuple],rfl⟩
    exact inj s h1 u h2 _ hmem (he ▸ hmem)
  · intro l hl
    obtain ⟨s,h,rfl⟩ := mem_image.mp hl
    exact t.ntuple_info hA hn (hs s h).1 (hs s h).2
  · intro l hl q hq x hx hx'
    obtain ⟨s,h1,rfl⟩ := mem_image.mp hl
    obtain ⟨u,h2,rfl⟩ := mem_image.mp hq
    rw [inj s h1 u h2 x hx hx']

theorem pack_center {A : Set ℕ} (hA : t.terms ⊆ A) {n : ℕ} (hn : g.Broad n)
    {i : ℤ} (hi : t.active i) (he : (n:ℤ) = g.target i)
    (S : Finset ℕ) (hs : ∀ s ∈ S, t.cell i s ∧ s ∈ A) :
    Packing A (g.r+3) n S.card := by
  let E := S.image (Nat.cast : ℕ → ℤ)
  have hc : E.card = S.card :=
    card_image_of_injective _ (by intro x y h; omega : Function.Injective (Nat.cast : ℕ → ℤ))
  rw [←hc]
  apply t.pack_special hA hn
  intro s hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  exact ⟨.inl ⟨i,hi,he,(hs x hx).1⟩,by simpa using (hs x hx).2⟩

theorem pack_seeds {A : Set ℕ} (hA : t.terms ⊆ A) {n : ℕ} (hn : g.Broad n)
    (he : ¬ t.Center n) (m : ℕ) (hm : (m:ℤ) ≤ g.b) :
    Packing A (g.r+3) n m := by
  let f := fun j : ℕ => g.seed ((j:ℤ)+1)
  have hinj : Function.Injective f := by
    intro a b h
    unfold f Grid.seed at h
    have hc := mul_right_cancel₀ g.Wpos.ne' (add_left_cancel h)
    omega
  let S := (range m).image f
  have hc : S.card = m := (card_image_of_injective _ hinj).trans (card_range m)
  rw [←hc]
  apply t.pack_special hA hn
  intro s hs
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  have hj' := mem_range.mp hj
  have hi : g.Isolated (f j) := ⟨(j:ℤ)+1,by omega,by omega,rfl⟩
  exact ⟨.inr ⟨hi,he⟩,hA (t.zone_nat (t.seed_zone (.inr hi))).2⟩

#print axioms pack_center
#print axioms pack_seeds
end Table
end DisjointBasis.Explicit
