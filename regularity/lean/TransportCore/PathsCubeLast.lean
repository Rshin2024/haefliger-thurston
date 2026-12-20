import TransportCore.PathsCubeCorner

/-! A product with one last axis and its corner tests. -/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Refinement Refinement.Tuples
open Finsupp (single)
open scoped Classical

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {n M : ℕ}
  {g : List ℕ} {c : Cell n}

def Cell.put : {n : ℕ} → Cell n → Cell 1 → Cell (n+1)
  | 0,.unit,t => t
  | _+1,.point i c,t => .point i (c.put t)
  | _+1,.edge i c,t => .edge i (c.put t)

def tile : {n : ℕ} → Cell n → Grid 1 A →+ Grid (n+1) A
  | 0,.unit => AddMonoidHom.id _
  | _+1,.point i c => (H i).comp (tile c)
  | _+1,.edge i c => (V i).comp (tile c)

lemma tile_single (c : Cell n) (t : Cell 1) (z : A) :
    tile c (single t z) = single (c.put t) z := by
  induction c with
  | unit => rfl
  | point i c ih => rw [tile,AddMonoidHom.comp_apply,ih,H_one];rfl
  | edge i c ih => rw [tile,AddMonoidHom.comp_apply,ih,V_one];rfl

lemma tile_vertex (c : Cell n) (i : ℕ) (z : A) :
    tile c (atVertex i z) = single (c.put (.point i .unit)) z := tile_single _ _ _

lemma tile_edge (c : Cell n) (i : ℕ) (z : A) :
    tile c (atEdge i z) = single (c.put (.edge i .unit)) z := tile_single _ _ _

lemma append_one (f : A →+ Grid 1 B) (c : Cell n) (z : A) :
    append false f n (single c z) = tile c (f z) := by
  induction c with
  | unit => rw [append_base];rfl
  | point i c ih => rw [← H_one,append_H,ih];rfl
  | edge i c ih => rw [← V_one,append_V,ih];rfl

lemma append_odd (f : A →+ Grid 1 B) (c : Cell n) (z : A) :
    append true f n (single c z) = sign _ c.dim (tile c (f z)) := by
  induction c with
  | unit => rw [append_base];rfl
  | point i c ih => rw [← H_one,append_H,ih,sign_natural];rfl
  | edge i c ih => rw [← V_one,append_V_neg,ih,sign_natural,dim_edge,sign_succ];rfl

lemma Cell.put_dim (c : Cell n) (t : Cell 1) : (c.put t).dim = c.dim + t.dim := by
  induction c with
  | unit => simp [put]
  | point i c ih => rw [put,dim_point,ih,dim_point]
  | edge i c ih => rw [put,dim_edge,ih,dim_edge];omega

lemma Cell.put_fits (e : c.fits M) {t : Cell 1} (u : t.fits M) : (c.put t).fits M := by
  induction c with
  | unit => exact u
  | point i c ih => exact ⟨e.1,ih e.2⟩
  | edge i c ih => exact ⟨e.1,ih e.2⟩

lemma Cell.put_uses {t : Cell 1} (e : (c.put t).uses g) :
    ∃ l i, g = l ++ [i] ∧ c.uses l ∧ t.uses [i] := by
  induction c generalizing g with
  | unit =>
    have b := Cell.uses.length e
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp b
    exact ⟨[],i,rfl,rfl,e⟩
  | point j c ih =>
    obtain ⟨g,rfl,u⟩ := e
    obtain ⟨l,i,rfl,v,w⟩ := ih u
    exact ⟨j::l,i,rfl,⟨_,rfl,v⟩,w⟩
  | edge j c ih =>
    obtain ⟨k,g,rfl,b,u⟩ := e
    obtain ⟨l,i,rfl,v,w⟩ := ih u
    exact ⟨k::l,i,rfl,⟨_,_,rfl,b,v⟩,w⟩

lemma Cell.put_old {t : Cell 1} (e : (c.put t).uses g) : c.uses g.dropLast := by
  obtain ⟨l,i,rfl,v,_⟩ := Cell.put_uses e
  simpa using v

lemma Cell.edge_end {i : ℕ} (e : (c.put (.edge i .unit)).uses g) :
    i ∈ ({g.getLastD 0,g.getLastD 0-1} : Finset ℕ) := by
  obtain ⟨l,j,rfl,_,w⟩ := Cell.put_uses e
  obtain ⟨j',l',a,t,_⟩ := w
  have k := (List.cons.inj a).1
  have b : (l++[j]).getLastD 0 = j := by simp
  rw [b,Finset.mem_insert,Finset.mem_singleton]
  omega

end FiniteOrderTools.Paths.Cube
