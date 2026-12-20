import PathsPosBar

/-!
# From exact finite windows to the actual product of stage slices

The coefficient at each stage is taken from the first truncation
that already agrees there. Only finite sums appear in its boundary.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Refinement.Tuples Pos
open Finsupp (single singleAddHom)
open scoped Classical

variable {I K M A : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N R c : ℕ} {keep : I → Prop} {lev : I → ℕ}
  {allowedPath : List I → Prop} {i j n r : ℕ} {p : Key I K}

def slices (lev : I → ℕ) (v : ℕ → I →₀ M) (k : ℕ) :=
  band lev k 0 (v (k+1))

lemma slices_congr {v : ℕ → I →₀ M} (h : Window lev v) {j m : ℕ} (e : j < m) :
    slices lev v j = band lev j 0 (v m) := by
  ext i
  rw [slices,band_zero_iff,band_zero_iff]
  split
  · rename_i b;exact h _ _ e i (by omega)
  rfl

def restrict (lev : I → ℕ) (s : Finset ℕ) : (I →₀ M) →+ I →₀ M :=
  Finsupp.filterAddHom fun i => lev i ∈ s

lemma restrict_single (lev : I → ℕ) (s : Finset ℕ) (i : I) (z : M) :
    restrict lev s (single i z) = if lev i ∈ s then single i z else 0 := by
  by_cases h : lev i ∈ s
  · rw [ite_eq_left h];exact Finsupp.filter_single_of_pos _ h
  rw [ite_eq_right h];exact Finsupp.filter_single_of_neg _ h

lemma restrict_sum (lev : I → ℕ) (s : Finset ℕ) (v : I →₀ M) :
    ∑ j ∈ s, band lev j 0 v = restrict lev s v := by
  ext i
  rw [Finsupp.finsetSum_apply]
  simp only [band_zero_iff,Finset.sum_ite_eq']
  change _ = Finsupp.filter _ v i
  rw [Finsupp.filter_apply]

lemma band_same {u v : I →₀ M} (e : ∀ i, lev i = j → u i = v i) :
    band lev j 0 u = band lev j 0 v := by
  ext i
  rw [band_zero_iff,band_zero_iff]
  split
  · exact e _ (by symm;assumption)
  rfl

namespace Price
variable (P : Price E W N R) (a : P.Atomic) (g : Domain lev allowedPath c)

lemma jump_local {u : Chain I K M} (e : u ∈ held M (allowed keep allowedPath)) (k : ℕ) :
    (P.stage keep a g).jump k (restrict (source lev) (Pos.window c k) u) =
      (P.stage keep a g).jump k u := by
  let s := P.stage keep a g
  refine each_eq (v:=u) ((s.jump k).comp (restrict (source lev) (Pos.window c k)))
    (s.jump k) ?_
  intro p hp
  rw [AddMonoidHom.comp_apply,restrict_single]
  split
  · rfl
  rename_i b
  rw [map_zero]
  change 0 = band _ k 0 (E.boundary W keep (single p (u p)))
  ext q
  rw [Finsupp.zero_apply,band_zero_iff]
  split
  · rename_i h
    by_contra ne
    have t := (g.boundary (e _ hp) (Finsupp.mem_support_iff.mpr (Ne.symm ne))).1
    apply b
    rw [in_window,h]
    exact t.symm
  rfl

lemma raw_path {u : ℕ → Chain I K M} {z : Chain I K M}
    (f : Filling (source lev) (W.totalGrade E.wt n) (E.boundary W keep) u z)
    (e : ∀ m, u m ∈ held M (allowed keep allowedPath)) (k : ℕ) :
    (P.stage keep a g).raw (slices (source lev) u) k = band (source lev) k 0 z := by
  let s := P.stage keep a g
  let m := k+c+1
  calc
    _ = ∑ j ∈ Pos.window c k, s.jump k (band (source lev) j 0 (u m)) := by
      rw [Stage.raw_eval]
      refine Finset.sum_congr rfl fun j hj => ?_
      have b := (Pos.in_window.mp hj).2
      rw [slices_congr f.stable (show j<m from Nat.lt_succ_of_le b)]
    _ = s.jump k (u m) := by
      rw [← map_sum,restrict_sum]
      exact P.jump_local a g (e m) k
    _ = _ := by
      apply band_same
      intro p t
      exact f.edge _ _ (by change source lev p < k+c+1;omega)

lemma stage_items {p : Key I K} {z : M} (b : E.wt p+r=n) (l : n≤N)
    (u : P.mark r z) (e : allowed keep allowedPath p) :
    P.barItem lev keep allowedPath (lev p.1) n (single p z) := by
  refine ⟨⟨p,z,r,u,b,rfl⟩,l,?_⟩
  intro q hq
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hq)]
  exact ⟨rfl,e⟩

lemma stage_terms {v : Chain I K M} {b : ℕ} (h : v ∈ held M (allowed keep allowedPath))
    (k : ℕ) (w : Terms (P.Token E.wt n) b (band (source lev) k 0 v)) (l : n≤N) :
    Terms (P.barItem lev keep allowedPath k n) b (band (source lev) k 0 v) := by
  apply on_support w
  rintro _ ⟨p,z,d,t,u,rfl⟩
  refine ⟨_,_,rfl,fun hp => ?_⟩
  obtain ⟨rfl,m⟩ := band_support (source lev) k v hp
  exact P.stage_items u l t (h p m)

theorem from_windows {u : ℕ → Chain I K M} {i : I} {z : M} {B : ℕ → ℕ} {d : ℕ}
    (f : Filling (source lev) (W.totalGrade E.wt (r+1)) (E.boundary W keep) u (root K i z))
    (e : ∀ m, u m ∈ held M (allowed keep allowedPath)) (l : r+1≤N)
    (b : ∀ k, Terms (P.Token E.wt (r+1)) (B k) (slices (source lev) u k))
    (t : Terms (P.mark r) d z) (hi : lev i=0) (h : allowed keep allowedPath (i,([] : List (K×I))))
    (hz : W.d z=0) :
    let S := P.stage keep a g
    ∃ y, S.Mixed (r+1) (S.reachCost r) (S.hitCost r d) (S.cost r d B) y ∧
      S.boundary y = Stage.seed (root K i z) ∧ Stage.erase y = slices (source lev) u := by
  let S := P.stage keep a g
  have a' : S.raw (slices (source lev) u) = Stage.initial (root K i z) := by
    funext k
    rw [P.raw_path a g f e]
    change band _ k 0 (single (i,([] : List (K×I))) z) = _
    rw [band_single,source,hi];rfl
  have d' : Terms (S.face 0 r) d (root K i z) := by
    apply t.change
    intro x hx
    change P.barItem lev keep allowedPath 0 r (single (i,[]) x)
    rw [← hi]
    exact P.stage_items (p:=(i,[])) (Nat.zero_add _) (by omega) hx h
  exact S.positioned (fun k => P.stage_terms (e _) k (b k) l) a' d'
    (by change E.boundary W keep (root K i z)=0;rw [E.boundary_root,hz,map_zero])

end Price
end HaefligerThurston.Paths
