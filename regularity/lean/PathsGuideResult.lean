import PathsGuideWidth

/-!
# Full positional lift retaining each directed arrow witness

The theorem at the end of this file carries out the controlled
construction in the actual bar differential of any marked module.
The stage data are derived from its individual operations.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Refinement.Tuples Assembly.Frame Spectrum Pos
open Finsupp (single singleAddHom)
open scoped Classical

variable {I J K A M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N F r d n b c k l : ℕ} {z : M}
  {T : Motion E I N F} {s : Levels I} {h : I → ℕ} {X : Matrix L h}
  {keep : I → Prop}

lemma raw_limit (S : Pos.Stage (J →₀ M)) (lev : J → ℕ)
    (part : ∀ k, S.part k = band lev k 0) {B : AddSubgroup (J →₀ M)}
    {u : ℕ → J →₀ M} {q : J} {x : M}
    (f : Filling lev B S.d u (single q x)) (a : lev q=0)
    (near : ∀ m i, i∈(u m).support → ∀ j, j ∈ (S.d (single i (u m i))).support →
      Near S.reach (lev i) (lev j)) :
    S.raw (slices lev u) = Pos.Stage.initial (single q x) := by
  funext k
  let m := k+S.reach+1
  calc
    _ = ∑ j ∈ Pos.window S.reach k, S.jump k (band lev j 0 (u m)) := by
      rw [Stage.raw_eval]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h := (Pos.in_window.mp hj).2
      rw [slices_congr f.stable (show j<m from Nat.lt_succ_of_le h)]
    _ = S.jump k (u m) := by
      rw [← map_sum,restrict_sum]
      refine each_eq (v:=u m) ((S.jump k).comp (restrict lev (Pos.window S.reach k)))
        (S.jump k) ?_
      intro i hi
      rw [AddMonoidHom.comp_apply,restrict_single]
      split
      · rfl
      rename_i b
      rw [map_zero,S.jump_val,part]
      ext j
      rw [Finsupp.zero_apply,band_zero_iff]
      split
      · rename_i h
        by_contra ne
        apply b
        rw [in_window,h]
        exact (near m i hi j (Finsupp.mem_support_iff.mpr (Ne.symm ne))).symm
      rfl
    _ = _ := by
      rw [S.jump_val,part,band_same (v:=single q x)
        (fun i hi => f.edge m i (by unfold m;omega)),band_single,a];rfl

namespace Guide
variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {V : I → Space B} (G : Guide T W)

def program (g : Setup s X V keep) :=
  G.stage Vertex.owner (keep ∘ Vertex.owner) (E.witness_domain g N)

structure Ready (G : Guide T W) (X : Matrix L h) (s : Levels I)
    (u : ℕ → I →₀ M) (row col : ℕ → ℕ) : Prop where
  mono : Monotone row
  pos : ∀ k, 1 ≤ row k
  rows : ∀ i, Terms (T.rowAtom s h i) (row (s.stage i)) (X.row i)
  columns : ∀ k, Terms (G.input h) (col k) (u k)

variable {u : ℕ → I →₀ M} {i : I} {row col : ℕ → ℕ}

lemma slices_cost (g : Setup s X V keep) (a : G.Ready X s u row col)
    (f : Filling s.stage (W.totalGrade h N) (W.run X) u (single i z)) (k : ℕ) :
    Terms ((G.program g).item k N) (stageCost s N F row col k)
      (slices (source (s.stage ∘ Vertex.owner)) (E.liftAt W X s V keep N u) k) := by
  have c : T.Cap X s k (2*(s.width*N)) (row (k+2*(s.width*N))) :=
    fun j v => (a.rows j).enlarge (a.mono v.2)
  have b := G.level_price g.visible g.fit c (a.pos _) (a.columns (k+1+s.width*N))
  apply on_support b
  rintro _ ⟨p,y,d,w,t,e,rfl⟩
  refine ⟨_,_,rfl,fun hp => ?_⟩
  have a' := band_support (source (s.stage ∘ Vertex.owner)) k
    (E.liftAt W X s V keep N u (k+1)) hp
  have l := E.lift_allowed W g f _ _ a'.2
  have h' : s.stage p.1.owner=k := a'.1.symm
  exact ⟨_,_,⟨⟨le_rfl,by omega,w,h',l⟩,by rw [show N-E.wt p=d by omega];exact t⟩,rfl⟩

theorem positioned (g : Setup s X V keep) (a : G.Ready X s u row col)
    (f : Filling s.stage (W.totalGrade h N) (W.run X) u (single i z))
    (ht : N=r+1) (hi : h i = 0) (first : s.stage i=0)
    (t : Terms (G.face r i r) d z) (hz : W.d z=0) :
    let S := G.program g
    let Q := stageCost s N F row col
    ∃ y, S.Mixed (r+1) (S.reachCost r) (S.hitCost r d) (S.cost r d Q) y ∧
      S.boundary y = Pos.Stage.seed (root K (Alphabet.base s V h N i) z) ∧
      Pos.Stage.erase y = slices (source (s.stage ∘ Vertex.owner))
        (E.liftAt W X s V keep N u) := by
  subst N
  let S := G.program g
  let j := Alphabet.base s V h (r+1) i
  let x := root K j z
  let y := E.liftAt W X s V keep (r+1) u
  let lev := source (K:=K) (s.stage ∘ (Vertex.owner : Spectrum.Chart I B → I))
  have u' : S.raw (slices lev y) = Pos.Stage.initial x := by
    apply raw_limit S lev (fun _ => rfl) (E.lift_filling W g hi f) first
    intro m p hp q hq
    exact ((E.witness_domain g _).boundary (E.lift_allowed W g f m p hp)
      (E:=E) (W:=W) hq).1
  have a' : Terms (S.face 0 r) d x := by
    apply t.change (root K j)
    intro b e
    have b' := E.root_allowed g (r+1) hi
    exact ⟨(j,[]),b,⟨⟨Nat.le_succ _,Nat.zero_le _,trivial,first,b'⟩,e⟩,rfl⟩
  exact S.positioned (G.slices_cost g a f) u' a' (by
    change E.boundary W _ (root K j z)=0;rw [E.boundary_root,hz,map_zero])

end Guide
end HaefligerThurston.Paths
