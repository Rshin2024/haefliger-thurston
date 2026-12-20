import PathsMotionExpand

/-! Stage cost of the marked expansion and actual prism selection. -/

noncomputable section
namespace HaefligerThurston.Paths.Guide
open Wall Refinement Refinement.Tuples Assembly.Frame
open Finsupp (single singleAddHom)
open scoped Classical

variable {I J U K A M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N F r d n b c k l : ℕ} {p : Key I K} {z : M}
  {T : Motion E I N F} {s : Levels I} {h : I → ℕ} {X : Matrix L h} {V : I → Set U}
  {keep : I → Prop} (G : Guide T W)

lemma subdivide_price (keep : I → Prop) (f : s.Fit V X)
    (r : E.Trace X p) (e : T.flies id p) (m : G.mark (N+1) p.1 d z)
    (a : E.wt p+d=N) {H : ℕ} (b : s.cap N p.1 ≤ H) :
    Terms (T.stamp Vertex.owner (G.mark N) E.wt N) (cost N H F)
      (E.subdivide W Vertex.owner keep (s.plan V h N) (single p z)) := by
  have x := r.wt
  have y := E.length_le_wt p
  have u : h p.1 ≤ N := by omega
  have l : (vertices p).length ≤ N+1 := by
    rw [vertices,List.length_cons,List.length_map];omega
  rw [E.subdivide_single]
  refine Terms.enlarge ?_ (cost_mono l b T.positive)
  refine from_lists (Levels.polynomial f r u)
    ((E.pull W Vertex.owner (keep ∘ Vertex.owner)).flip (single p z)) ?_
  intro ys t
  change Terms _ _ (E.pull W Vertex.owner _ (word ys) (single p z))
  rw [E.pull_word,show (vertices p).length-1=p.2.length by
    rw [vertices,List.length_cons,List.length_map,Nat.succ_sub_one]]
  have w := G.pick_total Vertex.owner (keep ∘ Vertex.owner) r.strict
    ((Levels.mounted E f N _ r u) _ (List.Sublist.refl _) _ t)
    t.length (s.center V h N p.1) e m a.le
  rwa [a] at w

lemma resolve_price (keep : I → Prop) (f : s.Fit V X)
    (e : T.Cap X s l (2*(s.width*N)) b) (one : 1 ≤ b)
    {u : I →₀ M} (w : Terms (G.input h) n u)
    (near : ∀ i ∈ u.support, Near (s.width*N) l (s.stage i)) :
    Terms (T.stamp Vertex.owner (G.mark N) E.wt N)
      (levelPrice N n b (s.rho (l+4*(s.width*N))) F)
      (E.resolve W X Vertex.owner keep (s.plan V h N) u) := by
  have a := G.paths_price e one w near
  have k : Terms (fun v => ∃ p z d, T.flies id p ∧ G.mark (N+1) p.1 d z ∧ E.wt p + d = N ∧
      single p z = v ∧ p.1 ∈ u.support ∧ E.Trace X p) (n*b^N) (E.paths X u) := by
    apply on_support a
    rintro _ ⟨p,z,d,g,y,t,rfl⟩
    exact ⟨_,_,rfl,fun hp => ⟨p,z,d,g,y,t,rfl,E.paths_trace X u _ hp⟩⟩
  rw [Alphabet.resolve,AddMonoidHom.comp_apply]
  apply k.map
  rintro _ ⟨p,z,d,g,y,t,rfl,hp,r⟩
  apply G.subdivide_price keep f r g y t
  have v := (near _ hp).2
  exact s.grows (by omega)

lemma filter_cost {J : Type} {P : (J →₀ M) → Prop} (test : J → Prop) {u : J →₀ M}
    (w : Terms P n u) (one : ∀ a, P a → ∃ j z, single j z=a) :
    Terms P n (Finsupp.filter test u) := by
  have v : Terms P (n*1) (Finsupp.filterAddHom test u) := by
    apply w.map
    intro a e
    obtain ⟨i,z,rfl⟩ := one _ e
    change Terms _ _ (Finsupp.filter test (single i z))
    by_cases h : test i
    · rw [Finsupp.filter_single_of_pos test h];exact .single e
    rw [Finsupp.filter_single_of_neg test h];exact Terms.empty
  rw [mul_one] at v
  exact v

lemma level_price (v : Visible X keep) (f : s.Fit V X)
    (e : T.Cap X s l (2*(s.width*N)) b) (one : 1 ≤ b)
    {u : I →₀ M} (w : Terms (G.input h) n u) :
    Terms (T.stamp Vertex.owner (G.mark N) E.wt N)
      (levelPrice N n b (s.rho (l+4*(s.width*N))) F)
      (band (source (s.stage ∘ Vertex.owner)) l 0
        (E.resolve W X Vertex.owner keep (s.plan V h N) u)) := by
  rw [E.resolve_band W v f (G.input_grade w)]
  have a : Terms (G.input h) n (band s.stage l (s.width*N) u) :=
    filter_cost _ w (by rintro _ ⟨i,z,_,_,_,rfl⟩;exact ⟨i,z,rfl⟩)
  have t := G.resolve_price keep f e one a (band_near _ _ _ _)
  exact filter_cost _ t (by rintro _ ⟨p,z,_,_,_,_,rfl⟩;exact ⟨p,z,rfl⟩)

end HaefligerThurston.Paths.Guide
