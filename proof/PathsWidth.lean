import PathsRowPrice

/-!
# Polynomial levelwise cost of the full subdivided filling

Only old terms within c*n of the observed stage are charged. Their
reachable rows lie within 2*c*n and the interpolation counts are bounded
by rho at the stage shifted by 4*c*n.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Finsupp Refinement Refinement.Tuples Assembly.Prism Assembly.Frame
open scoped Classical

variable {I U K M A : Type} [AddCommGroup M] [Ring A] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N R n d b t l : ℕ} {h : I → ℕ} {X : Matrix L h}
  {s : Levels I} {V : I → Set U} {keep : I → Prop}

def cost (n H R : ℕ) : ℕ := ((n+1)*(1+(H+2)*(n+1)))^(n+1) * R^(n*2+2)

lemma cost_mono {m n H G R : ℕ} (a : m ≤ n+1) (b : H ≤ G) (c : 1 ≤ R) :
    (m*(1+(H+2)*m))^m * R^((m-1)*2+2) ≤ cost n G R := by
  unfold cost
  have d : m-1 ≤ n := by omega
  have e : m*(1+(H+2)*m) ≤ (n+1)*(1+(G+2)*(n+1)) := by gcongr
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left e _).trans
    (Nat.pow_le_pow_right (by exact Nat.mul_pos (by omega) (by omega)) a))
    (Nat.pow_le_pow_right c (by omega))

namespace Price
variable (P : Price E W N R)

lemma subdivide_price (keep : I → Prop) (f : s.Fit V X)
    {p : Key I K} (r : E.Trace X p) (u : h p.1 ≤ n) {z : M}
    (e : P.mark d z) (l : E.wt p + d ≤ N) {H : ℕ} (b : s.cap n p.1 ≤ H) :
    Terms (P.Token E.wt (E.wt p+d)) (cost n H R)
      (E.subdivide W Vertex.owner keep (s.plan V h n) (single p z)) := by
  have x := r.wt
  have y := E.length_le_wt p
  have a : (vertices p).length ≤ n+1 := by
    rw [vertices,List.length_cons,List.length_map];omega
  rw [E.subdivide_single]
  refine Terms.enlarge ?_ (cost_mono a b P.pos)
  refine from_lists (Levels.polynomial f r u)
    ((E.pull W Vertex.owner (keep ∘ Vertex.owner)).flip (single p z)) ?_
  intro ys m
  change Terms _ _ (E.pull W Vertex.owner _ (word ys) (single p z))
  rw [E.pull_word,show (vertices p).length-1=p.2.length by
    rw [vertices,List.length_cons,List.length_map,Nat.succ_sub_one]]
  exact P.pick_total _ _ e r.strict ((Levels.mounted E f n _ r u) _ (List.Sublist.refl _) _ m)
    m.length l

lemma resolve_price (keep : I → Prop) (f : s.Fit V X) (limit : n ≤ N)
    (e : RowCap E X s l (t+s.width*n) b) (one : 1 ≤ b)
    {u : I →₀ M} (w : Terms (P.input h n) d u) (near : ∀ i ∈ u.support, Near t l (s.stage i))
    {H : ℕ} (q : ∀ i ∈ u.support, s.cap n i ≤ H) :
    Terms (P.Token E.wt n) (d*b^n*cost n H R)
      (E.resolve W X Vertex.owner keep (s.plan V h n) u) := by
  have a := P.paths_price f.near e one w near
  have k : Terms (fun v => ∃ p z d, P.mark d z ∧ E.wt p + d = n ∧ single p z = v ∧
      p.1 ∈ u.support ∧ E.Trace X p) (d*b^n) (E.paths X u) := by
    apply on_support a
    rintro _ ⟨p,z,d,y,g,rfl⟩
    exact ⟨_,_,rfl,fun hp => ⟨p,z,d,y,g,rfl,E.paths_trace X u _ hp⟩⟩
  rw [Alphabet.resolve,AddMonoidHom.comp_apply]
  apply k.map
  rintro _ ⟨p,z,d,y,g,rfl,hp,r⟩
  have t := r.wt
  have price := P.subdivide_price keep f r (by omega : h p.1 ≤ n) y (by omega) (q _ hp)
  rwa [g] at price

end Price

def band (lev : I → ℕ) (l t : ℕ) : (I →₀ M) →+ I →₀ M :=
  filterAddHom (fun i => Near t l (lev i))

lemma band_apply (lev : I → ℕ) (l t : ℕ) (u : I →₀ M) (i : I) :
    band lev l t u i = if Near t l (lev i) then u i else 0 := Finsupp.filter_apply _ _ _

lemma band_near (lev : I → ℕ) (l t : ℕ) (u : I →₀ M) (i : I)
    (hi : i ∈ (band lev l t u).support) : Near t l (lev i) := by
  rw [mem_support_iff,band_apply] at hi
  exact by_contra fun ne => hi (ite_eq_right ne)

lemma band_grade {u : I →₀ M} (lev : I → ℕ) (l t : ℕ) (e : u ∈ W.totalGrade h n) :
    band lev l t u ∈ W.totalGrade h n := by
  intro i
  rw [band_apply]
  split
  · exact e i
  · exact AddSubgroup.zero_mem _

lemma band_tokens (P : Price E W N R) {I : Type} (lev : Key I K → ℕ) (l t : ℕ)
    {u : Chain I K M} (e : Terms (P.Token E.wt n) b u) :
    Terms (P.Token E.wt n) b (band lev l t u) := by
  have r : Terms (P.Token E.wt n) (b*1) (band lev l t u) := by
    apply e.map
    rintro _ ⟨p,z,d,h,q,rfl⟩
    change Terms _ 1 (Finsupp.filter _ (single p z))
    by_cases a : Near t l (lev p)
    · rw [filter_single_of_pos (fun i => Near t l (lev i)) a];exact Terms.single ⟨_,_,_,h,q,rfl⟩
    rw [filter_single_of_neg (fun i => Near t l (lev i)) a];exact Terms.empty
  rwa [mul_one] at r

end HaefligerThurston.Paths
