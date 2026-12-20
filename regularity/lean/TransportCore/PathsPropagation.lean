import TransportCore.PathsResolved

/-!
# Uniform propagation of the subdivided filling

In total degree n, an observation at level m uses only old sources
up to m + c*n when one incidence moves at most c levels. Shifting the
finite truncation by c*n therefore supplies exact windows again.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp Refinement.Tuples Assembly.Prism

variable {I J K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {h lev : I → ℕ} {n c : ℕ}
  {π : J → I} {keep : I → Prop} {P : Plan I J} {p : Key I K}
  {E : Alphabet L K} {X : Matrix L h}

def Near (c m n : ℕ) : Prop := m ≤ n+c ∧ n ≤ m+c

lemma Near.self (c m : ℕ) : Near c m m := ⟨by omega,by omega⟩
lemma Near.symm {m n : ℕ} (e : Near c m n) : Near c n m := ⟨e.2,e.1⟩
lemma Near.widen {m n d : ℕ} (e : Near c m n) (h : c ≤ d) : Near d m n := by
  unfold Near at *;omega
lemma Near.join {m n d k : ℕ} (u : Near c m n) (v : Near d n k) : Near (c+d) m k := by
  unfold Near at *;omega

def Nearby (X : Matrix L h) (lev : I → ℕ) (c : ℕ) :=
  ∀ i j, j ∈ (X.row i).support → Near c (lev i) (lev j)

namespace Alphabet

lemma Trace.nearby (t : E.Trace X p) (a : Nearby X lev c) (b : h p.1 ≤ n) :
    ∀ i ∈ vertices p, Near (c*n) (lev p.1) (lev i) := by
  induction t generalizing n with
  | start _ =>
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact Near.self _ _
  | @next i k p e _ _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|u
    · exact Near.self _ _
    have d := low_iff.mp (X.small i) p.1 e
    change h i ≤ n at b
    have v := ih (n:=n-1) (by omega) _ u
    have r : c+c*(n-1)=c*n := by rw [add_comm,← Nat.mul_succ,show (n-1).succ=n by omega]
    rw [← r]
    exact (a _ _ e).join v

lemma Mounted.lower {m : ℕ} (t : E.Mounted X π P n) (e : m ≤ n) :
    E.Mounted X π P m := fun p w b => t p w (b.trans e)

variable (E) (W : Left L M)

lemma resolve_nearby (v : Visible X keep) (m : E.Mounted X π P n) (d : Nearby X lev c)
    {u : I →₀ M} (a : u ∈ W.totalGrade h n) {q : Key J K}
    (e : q ∈ (E.resolve W X π keep P u).support) :
    ∃ i ∈ u.support, ∀ j ∈ vertices q, Near (c*n) (lev i) (lev (π j)) := by
  obtain ⟨_,_,p,hp,t,b,_,r⟩ := E.resolve_trace W v m a q e
  exact ⟨_,hp,fun j hj => t.nearby d b _ (r.inside _ hj)⟩

lemma resolve_agree (v : Visible X keep) (m : E.Mounted X π P n) (d : Nearby X lev c)
    {u w : I →₀ M} (a : u ∈ W.totalGrade h n) (b : w ∈ W.totalGrade h n)
    {k : ℕ} (same : ∀ i, lev i < k+c*n → u i = w i) (q : Key J K)
    (hq : source (lev ∘ π) q < k) :
    E.resolve W X π keep P u q = E.resolve W X π keep P w q := by
  by_contra ne
  have he : q ∈ (E.resolve W X π keep P (u-w)).support := by
    rw [mem_support_iff,map_sub,sub_apply];exact sub_ne_zero.mpr ne
  obtain ⟨i,hi,r⟩ := E.resolve_nearby W v m d (AddSubgroup.sub_mem _ a b) he
  have b := (r q.1 (List.mem_cons_self)).1
  change lev (π q.1) < k at hq
  exact mem_support_iff.mp hi (by rw [sub_apply,same _ (by omega),sub_self])

theorem resolved_filling (v : Visible X keep) (m : E.Mounted X π P n) (d : Nearby X lev c)
    {u : ℕ → I →₀ M} {z : I →₀ M} (f : Filling lev (W.totalGrade h n) (W.run X) u z) :
    Filling (source (lev ∘ π)) (W.totalGrade E.wt n) (E.boundary W (keep ∘ π))
      (fun k => E.resolve W X π keep P (u (k+c*n))) (E.resolve W X π keep P z) := by
  refine ⟨fun k => E.resolve_grade W _ m (f.degree _),?_,?_⟩
  · intro k l kl q hq
    exact E.resolve_agree W v m d (f.degree _) (f.degree _)
      (f.stable _ _ (Nat.add_le_add_right kl _)) q hq
  · intro k q hq
    have hz : z ∈ W.totalGrade h (n-1) := by
      intro i
      rw [← f.edge (lev i+1) i (Nat.lt_succ_self _)]
      exact W.run_grade X (f.degree _) i
    rw [E.resolve_boundary W v m (f.degree _)]
    exact E.resolve_agree W v (m.lower (Nat.sub_le n 1)) d (W.run_grade X (f.degree _)) hz
      (fun i hi => f.edge _ _ (hi.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left c
        (Nat.sub_le n 1)) k))) q hq

theorem resolved_root_filling (v : Visible X keep) (m : E.Mounted X π P n) (d : Nearby X lev c)
    {u : ℕ → I →₀ M} {i : I} (hi : h i = 0) (e : π (P.center i []) = i) {z : M}
    (f : Filling lev (W.totalGrade h n) (W.run X) u (single i z)) :
    Filling (source (lev ∘ π)) (W.totalGrade E.wt n) (E.boundary W (keep ∘ π))
      (fun k => E.resolve W X π keep P (u (k+c*n))) (root K (P.center i []) z) := by
  rw [← E.resolve_root W v P hi e]; exact E.resolved_filling W v m d f

end Alphabet
end FiniteOrderTools.Paths
