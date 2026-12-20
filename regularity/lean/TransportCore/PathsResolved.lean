import TransportCore.PathsSubGrade

/-!
# Resolution of a matrix column by subdivided paths

The only compatibility check for a subdivision plan is the order
of its lifted owners on faces of genuine descending paths.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Alphabet
open Wall Refinement Finsupp Refinement.Tuples Assembly.Prism

variable {I J K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {h : I → ℕ} {n : ℕ}
  {π : J → I} {keep : I → Prop} {P : Plan I J} {p : Key I K}
  (E : Alphabet L K) (W : Left L M) {X : Matrix L h}

lemma Trace.safe {E : Alphabet L K} (t : E.Trace X p) (v : Visible X keep) :
    Safe keep (vertices p) :=
  t.along (fun a b => b ∘ a) (fun _ _ e => v.edge e)

def Mounted (X : Matrix L h) (π : J → I) (P : Plan I J) (n : ℕ) :=
  ∀ p, E.Trace X p → h p.1 ≤ n → Covers h π P (vertices p)

def resolve (X : Matrix L h) (π : J → I) (keep : I → Prop) (P : Plan I J) :
    (I →₀ M) →+ Chain J K M := (E.subdivide W π keep P).comp (E.paths X)

lemma resolve_boundary (v : Visible X keep) (m : E.Mounted X π P n)
    {u : I →₀ M} (a : u ∈ W.totalGrade h n) :
    E.boundary W (keep ∘ π) (E.resolve W X π keep P u) =
      E.resolve W X π keep P (W.run X u) := by
  rw [resolve,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,← E.chain_map X W v]
  refine each_eq (v:=E.paths X u) ((E.boundary W (keep ∘ π)).comp (E.subdivide W π keep P))
    ((E.subdivide W π keep P).comp (E.boundary W keep)) ?_
  intro p ep
  obtain ⟨hp,t⟩ := E.paths_trace X u p ep
  exact E.subdivide_boundary W t.strict (t.safe v) (m _ t (W.entry a _ hp).1)
    (v.bottom _ t.terminal) _

lemma resolve_grade (keep : I → Prop) (m : E.Mounted X π P n)
    {u : I →₀ M} (a : u ∈ W.totalGrade h n) :
    E.resolve W X π keep P u ∈ W.totalGrade E.wt n := by
  rw [resolve,AddMonoidHom.comp_apply]
  apply each_mem
  intro p ep
  obtain ⟨hp,t⟩ := E.paths_trace X u p ep
  obtain ⟨d,e⟩ := W.entry (E.paths_grade X W a) p ep
  have b := E.subdivide_grade W keep t.strict (m _ t (W.entry a _ hp).1) e
  rwa [Nat.add_sub_of_le d] at b

lemma resolve_root (v : Visible X keep) (P : Plan I J) {i : I} (hi : h i = 0)
    (e : π (P.center i []) = i) (z : M) :
    E.resolve W X π keep P (single i z) = root K (P.center i []) z := by
  rw [resolve,AddMonoidHom.comp_apply,E.initial X i hi,E.subdivide_root W π keep P
    (v.bottom _ hi) e]

lemma resolve_trace (v : Visible X keep) (m : E.Mounted X π P n)
    {u : I →₀ M} (a : u ∈ W.totalGrade h n) :
    E.resolve W X π keep P u ∈ held M fun q =>
      Safe (keep ∘ π) (vertices q) ∧ keep (π (last q)) ∧
      ∃ p, p.1 ∈ u.support ∧ E.Trace X p ∧ h p.1 ≤ n ∧
        P.Occurs (vertices p) (vertices q) ∧ Align h π (vertices p) (vertices q) := by
  rw [resolve,AddMonoidHom.comp_apply]
  apply each_mem
  intro p ep q eq
  obtain ⟨hp,t⟩ := E.paths_trace X u p ep
  have b := (W.entry a _ hp).1
  have c := m _ t b
  obtain ⟨g,o⟩ := E.subdivide_support W keep t.strict c _ q eq
  have r := c _ (List.Sublist.refl _) _ g
  exact ⟨r.safe t.strict (t.safe v),o,p,hp,t,b,g,r⟩

end FiniteOrderTools.Paths.Alphabet
