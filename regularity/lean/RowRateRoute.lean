import RowRateInitial

/-!
# Bounds on the entries actually used by a route

Only finitely many auxiliary symbols and intermediate entries occur at
a given pair (ν,i). Uniform estimates at a derivative order are therefore
needed only off a finite exceptional set of pairs. This lets the high
order cutoff of one stage depend on that order.
-/

noncomputable section
namespace HaefligerThurston.RowRate
open HaefligerThurston.Summation HaefligerThurston.Assembly HaefligerThurston.Rapid
open Filter Real
variable {u : ℕ → ℝ} {C c : ℝ} {n : ℕ}

open HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rows

variable {G : Type} [Group G] {B : Book} {W : ℕ}
  {A : G → Prop} {l v : Word G}

lemma extra_finite (hb : B.FiniteVars) {r : Rule} (hr : r ∈ extra B.rules) :
    Finite r.Alphabet := by
  simp only [extra,List.mem_cons] at hr
  rcases hr with rfl | rfl | rfl | hr
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite Bool)
  · exact inferInstanceAs (Finite Bool)
  · exact hb _ hr

lemma finite_step (hb : B.FiniteVars) (hs : Safe A W l) (h : Step B.rules A l v) :
    ∃ S : Set G, S.Finite ∧ ∀ T : Set G, S ⊆ T →
      Safe (fun g => A g ∧ g ∈ T) W l ∧ Step B.rules (fun g => A g ∧ g ∈ T) l v := by
  obtain ⟨eq,r,hr,s,hs',z,hz,h₁,h₂,h₃⟩ := h
  have : Finite r.Alphabet := extra_finite hb hr
  let L := Prod.fst '' {p | p ∈ l}
  let R := Prod.snd '' {p | p ∈ l}
  have hL : L.Finite := (List.finite_toSet l).image _
  have hR : R.Finite := (List.finite_toSet l).image _
  refine ⟨L ∪ R ∪ Set.range z, (hL.union hR).union (Set.finite_range z),?_⟩
  intro T ht
  refine ⟨⟨hs.1,?_⟩,eq,r,hr,s,hs',z,?_,h₁,h₂,h₃⟩
  · intro p hp
    exact ⟨⟨(hs.2 p hp).1,ht (Or.inl (Or.inl ⟨p,hp,rfl⟩))⟩,
      ⟨(hs.2 p hp).2,ht (Or.inl (Or.inr ⟨p,hp,rfl⟩))⟩⟩
  · exact fun j => ⟨hz j,ht (Or.inr ⟨j,rfl⟩)⟩

lemma finite_route (hb : B.FiniteVars) (h : Route B.rules A W n l v) :
    ∃ S : Set G, S.Finite ∧ Route B.rules (fun g => A g ∧ g ∈ S) W n l v := by
  obtain ⟨p,a,b,c,d⟩ := h
  choose S hS e using fun i => finite_step hb (c i) (d i)
  let T := ⋃ i ∈ Set.Iic n, S i
  have hT : T.Finite := (Set.finite_Iic n).biUnion (fun i _ => hS i)
  have step (i : ℕ) : Safe (fun g => A g ∧ g ∈ T) W (p i) ∧
      Step B.rules (fun g => A g ∧ g ∈ T) (p i) (p (i+1)) := by
    have ec (j) (hj : j ≤ n) := e j T (Set.subset_biUnion_of_mem (show j ∈ Set.Iic n from hj))
    rcases le_total i n with hi|hi
    · exact ec i hi
    have t := ec n le_rfl
    rw [b n le_rfl,b (n+1) (by omega)] at t
    rwa [b i hi,b (i+1) (by omega)]
  exact ⟨T,hT,p,a,b,fun i => (step i).1,fun i => (step i).2⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {D : Set E} {m : ℕ} {q : Initial E m} {V : Row → Diff E → Prop}
  {w : ℕ → ℕ → Word (Diff E)}

theorem realize (hb : B.FiniteVars)
    (init : InitialRows q (fun ν => w ν 0))
    (route : ∀ ν i, Route B.rules (V (ν,i)) (span B m i) (time B m i) (w ν i) (w ν (i+1)))
    (fix : ∀ z g, V z g → Fixes D g)
    (jets : ∀ r, ∃ a, Rates.Rapid Rows.bill a ∧
      ∀ᶠ z in cofinite, ∀ g, V z g → Rapid.gauge g r ≤ a z) :
    Nonempty (Rewritten q D) := by
  choose S hS h using fun z : Row => finite_route hb (route z.1 z.2)
  let U := fun z g => V z g ∧ g ∈ S z
  refine regular_stages (B:=B) (u:=w) (A:=U) ⟨fun z g hg => fix z g hg.1,?_⟩ init
    (fun ν i => h (ν,i))
  intro r
  obtain ⟨a,ha,e⟩ := jets r
  choose c hc using fun z => ((hS z).image (fun g => Rapid.gauge g r)).exists_le
  let p := fun z => ∀ g, V z g → Rapid.gauge g r ≤ a z
  classical
  refine ⟨fun z => if p z then a z else c z,rate_of_eventual ha ?_,?_⟩
  · filter_upwards [e] with z hz
    exact (ite_eq_left (show p z from hz)).le
  · intro z g hg
    change Rapid.gauge g r ≤ if p z then a z else c z
    split
    · rename_i hz
      exact hz g hg.1
    · exact hc z _ ⟨g,hg.2,rfl⟩

theorem realize_of_seed (h : Seed u) (hb : B.FiniteVars)
    (init : InitialRows q (fun ν => w ν 0))
    (route : ∀ ν i, Route B.rules (V (ν,i)) (span B m i) (time B m i) (w ν i) (w ν (i+1)))
    (fix : ∀ z g, V z g → Fixes D g)
    (jets : ∀ r, ∀ᶠ z in cofinite, ∀ g, V z g → Rapid.gauge g r ≤ sigma u z) :
    Nonempty (Rewritten q D) :=
  realize hb init route fix (fun n => ⟨_,h.grid,jets n⟩)

end HaefligerThurston.RowRate
