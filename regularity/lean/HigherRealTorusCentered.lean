import HigherRealTorusProcess

/-! The final pairs, normalized at their last vertices as required by
the paired lift. A zero simplex may retain an auxiliary representative. -/

noncomputable section
namespace HaefligerThurston.Prelim
open Finsupp Refinement Refinement.Tuples Wall Wall.Tuples Wall.Tuples.Tensor
open Wall.Tuples.Paired

variable {G I : Type} [Group G] {h : I → ℕ} {p s n k M l : ℕ}
    {U : ℕ → Set G} {V : Set G} {R : ℕ → Set (G × G)} {T : Set (G × G)} {S : Set I}
    {X : Matrix (shape G) h} {i : I} {x y : Col I G}

def Centered (h : I → ℕ) (S : Set I) (p s : ℕ) (V : Set G) (x : Col I G) :=
  ∃ i ∈ S, h i < s ∧ ∃ v : List G, h i + v.length = p+1 ∧ last v = 1 ∧
    (∀ g ∈ v, g ∈ V) ∧ x = atList i v

def MatchedPair (h : I → ℕ) (S : Set I) (p : ℕ) (T : Set (G × G)) (x : Col I G) :=
  ∃ i ∈ S, h i < p ∧ ∃ v : List (G × G), h i + v.length = p+1 ∧
    last (v.map Prod.fst) = 1 ∧ last (v.map Prod.snd) = 1 ∧
    (∀ g ∈ v, g ∈ T) ∧ x = atList i (v.map Prod.fst) - atList i (v.map Prod.snd)

lemma replace_terms {P Q : Col I G → Prop} (u : Terms P n x)
    (e : ∀ x, P x → ∃ y, Q y ∧ classes x = classes y) :
    ∃ y, Terms Q n y ∧ classes x = classes y := by
  induction u with
  | zero => exact ⟨0,.empty,rfl⟩
  | single a =>
    obtain ⟨y,h,e⟩ := e _ a
    exact ⟨y,.single h,e⟩
  | neg _ ih =>
    obtain ⟨y,h,e⟩ := ih
    exact ⟨_,h.neg,by rw [map_neg,e,map_neg]⟩
  | add _ _ i j =>
    obtain ⟨_,a,b⟩ := i
    obtain ⟨_,c,d⟩ := j
    exact ⟨_,a.add c,by rw [map_add,b,d,map_add]⟩
  | enlarge _ le i =>
    obtain ⟨_,a,b⟩ := i
    exact ⟨_,a.enlarge le,b⟩

lemma normalized_values {V : Set G} {v : List G} (e : Ratios V v) :
    ∀ g ∈ normal v, g ∈ V := by
  intro g hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  exact e _ hu _ (last_mem _ (List.ne_nil_of_mem hu))

lemma center_lower (a : Terms (Lower h S p s V) n x) :
    ∃ y, Terms (Centered h S p s V) n y ∧ classes x = classes y := by
  apply replace_terms a
  rintro _ ⟨i,hi,hs,k,_,hk,⟨v,hv,e,rfl⟩,rfl⟩
  exact ⟨_,⟨i,hi,hs,normal v,by rw [normal_length];omega,normal_last _, normalized_values e,rfl⟩,
    (classes_at i _ v).symm⟩

lemma last_product (v : List (G × G)) :
    (last v).1 = last (v.map Prod.fst) ∧ (last v).2 = last (v.map Prod.snd) := by
  cases v with
  | nil => exact ⟨rfl,rfl⟩
  | cons x v =>
    rw [last_map,last_map,last,List.getLastD_cons]
    exact ⟨rfl,rfl⟩

lemma normal_product (v : List (G × G)) :
    (normal v).map Prod.fst = normal (v.map Prod.fst) ∧
    (normal v).map Prod.snd = normal (v.map Prod.snd) := by
  simp only [normal,Refinement.Tuples.normalize,List.map_map]
  rw [← (last_product v).1,← (last_product v).2]
  exact ⟨rfl,rfl⟩

lemma center_upper (a : Terms (Upper h S p 0 T) n x) :
    ∃ y, Terms (MatchedPair h S p T) n y ∧ classes x = classes y := by
  apply replace_terms a
  rintro _ ⟨i,hi,⟨_,hs⟩,k,_,hk,⟨v,hv,e,rfl⟩,rfl⟩
  refine ⟨_,⟨i,hi,hs,normal v,by rw [normal_length];omega,?_,?_,normalized_values e,rfl⟩,?_⟩
  · rw [(normal_product v).1,normal_last]
  · rw [(normal_product v).2,normal_last]
  · rw [twin_value,single_sub,map_sub,map_sub,(normal_product v).1,(normal_product v).2]
    exact congrArg₂ (·-·) (classes_at i _ _).symm (classes_at i _ _).symm

lemma MatchedPair.degree (e : MatchedPair h S p T x) :
    x ∈ graded (shape G) h p ∧ x ∈ low (Normal G) h p := by
  obtain ⟨i,_,hi,v,hv,_,_,_,rfl⟩ := e
  exact ⟨AddSubgroup.sub_mem _ (list_degree _ (by rw [List.length_map,hv]))
    (list_degree _ (by rw [List.length_map,hv])),AddSubgroup.sub_mem _
    (single_low _ hi) (single_low _ hi)⟩

lemma Centered.degree (e : Centered h S p s V x) :
    x ∈ graded (shape G) h p ∧ x ∈ low (Normal G) h s := by
  obtain ⟨_,_,hi,_,hv,_,_,rfl⟩ := e
  exact ⟨list_degree _ hv,single_low _ hi⟩

theorem Process.normalized (P : Process X S p M k U R V)
    (a : Terms (Lower h S p p (U p)) l x) (e : classes (X.d x) = 0) :
    ∃ w z : Col I G,
      Terms (Centered h S (p+1) p V) (bill p M k l p) w ∧
      Terms (MatchedPair h S p (R 0)) (bill p M k l p) z ∧
      classes (x - X.d w) = classes z ∧ classes (X.d z) = 0 := by
  obtain ⟨w,z,hw,hz,eq,cy⟩ := P.correct a e
  obtain ⟨w',hw',ew⟩ := center_lower hw
  obtain ⟨z',hz',ez⟩ := center_upper hz
  refine ⟨w',z',hw',hz',?_,?_⟩
  · rw [map_sub,← same_class X ew,← map_sub,eq,ez]
  · rw [← same_class X ez,cy]

end HaefligerThurston.Prelim
