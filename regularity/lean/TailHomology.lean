import TailKernel

/-!
# Actual integral homology quotients and the comparison isomorphism

The input for every homology group is an additive subgroup of the
normalized bar chains. Its cycles and boundaries are calculated in the
specified degree. We prove boundary stability for the subgroups used.
-/

namespace HaefligerThurston.Tail

open Refinement Refinement.Tuples

noncomputable section

variable {E K Q G H J : Type} [Group E] [Group K] [Group Q] [Group G] [Group H]

namespace Bar

def Closed (S : AddSubgroup (Bar G)) : Prop := ∀ z ∈ S, diff G z ∈ S

def reduced (G : Type) [Group G] := (low G).ker

def cyc (S : AddSubgroup (Bar G)) (n : ℕ) := (grade G n ⊓ S) ⊓ (diff G).ker

def boundaries (S : AddSubgroup (Bar G)) (n : ℕ) :=
  (grade G (n+1) ⊓ S).map (diff G)

def relations (S : AddSubgroup (Bar G)) (n : ℕ) :=
  (boundaries S n).comap (cyc S n).subtype

abbrev Homology (S : AddSubgroup (Bar G)) (n : ℕ) := cyc S n ⧸ relations S n

def cls (S : AddSubgroup (Bar G)) (n : ℕ) : cyc S n →+ Homology S n :=
  QuotientAddGroup.mk' _

variable {n : ℕ} {S : AddSubgroup (Bar G)} {T : AddSubgroup (Bar H)}

lemma kernel_closed (f : G →* H) : Closed (push f).ker := by
  intro z hz
  rw [AddMonoidHom.mem_ker,push_diff,AddMonoidHom.mem_ker.mp hz,map_zero]

lemma reduced_closed (G : Type) [Group G] : Closed (reduced G) :=
  kernel_closed (1 : G →* G)

lemma positive_reduced {z : Bar G} (hz : z ∈ grade G (n+1)) : z ∈ reduced G := by
  apply (AddSubgroup.closure_le _).mpr _ hz
  rintro w ⟨xs,l,rfl⟩
  match xs with
  | [] => simp at l
  | [_] => simp at l
  | a::b::ys => exact low_higher a b ys

lemma grade_reduced {z : Bar G} (hn : 0 < n) (hz : z ∈ grade G n) : z ∈ reduced G := by
  cases n with
  | zero => omega
  | succ n => exact positive_reduced hz

lemma boundary_cycle (h : Closed S) (n : ℕ) : boundaries S n ≤ cyc S n := by
  rintro z ⟨w,hw,rfl⟩
  exact ⟨⟨diff_grade hw.1,h _ hw.2⟩,diff_sq _⟩

lemma cls_surj (S : AddSubgroup (Bar G)) (n : ℕ) : Function.Surjective (cls S n) :=
  QuotientAddGroup.mk'_surjective _

lemma cls_zero (x : cyc S n) :
    cls S n x = 0 ↔ ∃ w ∈ grade G (n+1), w ∈ S ∧ diff G w = (x : Bar G) := by
  change QuotientAddGroup.mk' (relations S n) x = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  change (x : Bar G) ∈ boundaries S n ↔ _
  constructor
  · rintro ⟨w,hw,dw⟩
    exact ⟨w,hw.1,hw.2,dw⟩
  · rintro ⟨w,hw,hs,dw⟩
    exact ⟨w,⟨hw,hs⟩,dw⟩

theorem trivial_of_fill (h : ∀ z ∈ grade G n, z ∈ S → diff G z = 0 →
    ∃ w ∈ grade G (n+1), w ∈ S ∧ diff G w = z) : Subsingleton (Homology S n) := by
  have e (x : Homology S n) : x = 0 := by
    obtain ⟨z,rfl⟩ := cls_surj S n x
    exact (cls_zero _).mpr (h _ z.property.1.1 z.property.1.2 z.property.2)
  exact ⟨fun x y => (e x).trans (e y).symm⟩

lemma reduced_zero (G : Type) [Group G] : Subsingleton (Homology (reduced G) 0) := by
  apply trivial_of_fill
  intro z hz hs _
  have e := low_grade hz
  rw [show low G z = 0 from hs] at e
  exact ⟨0,AddSubgroup.zero_mem _,AddSubgroup.zero_mem _,by rw [map_zero,e.symm]⟩

/-- The vanishing input used in the proof is equivalent to vanishing
of the actual reduced homology quotients in the specified range. -/
theorem vanishes_iff (G : Type) [Group G] (p : ℕ) :
    Vanishes G p ↔ ∀ n, 0 < n → n < p → Subsingleton (Homology (reduced G) n) := by
  constructor
  · intro h n hn l
    apply trivial_of_fill
    intro z hz _ dz
    obtain ⟨w,hw,dw⟩ := h n hn l _ hz dz
    exact ⟨w,hw,positive_reduced hw,dw⟩
  · intro h n hn l z hz dz
    let x : cyc (reduced G) n := ⟨z,⟨hz,grade_reduced hn hz⟩,dz⟩
    have e : cls (reduced G) n x = 0 := (h n hn l).elim _ _
    obtain ⟨w,hw,_,dw⟩ := (cls_zero x).mp e
    exact ⟨w,hw,dw⟩

def pushCycle (f : G →* H) (hf : S ≤ T.comap (push f)) (n : ℕ) : cyc S n →+ cyc T n :=
  ((push f).comp (cyc S n).subtype).codRestrict (cyc T n) (fun z => by
    refine ⟨⟨push_grade f z.property.1.1,hf z.property.1.2⟩,?_⟩
    change diff H (push f z.val) = 0
    rw [← push_diff,AddMonoidHom.mem_ker.mp z.property.2,map_zero])

lemma push_relations (f : G →* H) (hf : S ≤ T.comap (push f)) (n : ℕ) :
    relations S n ≤ (relations T n).comap (pushCycle f hf n) := by
  intro z hz
  change z.val ∈ boundaries S n at hz
  obtain ⟨w,hw,dw⟩ := hz
  change push f z.val ∈ boundaries T n
  exact ⟨push f w,⟨push_grade f hw.1,hf hw.2⟩,by rw [← push_diff,dw]⟩

def onHomology (f : G →* H) (hf : S ≤ T.comap (push f)) (n : ℕ) :
    Homology S n →+ Homology T n :=
  QuotientAddGroup.map _ _ (pushCycle f hf n) (push_relations f hf n)

lemma onHomology_cls (f : G →* H) (hf : S ≤ T.comap (push f)) (z : cyc S n) :
    onHomology f hf n (cls S n z) = cls T n (pushCycle f hf n z) := rfl

end Bar

open Bar

namespace Chart

variable (C : Chart E K Q) {p n : ℕ}

lemma incl_relative : reduced K ≤ ((push C.p).ker).comap (push C.i) := by
  intro z hz
  change push C.p (push C.i z) = 0
  have e : C.p.comp C.i = (1 : K →* Q).comp (1 : K →* K) := by
    apply MonoidHom.ext
    intro x
    exact C.pi x
  rw [push_comp,e,← push_comp,show push (1 : K →* K) z = 0 from hz,map_zero]

def comparison (n : ℕ) : Homology (reduced K) n →+ Homology (push C.p).ker n :=
  onHomology C.i C.incl_relative n

theorem comparison_injective (hp : 0 < p) (h : Vanishes K p) (hc : C.Cutoff) :
    Function.Injective (C.comparison p) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply (AddSubgroup.eq_bot_iff_forall _).mpr
  intro x hx
  obtain ⟨u,rfl⟩ := cls_surj _ _ x
  have e : cls (push C.p).ker p (pushCycle C.i C.incl_relative p u) = 0 := hx
  obtain ⟨w,hw,hs,dw⟩ := (cls_zero _).mp e
  obtain ⟨v,hv,dv⟩ := compact_injective hp h hc (u := u.val) hw hs dw
  exact (cls_zero u).mpr ⟨v,hv,positive_reduced hv,dv⟩

theorem comparison_surjective (hp : 0 < p) (h : Vanishes K p) :
    Function.Surjective (C.comparison p) := by
  intro x
  obtain ⟨z,rfl⟩ := cls_surj _ _ x
  obtain ⟨u,hu,du,w,hw,hs,dw⟩ :=
    C.compact_surjective hp h z.property.1.1 z.property.1.2 z.property.2
  let a : cyc (reduced K) p := ⟨u,⟨hu,grade_reduced hp hu⟩,du⟩
  refine ⟨cls _ _ a,?_⟩
  rw [comparison,onHomology_cls,eq_comm,← sub_eq_zero,← map_sub]
  exact (cls_zero _).mpr ⟨w,hw,hs,dw⟩

theorem compact_trivial (hp : 0 < p) (h : Vanishes K p) (hn : n < p) :
    Subsingleton (Homology (push C.p).ker n) :=
  trivial_of_fill (fun _ hz hs dz => C.compact_vanishing hp h hn hz hs dz)

theorem comparison_bijective (hp : 0 < p) (h : Vanishes K p) (hc : C.Cutoff) (hn : n ≤ p) :
    Function.Bijective (C.comparison n) := by
  rcases hn.eq_or_lt with rfl|l
  · exact ⟨C.comparison_injective hp h hc,C.comparison_surjective hp h⟩
  · have left : Subsingleton (Homology (reduced K) n) := by
      cases n with
      | zero => exact reduced_zero K
      | succ m => exact (vanishes_iff K p).mp h _ (by omega) l
    have right := C.compact_trivial hp h l
    exact ⟨fun _ _ _ => left.elim _ _,fun _ => ⟨0,right.elim _ _⟩⟩

/-- The comparison isomorphism is induced by the actual inclusion.
There are no unspecified maps on homology. -/
def comparisonIso (hp : 0 < p) (h : Vanishes K p) (hc : C.Cutoff) (hn : n ≤ p) :
    Homology (reduced K) n ≃+ Homology (push C.p).ker n :=
  AddEquiv.ofBijective (C.comparison n) (C.comparison_bijective hp h hc hn)

variable {C : Chart E K Q} {Es Qs : J → Type} [∀ j, Group (Es j)] [∀ j, Group (Qs j)]
  {D : ∀ j, Chart (Es j) K (Qs j)} (F : ∀ j, Square C (D j))

lemma original_closed : Closed (original F) := by
  intro z hz
  obtain ⟨hx,hj⟩ := (mem_original F).mp hz
  exact (mem_original F).mpr
    ⟨kernel_closed C.p _ hx,fun j => kernel_closed _ _ (hj j)⟩

theorem selected_trivial (hp : 0 < p) (h : Vanishes K p) (j : J) (hn : n ≤ p) :
    Subsingleton (Homology (original F) n) :=
  trivial_of_fill (fun _ hz hs dz => selected_vanishing hp h F j hn hz hs dz)

end Chart
end

end HaefligerThurston.Tail
