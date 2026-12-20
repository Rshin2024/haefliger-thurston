import PathsLaunchInspect

/-!
# Data on actual occupied slots

Use the pair of a position tuple and a complete normalized path as
the horizontal slot. The ordinary degree, vertical degree, owners,
kernel tests and gate index can all be read back from this key.
-/

noncomputable section
namespace HaefligerThurston.Paths.Launch
open Fourier Fourier.Graph Smooth Refinement Refinement.Tuples Sheets
open Assembly.Frame
open scoped Diagram Classical

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  {p t k b : ℕ} {D : Localize.Gate ι p t}
  {R : DiagramFilling (Sheets.W ι) p} {C : Localize.Control D R}
  {J : R.Index → List ι} {f : ℕ → ℕ} {s : Schedule}
  {v : k+Paths.reserve p ≤ t} {h : p≤Fintype.card ι}

abbrev KeyAt (R : DiagramFilling (Sheets.W ι) p) := List Pos.Address × Slot R

def owner (q : KeyAt R) : R.Index := q.2.1.owner
def remaining (q : KeyAt R) := p+2-q.1.length
def degree (q : KeyAt R) := remaining q - (Manual.letters ι).wt q.2
def depth (k : ℕ) (q : KeyAt R) := Manual.level p k (remaining q)

structure Valid (C : Localize.Control D R) (J : R.Index → List ι) (s : Schedule)
    (i r m : ℕ) (q : KeyAt R) : Prop where
  tuple : q.1 ≠ []
  length : q.1.length ≤ p+2
  stage : R.stage (owner q)=i
  serials : ∀ u ∈ q.1, Pos.within i r m u
  height : (Manual.letters ι).wt q.2 ≤ remaining q
  permit : (book C J).permit (owner q)
  legal : allowed (R.keep ∘ Vertex.owner)
    ((Manual.letters ι).witness (matrix C) (s.levels R.stage) (space C) (p+1)) q.2
  route : ((book C J).motion D).flies Vertex.owner q.2

def Atom (C : Localize.Control D R) (J : R.Index → List ι) (k : ℕ) (s : Schedule)
    (i r m : ℕ) (q : KeyAt R) (z : Bundle ι) :=
  Valid C J s i r m q ∧ (book C J).token D (depth k q) (owner q) (degree q) z

lemma validate (i r m : ℕ) (q : List Pos.Address × Slice R)
    (e : (program C J k v s h).Term i (p+1) r m q) :
    ∃ j z, Atom C J k s i r m (q.1,j) z ∧ Finsupp.single j z=q.2 := by
  obtain ⟨a,d,u,o,p',z,⟨⟨_,w,f,t,g⟩,act,b⟩,eq⟩ := e
  have e : remaining (R:=R) (q.1,p')=d := by
    change p+2-q.1.length=d
    rw [o.1];omega
  refine ⟨p',z,⟨⟨?_,?_,t,o.2,?_,act,g,f⟩,?_⟩,eq⟩
  · exact List.ne_nil_of_length_pos (by change 0<q.1.length;rw [o.1];omega)
  · change q.1.length≤_;rw [o.1];omega
  · rw [e];exact w
  rw [depth,degree,e];exact b

namespace Output
variable (Y : Output C J k b f v s h)

def radius (_Y : Output C J k b f v s h) := (program C J k v s h).reachCost p
def hits (_Y : Output C J k b f v s h) := (program C J k v s h).hitCost p (b*2^p)
def limit (_Y : Output C J k b f v s h) := (program C J k v s h).cost p (b*2^p) (baseCost C s f)
def value (i : ℕ) (q : KeyAt R) := Y.data i q.1 q.2
def used (i : ℕ) := (Y.data i).uncurry.support

lemma used_iff (i : ℕ) (q : KeyAt R) : q ∈ Y.used i ↔ Y.value i q ≠ 0 :=
  Finsupp.mem_support_iff

lemma all_terms (i : ℕ) (t : Option Pos.Address) :
    Terms (Pos.named (Atom C J k s i Y.radius (Y.limit i)))
      (Pos.Stage.localBill i Y.radius Y.hits (Y.limit i) t)
      (Pos.inspect (Slot R) (Bundle ι) t (Y.data i)) :=
  Pos.inspect_price (Y.cost.local_cost i)
    (validate (v:=v) (h:=h) (s:=s) (C:=C) (J:=J) i Y.radius (Y.limit i)) t

lemma count (i : ℕ) : (Y.used i).card ≤ Y.limit i := by
  have e := Pos.inspect_count (Y.cost.local_cost i)
    (validate (v:=v) (h:=h) (s:=s) (C:=C) (J:=J) i Y.radius (Y.limit i)) none
  have g : ((Y.data i).uncurry.support.filter fun q => Pos.hit none q.1) = Y.used i :=
    Finset.filter_true_of_mem (fun _ _ => trivial)
  rw [g] at e
  exact e

lemma incidence (u : Pos.Address) (S : Finset ℕ) :
    ∑ i ∈ S, ((Y.used i).filter (fun q => u∈q.1)).card ≤ Pos.Stage.globalBill Y.radius Y.hits := by
  apply le_trans _ (Pos.Stage.joint Y.radius Y.hits Y.limit u S)
  apply Finset.sum_le_sum
  intro i _
  have g := Pos.inspect_count (Y.cost.local_cost i)
    (validate (v:=v) (h:=h) (s:=s) (C:=C) (J:=J) i Y.radius (Y.limit i)) (some u)
  have q : ((Y.data i).uncurry.support.filter (fun l => Pos.hit (some u) l.1)) =
      ((Y.used i).filter (fun l => u∈l.1)) := by
    ext l;rw [Finset.mem_filter,Finset.mem_filter];rfl
  rw [q] at g
  exact g

lemma valid {i : ℕ} {q : KeyAt R} (e : q ∈ Y.used i) :
    Valid C J s i Y.radius (Y.limit i) q := by
  obtain ⟨u,r⟩ := q
  have e' := (Y.used_iff i (u,r)).mp e
  have g := Pos.named_entry (Y.all_terms i none) (u,r)
  rw [Pos.inspect_val,ite_eq_left (show Pos.hit none u from trivial)] at g
  exact (Pos.exists_term g e').choose_spec.1

lemma labels {i : ℕ} {q : KeyAt R} (e : q ∈ Y.used i) :
    Terms ((book C J).token D (depth k q) (owner q) (degree q)) Y.hits (Y.value i q) := by
  obtain ⟨u,r⟩ := q
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil u (Y.valid e).tuple
  have g := Pos.named_entry (Y.all_terms i (some w)) (u,r)
  rw [Pos.inspect_val,ite_eq_left (show Pos.hit (some w) u from hw),Pos.Stage.localBill,
    ite_eq_left ((Y.valid e).serials w hw)] at g
  exact g.relax fun _ h => h.2

theorem kernel {i : ℕ} {q : KeyAt R} (e : q ∈ Y.used i) :
    memberOf (J (owner q)) (Y.value i q) :=
  (Y.labels e).mem (kernelAt (J (owner q))) (fun _ h => h.1)

theorem saved {i : ℕ} {q : KeyAt R} (e : q ∈ Y.used i) :
    Terms (Color.Saved D (depth k q) i (C.label (owner q)).walls (degree q))
      (Y.hits*Joint.size ι) (Y.value i q) := by
  have g := Y.valid e
  refine (Y.labels e).map (AddMonoidHom.id _) ?_
  intro z h
  rw [← g.stage];exact h.2

end Output
end HaefligerThurston.Paths.Launch
