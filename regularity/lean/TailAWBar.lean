import TailAWPrism

/-!
# The Alexander–Whitney homotopy on the bar quotient

The homotopy commutes with products of homomorphisms and therefore
preserves the kernel of the projection that kills the first factor.
-/

namespace HaefligerThurston.Tail

open Refinement Refinement.Tuples Bar

variable {K Q L R G H : Type} [Group K] [Group Q] [Group L] [Group R] [Group G] [Group H]

namespace Bar

lemma relabel_grade (f : G → H) {n : ℕ} {z : Bar G} (hz : z ∈ grade G n) :
    relabel f z ∈ grade H n := by
  apply map_of_span _ hz
  rintro w ⟨xs,l,rfl⟩
  rw [relabel_gen]
  exact gen_grade (by rw [List.length_map,normTuple_length,l])

@[simp] lemma push_id (z : Bar G) : push (MonoidHom.id G) z = z := relabel_id z

def zeroFirst (K Q : Type) [Group K] [Group Q] : K × Q →* K × Q :=
  (1 : K →* K).prodMap (MonoidHom.id Q)

lemma kill_first (z : Bar (K × Q)) :
    push (zeroFirst K Q) z = push (MonoidHom.inr K Q) (Chart.base K Q z) := by
  rw [Chart.base,push_comp]
  rfl

lemma base_kill_first (z : Bar (K × Q)) :
    Chart.base K Q (push (zeroFirst K Q) z) = Chart.base K Q z := by
  rw [Chart.base,push_comp]
  rfl

end Bar

namespace AW

lemma hom_translate (m : ℕ) (g : K × Q) (ts : List (K × Q)) :
    raw _ (hom K Q m (word (ts.map (fun p => p*g)))) = raw _ (hom K Q m (word ts)) := by
  have h := hom_natural m (fun x => x*g.1) (fun y => y*g.2) (word ts)
  have e : Prod.map (fun x => x*g.1) (fun y => y*g.2) = (fun p : K × Q => p * g) := rfl
  rw [e,reindex_word] at h
  rw [← h,raw_translate]

def prismBar (K Q : Type) [Group K] [Group Q] (m : ℕ) : Bar (K × Q) →+ Bar (K × Q) :=
  lift (fun ts => raw _ (hom K Q m (word ts))) (by rw [hom_nil,map_zero])
    (fun _ h => raw_degenerate (hom_degenerate _ (degenerate_word h)))
    (fun ts g => hom_translate m g ts)

lemma prism_gen (m : ℕ) (ts : List (K × Q)) :
    prismBar K Q m (gen ts) = raw _ (hom K Q m (word ts)) := lift_gen _ _ _ _ _

lemma prism_raw (m : ℕ) (z : Raw (K × Q)) :
    prismBar K Q m (raw _ z) = raw _ (hom K Q m z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of ts => exact prism_gen _ _
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

lemma diff_raw (z : Raw G) : diff G (raw G z) = raw G (boundary _ z) := rfl

theorem prism_boundary (m : ℕ) {ts : List (K × Q)} (h : ts.length ≤ m) :
    diff _ (prismBar K Q m (gen ts)) + prismBar K Q m (diff _ (gen ts)) =
      gen ts - raw _ (cuts shuffle ts) := by
  rw [prism_gen,diff_raw,diff_gen,prism_raw,← map_add,homotopy_raw m h,map_sub,Bar.raw_word]
  cases ts with
  | nil => rw [value,Bar.raw_word,gen_nil,cuts_nil,map_zero]
  | cons => rfl

theorem prism_natural (m : ℕ) (f : K →* L) (g : Q →* R) (z : Bar (K × Q)) :
    push (f.prodMap g) (prismBar K Q m z) = prismBar L R m (push (f.prodMap g) z) := by
  obtain ⟨w,rfl⟩ := raw_surj _ z
  rw [prism_raw,push_raw,push_raw,prism_raw]
  exact congrArg (raw _) (hom_natural m f g w)

theorem prism_base (m : ℕ) {z : Bar (K × Q)} (hz : Chart.base K Q z = 0) :
    Chart.base K Q (prismBar K Q m z) = 0 := by
  have h : push (zeroFirst K Q) (prismBar K Q m z) =
      prismBar K Q m (push (zeroFirst K Q) z) :=
    prism_natural m 1 (MonoidHom.id Q) z
  rw [← base_kill_first,h,kill_first,hz,map_zero,map_zero,map_zero]

theorem prism_grade (m : ℕ) {n : ℕ} {z : Bar (K × Q)} (hz : z ∈ grade _ n) :
    prismBar K Q m z ∈ grade _ (n+1) := by
  apply map_of_span _ hz
  rintro w ⟨ts,l,rfl⟩
  rw [prism_gen]
  apply map_words _ (hom_carrier m ts)
  intro us h
  rw [Bar.raw_word]
  exact gen_grade (by rw [h.1,l])

theorem prism_level (m : ℕ) {n : ℕ} {z : Bar (K × Q)}
    (hz : z ∈ level (Chart.second K Q) n) :
    prismBar K Q m z ∈ level (Chart.second K Q) n := by
  apply map_of_span _ hz
  rintro w ⟨ts,l,rfl⟩
  rw [prism_gen]
  apply map_words _ (hom_carrier m ts)
  intro us h
  rw [Bar.raw_word]
  exact gen_level (lt_of_le_of_lt (carrier_base h) l)

end AW

end HaefligerThurston.Tail
