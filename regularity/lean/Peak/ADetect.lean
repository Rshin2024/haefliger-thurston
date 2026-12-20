import Peak.AExtract
import Peak.AInterface
import Peak.ASum

/-! The finite bar test. The summability request includes the original
letters and their two-fold products, so that every face is summable. -/
noncomputable section
namespace Peak
open scoped Classical

namespace A
variable {d : Shape}

/-- Totalize the map into the controlled group. It is used on controlled letters. -/
def asActor (g : Maps d) : El d := if h : uniformD g then ⟨g, h⟩ else 1

lemma actor_val {g : Maps d} (h : uniformD g) : (asActor g).val = g := by
  rw [asActor, dite_eq_left h]

lemma actor_mul {g h : Maps d} (hg : uniformD g) (hh : uniformD h) :
    asActor (g*h) = asActor g * asActor h := by
  apply Subtype.ext
  change (asActor (g*h)).val = (asActor g).val * (asActor h).val
  rw [actor_val (hg.mul hh), actor_val hg, actor_val hh]

lemma commute {g h : Maps d} (hs : ∀ n x, g n x = x ∨ h n x = x) : g*h = h*g := by
  funext n
  apply Equiv.ext
  intro x
  change g n (h n x) = h n (g n x)
  by_cases e : g n x = x
  · rw [e]
    by_cases e' : h n x = x
    · rw [e', e]
    exact (hs n (h n x)).resolve_right (fun a => e' ((h n).injective a))
  · rw [(hs n x).resolve_left e]
    exact ((hs n (g n x)).resolve_left (fun a => e ((g n).injective a))).symm

lemma actor_face (b : Fin (d.p+1) → Maps d) (hb : ∀ i, uniformD (b i))
    (j : Fin (d.p+2)) :
    asActor ∘ M.face j b = M.face j (asActor ∘ b) := by
  funext i
  simp only [Function.comp_apply, M.face]
  split_ifs
  · rfl
  · exact actor_mul (hb _) (hb _)
  · rfl

def includeProducts (S : Finset (El d)) : Finset (El d) :=
  S ∪ S.biUnion fun g => S.image fun h => g * h

lemma mem_faces {S : Finset (El d)} {b : Fin (d.p+1) → El d}
    (h : ∀ i, b i ∈ S) (j : Fin (d.p+2)) (i : Fin d.p) :
    M.face j b i ∈ includeProducts S := by
  unfold includeProducts M.face
  split_ifs
  · exact Finset.mem_union_left _ (h _)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_, h i.castSucc, Finset.mem_image_of_mem _ (h i.succ)⟩)
  · exact Finset.mem_union_left _ (h _)

end A
open A

theorem gdetect (d : Shape) : GDetect d := by
  intro F f hF hf hs he ht H hH
  let X := asActor ∘ F
  have ha (i : Fin d.p) : flat (forms (X i).val - forms (f i)) := by
    simp only [X, Function.comp_apply, actor_val (hF i)]
    exact he i
  let S := H.image asActor
  obtain ⟨O⟩ := orbit_of_trial hf ha (ht id Filter.tendsto_id) (includeProducts S)
  refine ⟨fun b => cup O (asActor ∘ b), ?_, ?_, ?_⟩
  · intro b hb
    have hu (i) := hH _ (hb i)
    have hm (i) : (asActor ∘ b) i ∈ S := Finset.mem_image_of_mem _ (hb i)
    simp only [actor_face b hu]
    exact cup_face O (asActor ∘ b) (mem_faces hm)
  · intro σ
    have hc (i j) : X i * X j = X j * X i := by
      by_cases hj : i = j
      · rw [hj]
      change asActor (F i) * asActor (F j) = asActor (F j) * asActor (F i)
      rw [← actor_mul (hF i) (hF j), ← actor_mul (hF j) (hF i), A.commute (hs i j hj)]
    exact cup_perm O hc σ
  · rintro b hb ⟨i, hi⟩
    apply cup_zero
    refine ⟨i, ?_⟩
    simpa only [Function.comp_apply, actor_val (hb i)] using hi

end Peak
