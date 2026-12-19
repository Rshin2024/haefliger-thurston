import AffinePlotTuples
import AffinePlotLift

/-!
# Based vertex maps on normalized bar chains

First normalize a tuple by its last vertex. Any set map on the vertices
then determines an additive map on the quotient. On tuples contained
in a subgroup where it agrees with a homomorphism this also intertwines
the actual bar differential.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Refinement Refinement.Tuples

variable {G H : Type} [Group G] [Group H] {n : ℕ}

def sendRaw (f : G → H) : Raw G →+ Bar H :=
  FreeAbelianGroup.lift (fun l => (translations H).q (simplex ((Tuples.normalize l).map f)))

lemma sendRaw_word (f : G → H) (l : List G) :
    sendRaw f (word l) = (translations H).q (simplex ((Tuples.normalize l).map f)) :=
  FreeAbelianGroup.lift_apply_of _ _

lemma sendRaw_removed (f : G → H) : removed G ≤ (sendRaw f).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z (rfl|h)
  · apply AddMonoidHom.mem_ker.mpr
    rw [sendRaw_word,Tuples.normalize,List.map_nil,List.map_nil,simplex_nil,map_zero]
  · apply (AddSubgroup.closure_le _).mpr _ h
    rintro z ⟨l,hl,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [sendRaw_word,Tuples.normalize,simplex_degenerate ((hl.map _).map _),map_zero]

lemma sendRaw_translate (f : G → H) (g : G) (z : Raw G) :
    sendRaw f (reindex (fun x => x*g) z) = sendRaw f z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change sendRaw f (reindex _ (word l)) = sendRaw f (word l)
    rw [reindex_word,sendRaw_word,sendRaw_word,Tuples.normalize_mul]

def sendNormal (f : G → H) : Normal G →+ Bar H :=
  QuotientAddGroup.lift _ (sendRaw f) (sendRaw_removed f)

lemma sendNormal_relations (f : G → H) : (translations G).relations ≤ (sendNormal f).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨g,z,rfl⟩
  obtain ⟨w,rfl⟩ := Tuples.representative z
  apply AddMonoidHom.mem_ker.mpr
  rw [map_sub,sub_eq_zero]
  exact sendRaw_translate f g w

def send (f : G → H) : Bar G →+ Bar H :=
  QuotientAddGroup.lift _ (sendNormal f) (sendNormal_relations f)

omit [Group G] in
lemma lastD_ofFn (v : Fin (n+1) → G) (g : G) :
    (List.ofFn v).getLastD g = v (Fin.last n) := by
  induction n generalizing g with
  | zero => rw [List.ofFn_succ,List.getLastD_cons]; simp
  | succ n ih => rw [List.ofFn_succ,List.getLastD_cons,ih]; rfl

lemma send_bar (f : G → H) (v : Fin (n+1) → G) :
    send f (bar v) = bar (f ∘ orient v) := by
  change sendRaw f (word (List.ofFn v)) = _
  rw [sendRaw_word,Tuples.normalize,Tuples.last,lastD_ofFn,List.map_ofFn,List.map_ofFn]
  rfl

lemma send_based (f : G → H) {v : Fin (n+1) → G} (h : v (Fin.last n) = 1) :
    send f (bar v) = bar (f ∘ v) := by
  rw [send_bar,orient_fixed h]

lemma send_restricted {K : Subgroup G} (f : G → H) (φ : K →* H)
    (h : ∀ g : K, f g.val = φ g) (v : Fin (n+1) → K) :
    send f (bar (fun i => (v i).val)) = bar (φ ∘ v) := by
  have e : f ∘ orient (fun i => (v i).val) =
      (fun i => (φ ∘ v) i * (φ (v (Fin.last n)))⁻¹) := by
    funext i
    change f (v i * (v (Fin.last n))⁻¹).val = _
    rw [h,map_mul,map_inv]
    rfl
  rw [send_bar,e,bar_translate]

lemma send_restricted_boundary {K : Subgroup G} (f : G → H) (φ : K →* H)
    (h : ∀ g : K, f g.val = φ g) (v : Fin (n+2) → K) :
    barBoundary (send f (bar (fun i => (v i).val))) =
      send f (barBoundary (bar (fun i => (v i).val))) := by
  rw [send_restricted f φ h,bar_boundary,bar_boundary,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,send_restricted f φ h (fun j => v (i.succAbove j))]
  rfl

end HaefligerThurston.AffinePlot.Stairs
