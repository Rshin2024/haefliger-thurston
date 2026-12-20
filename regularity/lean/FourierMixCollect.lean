import FourierMixWords

/-!
# Moving bounded old prefixes through the new letters

Only the prefixes are conjugators. They remain actual old words and
do not need their own small-displacement Fourier representatives.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k j K M : ℕ}
  {s : Schedule ι H n} {U : Set (Lifts ι)} {g h : Lifts ι}

def Old (U : Set (Lifts ι)) (K : ℕ) (g : Lifts ι) :=
  ∃ w : List (Lifts ι), w.length ≤ K ∧ (∀ f ∈ w, f∈U) ∧ w.prod = g

def Moved (s : Schedule ι H n) (U : Set (Lifts ι)) (k K : ℕ) (g : Lifts ι) :=
  ∃ a b, Old U K a ∧ Generated s k b ∧ g = a*b*a⁻¹

lemma collect {w : List (Lifts ι)} (hw : ∀ g ∈ w, Letter s U k g)
    {v : List (Lifts ι)} (hv : ∀ g ∈ v, g∈U) (e : v.length+w.length≤K) :
    ∃ (l : List (Lifts ι)) (a : Lifts ι), l.length≤w.length ∧
      (∀ g∈l, Moved s U k K g) ∧ Old U K a ∧ l.prod*a=v.prod*w.prod := by
  induction w generalizing v with
  | nil =>
    exact ⟨[],v.prod,le_rfl,fun _ h => False.elim (List.not_mem_nil h),⟨v,by simpa,
      hv,rfl⟩,by simp⟩
  | cons x w ih =>
    rw [List.length_cons] at e ⊢
    have aux := @ih (fun g hg => hw _ (List.mem_cons_of_mem _ hg))
    rcases hw x (List.mem_cons_self ..) with hx|hx
    · obtain ⟨l,a,hl,hp,ha,h⟩ := @aux (v++[x])
        (fun g h => (List.mem_append.mp h).elim (hv g) (fun e => (List.mem_singleton.mp e).symm ▸ hx))
        (by rw [List.length_append,List.length_singleton];omega)
      exact ⟨l,a,by omega,hp,ha,h.trans (by simp [mul_assoc])⟩
    · obtain ⟨l,a,hl,hp,ha,h⟩ := @aux v hv (by omega)
      refine ⟨(v.prod*x*v.prod⁻¹)::l,a,by rw [List.length_cons];omega,?_,ha,?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl|h
        · exact ⟨v.prod,x,⟨v,by omega,hv,rfl⟩,hx,rfl⟩
        · exact hp _ h
      · rw [List.prod_cons,List.prod_cons,mul_assoc,h]
        simp [mul_assoc]

lemma Word.collect (u : Word s U k K g) :
    ∃ (l : List (Lifts ι)) (a : Lifts ι), l.length≤K ∧
      (∀ g∈l, Moved s U k K g) ∧ Old U K a ∧ l.prod*a=g := by
  obtain ⟨w,hw,hp,rfl⟩ := u
  obtain ⟨l,a,hl,hv,ha,h⟩ := Mix.collect hp (v:=[]) (fun _ h => False.elim (List.not_mem_nil h))
    (by simpa using hw : ([] : List (Lifts ι)).length+w.length≤K)
  exact ⟨l,a,hl.trans hw,hv,ha,by simpa using h⟩

end HaefligerThurston.Fourier.Tower.Mix
