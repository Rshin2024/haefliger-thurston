import PathsGuideFaces

/-!
# Position splitting without forgetting the marked labels

The old fixed keys include the entire list of arrow symbols. Hence
a finite splitting is required only at one fixed first owner and
vertical degree, with the common marks prescribed at that owner.
-/

noncomputable section
namespace HaefligerThurston.Paths.Guide
open Wall Refinement Refinement.Tuples Pos
open Finsupp (single singleAddHom)
open scoped Classical

variable {I J K A M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N F r d n b c k : ℕ} {p : Key J K} {z : M}
  {T : Motion E I N F} (G : Guide T W) (π : J → I) (keep : J → Prop)
  {lev : J → ℕ} {allowedPath : List J → Prop} {u : Chain J K M}

def key (T : Motion E I N F) (π : J → I) (keep : J → Prop) (lev : J → ℕ)
    (allowedPath : List J → Prop) (k r : ℕ) (p : Key J K) :=
  r≤N ∧ E.wt p≤r ∧ T.flies π p ∧ lev p.1=k ∧ allowed keep allowedPath p

def packet (T : Motion E I N F) (π : J → I) (keep : J → Prop) (lev : J → ℕ)
    (allowedPath : List J → Prop) (g : ℕ → I → ℕ → M → Prop) (k r : ℕ) :=
  Pos.named (fun p z => key T π keep lev allowedPath k r p ∧ g r (π p.1) (r-E.wt p) z)

lemma packet_mem {g : ℕ → I → ℕ → M → Prop} (e : T.flies π p)
    (m : g r (π p.1) d z) (h : E.wt p+d=r) (a : allowed keep allowedPath p) (w : r≤N) :
    packet T π keep lev allowedPath g (lev p.1) r (single p z) :=
  ⟨p,z,⟨⟨w,by omega,e,rfl,a⟩,by rw [show r-E.wt p=d by omega];exact m⟩,rfl⟩

lemma packet_part {g : ℕ → I → ℕ → M → Prop}
    (e : packet T π keep lev allowedPath g k r u) (i : ℕ) :
    band (source lev) i 0 u = if i=k then u else 0 := by
  obtain ⟨p,z,⟨⟨_,_,_,rfl,_⟩,_⟩,rfl⟩ := e
  exact band_single _ _ _ _

lemma packet_legal {g : ℕ → I → ℕ → M → Prop}
    (e : packet T π keep lev allowedPath g k r u) : u ∈ legal K M keep := by
  obtain ⟨p,z,⟨⟨_,_,_,_,m⟩,_⟩,rfl⟩ := e
  exact held_single (i:=p) (P:=fun q => Safe keep (vertices q) ∧ keep (last q)) ⟨m.1,m.2.1⟩ _

lemma packet_grade (e : packet T π keep lev allowedPath G.mark k r u) : u ∈ W.totalGrade E.wt r := by
  obtain ⟨p,z,⟨⟨a,b,_,_,_⟩,t⟩,rfl⟩ := e
  exact W.single_grade (Nat.add_sub_of_le b) (G.grade (by omega) (by omega) t)

lemma packet_relax (e : packet T π keep lev allowedPath G.face k r u) :
    packet T π keep lev allowedPath G.mark k r u := by
  obtain ⟨p,z,⟨t,b⟩,rfl⟩ := e
  exact ⟨p,z,⟨t,G.weaken t.1 ((Nat.sub_le _ _).trans t.1) b⟩,rfl⟩

lemma packet_descend (f : Domain lev allowedPath c)
    (e : packet T π keep lev allowedPath G.mark k (r+1) u) :
    Terms (fun v => ∃ i, Near c k i ∧ packet T π keep lev allowedPath G.face i r v)
      ((2*N+2)*F) (E.boundary W keep u) := by
  obtain ⟨p,z,⟨⟨a,b,g,rfl,t⟩,w⟩,rfl⟩ := e
  apply on_support (G.boundary_one π keep a g w (Nat.add_sub_of_le b))
  rintro _ ⟨q,x,d,v,k,h,rfl⟩
  refine ⟨_,_,rfl,fun y => ?_⟩
  obtain ⟨near,m⟩ := f.boundary t y
  exact ⟨_,near,packet_mem π keep (g:=G.face) v k h m (by omega)⟩

lemma packet_split (lev : J → ℕ) (allowedPath : List J → Prop) (k r : ℕ) :
    Pos.Splits (packet T π keep lev allowedPath G.face k r) (packet T π keep lev allowedPath G.mark k r)
      ((2*N+2)*F) := by
  apply Pos.Splits.columns
  intro p
  by_cases a : r≤N
  · exact ((G.split (i:=π p.1) a ((Nat.sub_le r (E.wt p)).trans a)).where_true
      (key T π keep lev allowedPath k r p)).change (fun _ => id) (fun _ => id)
      (le_mul_of_one_le_left (Nat.zero_le _) (by omega))
  intro U g
  exact ⟨0,fun x hx => (a (g x hx).1.1).elim⟩

def stage (g : Domain lev allowedPath c) : Pos.Stage (Chain J K M) where
  d := E.boundary W keep
  part k := band (source lev) k 0
  reach := c
  fee := (2*N+2)*F
  item := packet T π keep lev allowedPath G.mark
  face := packet T π keep lev allowedPath G.face
  relax _ _ _ h := G.packet_relax π keep h
  exactPart _ _ _ h := packet_part π keep h
  square _ _ _ h := E.boundary_sq W keep (packet_legal π keep h)
  bottom _ _ h := E.boundary_bottom W keep (G.packet_grade π keep h)
  descend _ _ _ h := G.packet_descend π keep g h
  split := G.packet_split π keep lev allowedPath

end HaefligerThurston.Paths.Guide
