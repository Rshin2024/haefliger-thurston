import FirstOrder.GFee
import FirstOrder.GCodec
import TransportCore.PathsPosLift
import TransportCore.PathsPosJoint

/-! # The time complex as a stage for positional correction -/
noncomputable section
namespace HTFirst.Time
open FiniteOrderTools.Placement.Linear FiniteOrderTools.Paths.Pos

private lemma square_V {n : ℕ} {I : Type} (i : ℕ) (x : (X n I).A) :
    d n I (d n I (V i x)) = 0 := by
  rw [d_V,d_V,Model.d_sq,map_zero]

private lemma square_H {n : ℕ} {I : Type} (i : ℕ) (x : (X n I).A) :
    d n I (d n I (H i x)) = 0 := by
  rw [d_H,map_sub,map_sub,d_V,d_V,d_H,Model.d_sq,map_zero,sub_zero,sub_self]

/-- A time cell at stage i has its two endpoints at i and i+1. -/
def stage (n : ℕ) (I : Type) (p : ℕ) : Stage (A n I) where
  d := d n I
  part := part n I
  reach := 1
  fee := p+4
  item := Item p
  face := Item p
  relax _ _ _ e := e
  exactPart i r a h j := by
    rcases h.2 with ⟨T,_,rfl⟩ | ⟨k,_,T,_,rfl⟩
    · exact part_V _ _ _
    · exact part_H _ _ _
  square i r a h := by
    rcases h.2 with ⟨T,_,rfl⟩ | ⟨k,_,T,_,rfl⟩
    · exact square_V _ _
    · exact square_H _ _
  bottom i a h := by
    rcases h.2 with ⟨T,_,rfl⟩ | ⟨k,hk,_⟩
    · rw [vertex T]
      change d n I (V i (Model.red (M := X n I) ((X n I).base 0))) = 0
      rw [Model.red_base,map_zero,map_zero]
    · exact (Nat.succ_ne_zero k hk.symm).elim
  descend := descend p
  split := split p

end HTFirst.Time
