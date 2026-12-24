import Arena.AltEndpoint
import Arena.AltCofinal

/-! A finite-window violation of the face bound provides a rational
obstruction on the original rectangular lattice. Neither a real support
point nor a graph of doubly infinite words is needed. -/
namespace Arena.Alt.Face
open Arena.Slope

variable (f : Face) {b : Field} {D C κ : Nat}

theorem endpoint_of_often {c : f.Rates b D} (h : Often (Witness c)) : f.ViolationD c := by
  obtain ⟨i,hi⟩ := h.affine f [c.left,c.right] (shadowBound c) (by
    intro i r hw
    obtain ⟨_,ep,_,_,af,bnd,_⟩ := hw
    exact ⟨by simpa using ep,af,bnd⟩)
  obtain ⟨r,_,hm,ep,lo,up,ag,_,_,F,af,le,hit,pos,neg⟩ := hi 0
  have band : f.BandD b D (fun x => ceil c.den (i.2 x)) := by
    intro n
    obtain ⟨s,hs,_,_,_,_,_,_,real,_⟩ := hi n
    exact real.shrink hs
  have lin (x : Site) : dot (times i.1 f.indexY) x = i.1*dot f.indexY x := by
    simp only [dot,times]; grind
  have ht : dot (times i.1 f.indexY) f.t = c.den*f.m := by rw [lin,indexY_t,hm]; omega
  have hs : dot (times i.1 f.indexY) f.s = i.1 := by rw [lin,indexY_s,Int.mul_one]
  exact ⟨times i.1 f.indexY,F,c.den,c.den_pos,af,ht,by rwa [hs],by rwa [hs],pos,
    Or.inr (Or.inr ⟨hm,rfl,by rwa [hs],i.2,ag,le,hit,band,neg⟩)⟩

theorem violationD_of_falls (per : Axial b f.p f.q) (c : f.Rates b D)
    (drop : f.Falls b D C κ) : f.ViolationD c := by
  obtain ⟨K,ready⟩ := Match.ready f
  apply Classical.byContradiction
  intro no
  apply no
  apply f.endpoint_of_often
  intro n
  obtain ⟨_,_,⟨M⟩⟩ := matched c per drop (K+2*n)
  obtain ⟨pos,neg⟩ := ready (by omega) per M
  obtain ⟨i,hi⟩ := (M.endpoint (r:=n) per (by omega) pos neg).resolve_left no
  exact ⟨i,n,Nat.le_refl _,hi⟩

theorem violation_of_falls (per : Axial b f.p f.q) (c : f.Rates b D)
    (drop : f.Falls b D C κ) : f.Violation c :=
  (f.violationD_of_falls per c drop).forget

#print axioms violationD_of_falls
#print axioms violation_of_falls

end Arena.Alt.Face
