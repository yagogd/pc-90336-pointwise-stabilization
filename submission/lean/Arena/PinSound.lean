import Arena.PinActive

/-! A polygon certificate cannot reject a feasible pin assignment.
No assumption on the actual dimension is required for soundness. -/
namespace Arena.Finite
open Arena.Point Arena.Slope Arena.Pinned Arena.Alt

variable {b a : Field} {xs : Table} {g : Signed} {p q J : Nat}

theorem PolygonNo.sound (s : Setting b p q J g) (cert : PolygonNo b p q xs a) :
    ¬ PinPossible b xs a := by
  intro poss
  obtain ⟨V,t,N,cs,A,ns,P,Q,D,L,ms,r,B,setup,gate,inner⟩ := cert
  obtain ⟨f,h,ch⟩ := Trace.challenge s.hp s.hq s.per s.stable s.grad setup gate poss
  obtain ⟨l,mem,U,act⟩ := select_active ch s.per s.stable s.grad setup
  have lim := ch.restricted setup act.selected (by
    intro z mz
    obtain ⟨m,hw⟩ := List.mem_filter.mp mz
    exact (act.wall _ m hw).2.1.imp (fun _ hx => hx.2))
  obtain ⟨w,mw,eq,pass⟩ := ch.enumerate s.per s.stable setup mem lim
  obtain ⟨code,yes⟩ := inner l mem w mw (pass B) (by
    intro z mz
    obtain ⟨m,hw⟩ := List.mem_filter.mp mz
    apply (act.wall _ m hw).2.2
    apply eq.imp
    intro x hx
    rw [hx]
    unfold Trace.marked
    omega)
  exact finalTest_sound s.hp s.hq (Nat.mul_pos s.hp s.hq) s.per
    (inner_pos setup) (inner_pos setup) (inner_uniform setup mem w) yes
    (act.change ch setup mem eq)

#print axioms PolygonNo.sound
end Arena.Finite
