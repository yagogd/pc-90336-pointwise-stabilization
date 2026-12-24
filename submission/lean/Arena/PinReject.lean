import Arena.PinEscape

/-! Exact negative certificates. An ordinary finite-width test with
passive sites outside its domain suffices unless there is a repeatable
escape in a full sector. Neither certificate needs a search bound. -/
namespace Arena.Exterior
open Arena.Point Arena.Slope
open Arena.Finite (Exceptions)

def Reject (c : Signed) (A B E : Set) (ms : List Site) (r : Nat) : Prop :=
  Escape c A B E ∨ ∃ n : Nat, ¬ Relax c A B E (Exceptions ms (r+n))

def Chambers (c : Signed) (A B : Set) (ms : List Site) (r : Nat) : Prop :=
  ∃ L : List (Site × Site),
    (∀ e ∈ L, e.1 ∈ ms ∧ e.2 ∈ ms ∧ Chamber c A B e.1 e.2) ∧
    ∀ x, B x → Exceptions ms r x ∨
      ∃ e ∈ L, 0 ≤ projection e.1 x ∧ 0 ≤ projection e.2 x

variable {c : Signed} {A B E T F : Set} {ms : List Site} {x y X Y : Site} {r n : Nat}

theorem wider (h : Exceptions ms r x) (n : Nat) : Exceptions ms (r+n) x := by
  rcases h with low|⟨Y,hy,ne,le⟩
  · exact .inl (by omega)
  · exact .inr ⟨Y,hy,ne,by omega⟩

theorem Reject.sound (no : Reject c A B E ms r)
    (pins : ∀ x, A x → Exceptions ms r x) (sub : ∀ x, E x → Exceptions ms r x) :
    ¬ Change c A B E := by
  rcases no with shot|⟨n,h⟩
  · exact shot.sound
  · exact fun g => h (g.relax (fun z hz => wider (pins z hz) n) (fun z hz => wider (sub z hz) n))

theorem Chambers.confined (fan : Chambers c A B ms r) (no : ¬ Escape c A B E) :
    ∃ n : Nat, ∀ x, Burn c A B E x → Exceptions ms (r+n) x := by
  obtain ⟨L,good,cover⟩ := fan
  let C := Burn c A B E
  let small (e : Site × Site) (n : Nat) := e ∈ L → ∀ x, C x →
    projection e.1 x ≤ n ∨ projection e.2 x ≤ n
  have one (e : Site × Site) : ∃ n, ∀ N ≥ n, small e N := by
    by_cases h : e ∈ L
    · have bounded : ¬ Deep C e.1 e.2 := fun deep => no ((good _ h).2.2.escape deep)
      obtain ⟨R,hr⟩ := Classical.not_forall.mp bounded
      refine ⟨R.natAbs,fun N big _ z hz => ?_⟩
      by_cases le : projection e.1 z ≤ N
      · exact .inl le
      · exact .inr (Int.le_of_not_gt (fun gt => hr ⟨z,hz,by omega,by omega⟩))
    · exact ⟨0,fun _ _ g => False.elim (h g)⟩
  obtain ⟨n,hn⟩ := finite_sync small one L
  refine ⟨n,fun x hx => ?_⟩
  rcases cover _ hx.base with ex|⟨e,he,hx',hy⟩
  · exact wider ex n
  obtain ⟨mx,my,det,_⟩ := good e he
  rcases hn n (Nat.le_refl _) e he he x hx with l|l
  · exact .inr ⟨e.1,mx,det_nz det,by omega⟩
  · exact .inr ⟨e.2,my,det_nz (det_swap det),by omega⟩

theorem Reject.complete (sub : ∀ x, E x → Exceptions ms r x)
    (tail : ValidTail c B) (fan : Chambers c A B ms r) (no : ¬ Change c A B E) :
    Reject c A B E ms r := by
  by_cases small : Bounded B
  · obtain ⟨n,hn⟩ := small
    exact .inr ⟨n,fun h => no (h.full (fun z hz => .inl (by have := hn z hz; omega))
      (fun z hz => wider (sub z hz) n))⟩
  by_cases shot : Escape c A B E
  · exact .inl shot
  obtain ⟨n,hn⟩ := fan.confined shot
  exact .inr ⟨n,fun h => no (h.make tail small hn (fun z hz => wider (sub z hz) n))⟩

#print axioms Reject.sound
#print axioms Reject.complete
end Arena.Exterior
