import Arena.AltQuota

/-! Half-strip propagation for arbitrary physical quotas. -/
namespace Arena.Alt

variable {p q : Nat} {b : Field} {X Y n : Site} {B : Nat}
    {hp : 0 < p} {hq : 0 < q} {hb : Stable b}

theorem confined_of_delta {rows : Rows p q} {x : Site} {P : Site → Prop}
    (game : (rows.game hp hq).Confined (jump X Y) B (cell hp hq x))
    (start : P x)
    (close : ∀ z, P z → HalfStrip B X Y x z →
      rows.ok (cell hp hq z) (fun e => P (e.act z))) :
    ∀ K : Int, ∃ z, P z ∧ HalfStrip B X Y x z ∧ K ≤ projection X z - projection X x := by
  let L (i : Cell p q) (u : Site) := ∃ z, P z ∧ cell hp hq z = i ∧ delta X Y x z = u
  have closed : (rows.game hp hq).Closed (jump X Y) B L := by
    rintro _ _ ⟨z,hz,rfl,rfl⟩ room
    have pay := close z hz room
    refine rows.mono _ _ _ pay ?_
    intro e he
    exact ⟨e.act z, he, (cell_next hp hq z e).symm, by
      rw [delta_trans X Y x z _,delta_step X Y z (cell hp hq z) e]⟩
  intro K
  obtain ⟨_,_,⟨z,hz,rfl,rfl⟩,room,far⟩ := game L closed ⟨x,start,rfl,delta_same _ _ _⟩ K
  exact ⟨z,hz,room,far⟩

theorem escape_of_confined (per : Axial b p q) {x : Site}
    (game : ((rowsFor hb p q).game hp hq).Confined (jump X Y) B (cell hp hq x)) :
    Escape b B X Y x := by
  intro P start h
  refine confined_of_delta game start ?_
  intro z hz room
  simp only [rowsFor]
  rw [show b (cell hp hq z).val = b z from per.reduce hp hq z]
  exact (quota_at b P z).mpr (h z hz room)

/-- No total front with a backwards normal suffices for a nonempty
periodic set of starting sites. -/
theorem strip_of_noFront (hp : 0 < p) (hq : 0 < q) (hb : Stable b) (per : Axial b p q)
    (no : ∀ n : Site, 0 < n.1 → ¬FullFront b (opposite X Y n)) :
    Strip b p q X Y := by
  obtain ⟨A,⟨i,hi⟩,_,B,force⟩ := Game.confined ((rowsFor hb p q).planar hp hq X Y)
    (noTotal_of_noFront hp hq hb per no)
  exact ⟨fun x => A (cell hp hq x),B,⟨i.val,by simpa only [cell_rep] using hi⟩,
    fun x k => by simp only [cell_move],fun x hx => escape_of_confined per (force _ hx)⟩

/-- Excluding partial half-forts gives every starting site. -/
theorem stripAll_of_noHalfFort (hp : 0 < p) (hq : 0 < q) (hb : Stable b) (per : Axial b p q)
    (no : ∀ n : Site, 0 < n.1 → ¬HalfFort b (opposite X Y n)) :
    StripAll b X Y := by
  have h := noPartial_of_noHalfFort hp hq hb per no
  obtain ⟨A,_,all,B,force⟩ := Game.confined ((rowsFor hb p q).planar hp hq X Y)
    (h.total ⟨cell hp hq O,trivial⟩)
  exact ⟨B,fun x => escape_of_confined per (force _ (all h _))⟩

end Arena.Alt
