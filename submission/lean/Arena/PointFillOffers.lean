import Arena.PointLift

/-!
Completion of a partial offer when its omitted classes do not wind.
The secondary constraints are solved separately while the primary
offset is shared. Normalizing the height within a connected component
provides exact relative labels for all edges in that component.
-/
namespace Arena.Point

open Arena.Slope

variable {a f g h F G H L R : Signed} {p q : Nat} {n x y z u X Y v : Site}
variable {I P : Site → Prop} {dual : Bool}

def ExactLabels (P : Site → Prop) (p q : Nat) (n : Site) (G : Signed) : Prop :=
  ∀ x y, P x → P y → Adj x y →
    G (repOf p q y) = G (repOf p q x) + (projection n y - projection n x)

theorem exact_labels (hp : 0 < p) (hq : 0 < q) (per : Periodic P p q)
    (thin : Narrow P n) : ∃ G, ExactLabels P p q n G := by
  obtain ⟨D,wd⟩ := thin
  have ex (x : Site) : ∃ m : Int, P x →
      (∀ y, Reach P x y → projection n x - projection n y ≤ m) ∧
      ∃ y, Reach P x y ∧ m = projection n x - projection n y := by
    by_cases px : P x
    · obtain ⟨u,h,best⟩ := intMax (Reach P x) (fun y => projection n x - projection n y)
          x (.base px) D (fun y r => by have := wd _ _ r.symm; omega)
      exact ⟨_,fun _ => ⟨best,u,h,rfl⟩⟩
    · exact ⟨0,fun h => False.elim (px h)⟩
  obtain ⟨G,hG⟩ := Classical.axiomOfChoice ex
  have periodic (x : Site) (px : P x) (i : Site) : G (moveBy p q i x) = G x := by
    obtain ⟨bound,⟨y,h,e⟩⟩ := hG x px
    obtain ⟨bound',⟨z,k,f⟩⟩ := hG _ ((per x i).mpr px)
    have l := bound' _ (h.move per i)
    have r := k.move per (neg i)
    rw [move_back] at r
    have d := bound _ r
    have cancel : projection n (disp p q (neg i)) = - projection n (disp p q i) := by
      simp only [projection,disp,neg,Int.neg_mul,Int.mul_neg]
      omega
    rw [projection_move,projection_move] at l
    rw [projection_move] at f
    rw [projection_move,cancel] at d
    omega
  have reduce (x : Site) (px : P x) : G (repOf p q x) = G x := by
    have e := periodic _ ((per.reduce hp hq x).mpr px) (cell p q x)
    rw [move_rep hp hq] at e
    exact e.symm
  refine ⟨G,?_⟩
  intro x y px py adj
  rw [reduce x px,reduce y py]
  obtain ⟨bound,⟨s,h,e⟩⟩ := hG x px
  obtain ⟨bound',⟨t,k,f⟩⟩ := hG y py
  have a := bound' s (((Reach.base py).step adj.symm px).trans h)
  have d := bound t (((Reach.base px).step adj py).trans k)
  omega

private theorem side_fill (stable : ∀ x, a x ≤ 3) (hp : 0 < p) (hq : 0 < q)
    (nonwind : ¬ Winds (fun x => ¬ Indexed p q I x) p q)
    (height : ExactLabels (fun x => ¬ Indexed p q I x) p q Y G)
    {k : Int} (gap : LabelGap p q Y H G k) (s : SSide a p q X Y I H) :
    SSide a p q X Y (fun _ => True) (piece I H G k) := by
  obtain ⟨L,hL⟩ := s
  obtain ⟨M,hM⟩ := exact_labels hp hq (indexed_per p q I).compl
    (narrow_no_wind hp hq nonwind X)
  refine ⟨piece I L M 0,?_⟩
  intro x _
  by_cases ix : I (repOf p q x)
  · exact (hL x ix).mono (fun y _ h => combine_old (fun _ _ => trivial) ix h)
  · let Q := Allowed p q X Y (fun _ => True) (piece I H G k) (piece I L M 0) x
    have edge (y : Site) (e : Adj x y) : Q y := by
      refine ⟨trivial,?_⟩
      by_cases iy : I (repOf p q y)
      · rw [piece_right ix,piece_left iy]
        have := gap x y e
        exact ⟨Int.le_of_lt this,fun h => False.elim (Int.ne_of_lt this h)⟩
      · rw [piece_right ix,piece_right iy,piece_right ix,piece_right iy]
        have := height x y ix iy e
        have := hM x y ix iy e
        omega
    change a x + (incoming (off Q) x : Int) ≤ 3
    rw [incoming,off_true (edge _ (.inl rfl)),off_true (edge _ (.inr (.inl rfl))),
      off_true (edge _ (.inr (.inr (.inl rfl)))),off_true (edge _ (.inr (.inr (.inr rfl))))]
    simpa using stable x

theorem Offered.fill (offer : Offered a p q X Y dual I) (stable : ∀ x, a x ≤ 3)
    (hp : 0 < p) (hq : 0 < q) (nonwind : ¬ Winds (fun x => ¬ Indexed p q I x) p q) :
    TotalOffer a p q X Y dual := by
  obtain ⟨H,first,last⟩ := offer
  obtain ⟨G,exact'⟩ := exact_labels hp hq (indexed_per p q I).compl
    (narrow_no_wind hp hq nonwind Y)
  obtain ⟨k,gap⟩ := label_gap hp hq Y H G
  exact ⟨_,side_fill stable hp hq nonwind exact' gap first,
    fun h => side_fill stable hp hq nonwind exact' gap (last h)⟩

end Arena.Point
