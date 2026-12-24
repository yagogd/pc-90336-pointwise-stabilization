import Arena.FinitePumpEffective
import Arena.FiniteMachine

/-! Effective treatment of nonrectangular presentations. The two
periods may have either orientation and need not be primitive.
A representative carries its physical coordinates and natural height.
On complete, consistent tables the row order and repeated representatives
are immaterial. The conversion never touches the additional chips. -/

namespace Arena.Torus.Skew

open Arena.Finite

abbrev Data := (Site × Site) × Table
abbrev Request := Data × Table

def move (a c y : Site) (i j : Int) : Site :=
  (y.1 + i*a.1 + j*c.1, y.2 + i*a.2 + j*c.2)

def Related (a c x y : Site) : Prop :=
  ∃ i j, x = move a c y i j

def gap (x y : Site) : Site := (x.1-y.1,x.2-y.2)

def same (a c x y : Site) : Bool :=
  let d := (determinant a c).natAbs
  decide ((determinant (gap x y) c).natAbs % d = 0 ∧
    (determinant a (gap x y)).natAbs % d = 0)

def read (u : Data) : Field := fun x =>
  u.2.foldr (fun r k => if same u.1.1 u.1.2 x r.1 then r.2 else k) 0

def side (u : Data) : Nat := (determinant u.1.1 u.1.2).natAbs - 1

def rectify (u : Data) : Input := sample (read u) (side u) (side u)

def query (w : Request) : Query := (rectify w.1,w.2)

structure Presents (u : Data) (b : Field) : Prop where
  independent : determinant u.1.1 u.1.2 ≠ 0
  periodic : ∀ x i j, b (move u.1.1 u.1.2 x i j) = b x
  covers : ∀ x, ∃ t ∈ u.2, Related u.1.1 u.1.2 x t.1
  agrees : ∀ t ∈ u.2, b t.1 = t.2

variable {a c x y : Site} {u : Data} {b : Field}

theorem same_iff (hd : determinant a c ≠ 0) : same a c x y = true ↔ Related a c x y := by
  simp only [same,decide_eq_true_eq,← Nat.dvd_iff_mod_eq_zero,Int.natAbs_dvd_natAbs]
  constructor
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    refine ⟨i,j,Prod.ext ?_ ?_⟩
    · apply Int.eq_of_mul_eq_mul_left hd
      calc
        determinant a c * x.1 =
            determinant a c * y.1 + determinant (gap x y) c*a.1 + determinant a (gap x y)*c.1 := by
          unfold determinant gap
          grind
        _ = determinant a c * (move a c y i j).1 := by rw [hi,hj]; unfold move; grind
    · apply Int.eq_of_mul_eq_mul_left hd
      calc
        determinant a c * x.2 =
            determinant a c * y.2 + determinant (gap x y) c*a.2 + determinant a (gap x y)*c.2 := by
          unfold determinant gap
          grind
        _ = determinant a c * (move a c y i j).2 := by rw [hi,hj]; unfold move; grind
  · rintro ⟨i,j,rfl⟩
    refine ⟨⟨i,?_⟩,⟨j,?_⟩⟩ <;> unfold determinant gap move <;> grind

theorem same_move (hd : determinant a c ≠ 0) (i j : Int) :
    same a c (move a c x i j) y = same a c x y := by
  apply Bool.eq_iff_iff.mpr
  rw [same_iff hd,same_iff hd]
  constructor
  · rintro ⟨m,n,h⟩
    refine ⟨m-i,n-j,?_⟩
    have := congrArg Prod.fst h
    have := congrArg Prod.snd h
    apply Prod.ext <;> simp only [move,Int.sub_mul] at * <;> omega
  · rintro ⟨m,n,rfl⟩
    refine ⟨m+i,n+j,?_⟩
    apply Prod.ext <;> simp only [move,Int.add_mul] <;> omega

theorem read_periodic (hd : determinant u.1.1 u.1.2 ≠ 0) (x : Site) (i j : Int) :
    read u (move u.1.1 u.1.2 x i j) = read u x := by
  simp only [read,same_move hd]

theorem raw_rectify (hd : determinant u.1.1 u.1.2 ≠ 0) : raw (rectify u) = read u := by
  have per := basis_axial (a:=u.1.1) (c:=u.1.2) (read_periodic hd)
  rw [show (determinant u.1.1 u.1.2).natAbs = side u + 1 by unfold side; omega] at per
  exact raw_sample per

theorem Presents.read_eq (h : Presents u b) : read u = b := by
  funext x
  obtain ⟨indep,per,cover,agree⟩ := h
  have hit := cover x
  unfold read
  generalize u.2 = t at agree hit ⊢
  induction t with
  | nil => simp at hit
  | cons r t ih =>
    rw [List.foldr_cons]
    split
    · rename_i yes
      obtain ⟨i,j,rfl⟩ := (same_iff indep).mp yes
      exact (agree r (.head _)).symm.trans (per _ i j).symm
    · rename_i no
      apply ih (fun s m => agree s (.tail _ m))
      obtain ⟨s,m,k⟩ := hit
      rcases List.mem_cons.mp m with rfl|m
      · exact False.elim (no ((same_iff indep).mpr k))
      exact ⟨s,m,k⟩

theorem Presents.raw_eq (h : Presents u b) : raw (rectify u) = b :=
  (raw_rectify h.independent).trans h.read_eq

theorem Presents.background_eq (h : Presents u b) (hb : Stable b) :
    background (rectify u) = b := by
  have st : Stable (raw (rectify u)) := h.raw_eq.symm ▸ hb
  exact (decode_stable st).trans h.raw_eq

theorem Presents.deposit_eq (h : Presents u b) (xs : Table) :
    deposit (raw (query (u,xs)).1) (query (u,xs)).2 = deposit b xs := by
  simp only [query,h.raw_eq]

end Arena.Torus.Skew
