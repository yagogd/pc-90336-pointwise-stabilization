import Arena.TiltMiddle

/-! On an oriented cylinder take a maximum to the right of a fixed
section. The choice of an extremal contact commutes with every period
translation, including translations transverse to the section. -/
namespace Arena.Slope

structure Frame (p q : Nat) (t s : Site) : Prop where
  hp : 0 < p
  hq : 0 < q
  det : determinant t s = 1

def scroll (p q : Nat) (s : Site) (x : Site) (j : Int) : Site :=
  moveBy p q (times j s) x

def score (p q : Nat) (s : Site) (G : Signed) (n k : Int) (x : Site) (j : Int) :=
  k*G (scroll p q s x j) - n*j

structure Peak (p q : Nat) (t s : Site) (G : Signed) (n k : Int) (F : Signed) : Prop where
  upper : ∀ x j, 0 ≤ level p q t x+j → score p q s G n k x j ≤ F x
  hit : ∀ x, ∃ j, 0 ≤ level p q t x+j ∧ score p q s G n k x j = F x

def Contact (p q : Nat) (t s : Site) (G : Signed) (n k : Int) (F : Signed)
    (x : Site) (j : Int) : Prop :=
  0 ≤ level p q t x+j ∧ score p q s G n k x j = F x

structure Extreme (p q : Nat) (t s : Site) (G : Signed) (n k : Int) (F : Signed)
    (e : Int) (J : Signed) : Prop where
  hit : ∀ x, Contact p q t s G n k F x (J x)
  first : ∀ x j, Contact p q t s G n k F x j → e*J x ≤ e*j

variable {b : Field} {G F J : Signed} {p q : Nat} {t s x y : Site} {n k e : Int}

theorem scroll_shift (p q : Nat) (s x : Site) (j : Int) :
    scroll p q s x j = shift x (times j (lattice p q s)) := by
  simp only [scroll,moveBy,lattice,shift,times,Int.mul_assoc]

theorem Frame.expand (fr : Frame p q t s) (i : Site) :
    shift (times (determinant i s) t) (times (determinant t i) s) = i := by
  have hh := fr.det
  have a := congrArg (fun z => i.1*z) hh
  have c := congrArg (fun z => i.2*z) hh
  apply Prod.ext <;> simp only [determinant,times,shift] at a c ⊢ <;> grind

theorem Frame.level_move (fr : Frame p q t s) (x i : Site) :
    level p q t (moveBy p q i x) = level p q t x + determinant t i := by
  rw [level_affine fr.hp fr.hq t,normal_dot]

theorem Frame.level_scroll (fr : Frame p q t s) (x : Site) (j : Int) :
    level p q t (scroll p q s x j) = level p q t x+j := by
  rw [scroll,fr.level_move,← normal_dot,dot_times,normal_dot,fr.det,Int.mul_one]

theorem Frame.cyl_move (fr : Frame p q t s) (cg : Cyl (lattice p q t) G)
    (x i : Site) : G (moveBy p q i x) = G (scroll p q s x (determinant t i)) := by
  conv => lhs; rw [← fr.expand i,shift_comm,move_sum]
  change G (scroll p q t (scroll p q s x (determinant t i)) (determinant i s)) = _
  rw [scroll_shift,cg.multiple]

theorem Frame.cyl_scroll (fr : Frame p q t s) (cg : Cyl (lattice p q t) G)
    (x i : Site) (j : Int) :
    G (scroll p q s (moveBy p q i x) j) = G (scroll p q s x (j+determinant t i)) := by
  have eq : scroll p q s (moveBy p q i x) j = moveBy p q i (scroll p q s x j) := by
    unfold scroll; rw [← move_sum,shift_comm,move_sum]
  rw [eq,fr.cyl_move cg]
  simp only [scroll,times_add,move_sum]

theorem Frame.score_move (fr : Frame p q t s) (cg : Cyl (lattice p q t) G)
    (n k : Int) (x i : Site) (j : Int) :
    score p q s G n k (moveBy p q i x) j =
      score p q s G n k x (j+determinant t i) + n*determinant t i := by
  unfold score; rw [fr.cyl_scroll cg,Int.mul_add]; omega

theorem peak_exists (p q : Nat) (t s : Site) (ug : Upper G) (hn : 0 ≤ n) (hk : 0 < k) :
    ∃ F, Peak p q t s G n k F := by
  obtain ⟨B,hB⟩ := ug
  have ex (x : Site) : ∃ j, 0 ≤ level p q t x+j ∧ ∀ l, 0 ≤ level p q t x+l →
      score p q s G n k x l ≤ score p q s G n k x j := by
    apply intMax (fun j => 0 ≤ level p q t x+j) _ (-level p q t x) (by omega)
      (k*B+n*level p q t x)
    intro l hl
    have := Int.mul_le_mul_of_nonneg_left (hB (scroll p q s x l)) (Int.le_of_lt hk)
    have := Int.mul_nonneg hn hl
    rw [Int.mul_add] at this
    unfold score; omega
  let j := fun x => Classical.choose (ex x)
  have spec := fun x => Classical.choose_spec (ex x)
  exact ⟨fun x => score p q s G n k x (j x),fun x => (spec x).2,
    fun x => ⟨j x,(spec x).1,rfl⟩⟩

theorem Peak.affine (pk : Peak p q t s G n k F) (fr : Frame p q t s)
    (cg : Cyl (lattice p q t) G) : Affine p q (times n (normal t)) F := by
  intro x i
  rw [dot_left,normal_dot]
  obtain ⟨l,hl,el⟩ := pk.hit (moveBy p q i x)
  rw [fr.level_move] at hl
  rw [fr.score_move cg] at el
  have u := pk.upper x (l+determinant t i) (by omega)
  obtain ⟨j,hj,ej⟩ := pk.hit x
  have v := pk.upper (moveBy p q i x) (j-determinant t i) (by rw [fr.level_move]; omega)
  rw [fr.score_move cg,Int.sub_add_cancel] at v
  omega

theorem Peak.extreme (pk : Peak p q t s G n k F) (ug : Upper G) (hk : 0 < k)
    (he : e = 1 ∨ (e = -1 ∧ 0 < n)) : ∃ J, Extreme p q t s G n k F e J := by
  obtain ⟨A,hA⟩ := ug
  have ex (x : Site) : ∃ j, Contact p q t s G n k F x j ∧
      ∀ l, Contact p q t s G n k F x l → e*j ≤ e*l := by
    obtain ⟨i,hi⟩ := pk.hit x
    have bd (l : Int) (hl : Contact p q t s G n k F x l) :
        -(e*l) ≤ (level p q t x).natAbs + (k*A-F x).natAbs := by
      obtain ⟨u,v⟩ := hl
      rcases he with rfl | ⟨rfl,hn⟩
      · omega
      · unfold score at v
        have := Int.mul_le_mul_of_nonneg_left (hA (scroll p q s x l)) (Int.le_of_lt hk)
        have := unscale_le (z:=l) (A:=k*A-F x) hn (by omega)
        omega
    obtain ⟨j,hj,mj⟩ := intMax (Contact p q t s G n k F x) (fun l => -(e*l)) i hi _ bd
    exact ⟨j,hj,fun l hl => by have := mj l hl; omega⟩
  let J := fun x => Classical.choose (ex x)
  have spec := fun x => Classical.choose_spec (ex x)
  exact ⟨J,fun x => (spec x).1,fun x => (spec x).2⟩

theorem Peak.contact_move (pk : Peak p q t s G n k F) (fr : Frame p q t s)
    (cg : Cyl (lattice p q t) G) (x i : Site) (j : Int) :
    Contact p q t s G n k F (moveBy p q i x) j ↔
      Contact p q t s G n k F x (j+determinant t i) := by
  unfold Contact
  rw [fr.level_move,fr.score_move cg,pk.affine fr cg,dot_left,normal_dot]
  omega

theorem Extreme.affine (ex : Extreme p q t s G n k F e J) (pk : Peak p q t s G n k F)
    (fr : Frame p q t s) (cg : Cyl (lattice p q t) G) (he : e = 1 ∨ e = -1) :
    Affine p q (times (-1) (normal t)) J := by
  intro x i
  have h := ex.first x _ ((pk.contact_move fr cg x i _).mp (ex.hit (moveBy p q i x)))
  have g := ex.first (moveBy p q i x) (J x - determinant t i)
    ((pk.contact_move fr cg x i _).mpr (by rw [Int.sub_add_cancel]; exact ex.hit x))
  rw [dot_left,normal_dot]
  rcases he with rfl|rfl <;> omega

end Arena.Slope
