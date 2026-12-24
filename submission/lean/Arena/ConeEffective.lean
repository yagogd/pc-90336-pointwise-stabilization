import Arena.ConeTest
import Arena.Effective

/-!
Primitive-recursive evaluation of coneTrial. Coordinates i,j in [0,2R] stand
for physical sites (i-R,j-R). The live square shrinks by one layer per time
step, so no hypothesis about an artificial boundary is required.
-/

namespace Arena.ConeMachine

def site (R i j : Nat) : Site := ((i:Int)-R,(j:Int)-R)

private theorem push (i R p : Nat) :
    (↑(i + R*p) : Int) = (i:Int) - R + (R:Int) * ↑(p+1) := by
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,Int.mul_add,Int.mul_one]
  omega

theorem bg_shift (a : Input) (R i j : Nat) :
    background a (↑(i + R*a.1), ↑(j + R*a.2.1)) = background a (site R i j) := by
  rw [push,push]
  exact background_axial a (site R i j) R R

theorem bg_pr {α : Type} [Primcodable α] {a : α → Input} {R i j : α → Nat}
    (ha : Primrec a) (hR : Primrec R) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => background (a z) (site (R z) (i z) (j z))) := by
  refine (sample_pr ha (Primrec.nat_add.comp hi (Primrec.nat_mul.comp hR (Primrec.fst.comp ha)))
    (Primrec.nat_add.comp hj (Primrec.nat_mul.comp hR (Primrec.fst.comp (Primrec.snd.comp ha))))).of_eq ?_
  intro z
  exact bg_shift _ _ _ _

private theorem translated (R i j x y : Nat) :
    site R (x+i) (y+j) = shift (x,y) (site R i j) := by
  apply Prod.ext <;> simp only [site,shift] <;> omega

private theorem compare_pr {α : Type} [Primcodable α] {a : α → Input} {R i j x y : α → Nat}
    (ha : Primrec a) (hR : Primrec R) (hi : Primrec i) (hj : Primrec j)
    (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => decide (background (a z) (shift (x z,y z) (site (R z) (i z) (j z))) =
      background (a z) (x z,y z))) := by
  refine ((Primrec.eq.comp
    (bg_pr ha hR (Primrec.nat_add.comp hx hi) (Primrec.nat_add.comp hy hj))
    (sample_pr ha hx hy)).decide).of_eq ?_
  intro z
  rw [translated]

/-- Every residue participates, even if the input periods are not minimal. -/
theorem period_pr {α : Type} [Primcodable α] {a : α → Input} {R i j : α → Nat}
    (ha : Primrec a) (hR : Primrec R) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => testPeriod (a z) (site (R z) (i z) (j z))) := by
  unfold testPeriod
  apply Primrec.list_all (Primrec.list_range.comp (width_pr.comp ha))
  unfold Primrec₂
  apply Primrec.list_all (Primrec.list_range.comp (height_pr.comp (ha.comp Primrec.fst)))
  unfold Primrec₂
  exact compare_pr (ha.comp (Primrec.fst.comp Primrec.fst))
    (hR.comp (Primrec.fst.comp Primrec.fst)) (hi.comp (Primrec.fst.comp Primrec.fst))
    (hj.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem radius_pr {α : Type} [Primcodable α] {R i j : α → Nat}
    (hR : Primrec R) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => radius (site (R z) (i z) (j z))) := by
  refine (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_sub.comp hi hR) (Primrec.nat_sub.comp hR hi))
    (Primrec.nat_add.comp (Primrec.nat_sub.comp hj hR) (Primrec.nat_sub.comp hR hj))).of_eq ?_
  intro z
  simp only [radius,site]
  omega

theorem seed_pr {α : Type} [Primcodable α] {a : α → Input} {T m R i j : α → Nat}
    (ha : Primrec a) (hT : Primrec T) (hm : Primrec m) (hR : Primrec R)
    (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => cone (a z) (T z) (m z) (site (R z) (i z) (j z))) := by
  refine (Primrec.cond (period_pr ha hR hi hj)
    (Primrec.nat_sub.comp hm (Primrec.nat_mul.comp hT (radius_pr hR hi hj)))
    (Primrec.const 0)).of_eq ?_
  intro z
  rw [Bool.cond_eq_ite]
  rfl

abbrev Grid := List (List Nat)
def size (R : Nat) := R + R + 1
def make (R : Nat) (f : Nat → Nat → Nat) : Grid :=
  (List.range (size R)).map (fun i => (List.range (size R)).map (f i))

def read (u : Grid) (i j : Nat) : Nat := (u.getD i []).getD j 0

theorem read_make {R i j : Nat} (hi : i ≤ R+R) (hj : j ≤ R+R) (f : Nat → Nat → Nat) :
    read (make R f) i j = f i j := by
  have bi : i < size R := Nat.lt_succ_of_le hi
  have bj : j < size R := Nat.lt_succ_of_le hj
  simp [read,make,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range bi,List.getElem?_range bj]

theorem make_pr {α : Type} [Primcodable α] {R : α → Nat} {f : α → Nat → Nat → Nat}
    (hR : Primrec R) (hf : Primrec (fun z : (α × Nat) × Nat => f z.1.1 z.1.2 z.2)) :
    Primrec (fun z => make (R z) (f z)) := by
  have hs : Primrec (fun z => size (R z)) :=
    Primrec.succ.comp (Primrec.nat_add.comp hR hR)
  unfold make
  apply Primrec.list_map (Primrec.list_range.comp hs)
  unfold Primrec₂
  apply Primrec.list_map (Primrec.list_range.comp (hs.comp Primrec.fst))
  exact hf

theorem read_pr {α : Type} [Primcodable α] {u : α → Grid} {i j : α → Nat}
    (hu : Primrec u) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => read (u z) (i z) (j z)) :=
  (Primrec.list_getD 0).comp ((Primrec.list_getD ([] : List Nat)).comp hu hi) hj

def repair (b c e w n s : Nat) : Nat :=
  if 4*c+4 ≤ b + (e+w+n+s) then c+1 else c

private theorem repair_pr {α : Type} [Primcodable α] {b c e w n s : α → Nat}
    (hb : Primrec b) (hc : Primrec c) (he : Primrec e) (hw : Primrec w)
    (hn : Primrec n) (hs : Primrec s) :
    Primrec (fun z => repair (b z) (c z) (e z) (w z) (n z) (s z)) :=
  Primrec.ite (Primrec.nat_le.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hc) (Primrec.const 4))
    (Primrec.nat_add.comp hb
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp he hw) hn) hs)))
    (Primrec.succ.comp hc) hc

def initial (a : Input) (T m R : Nat) : Grid :=
  make R (fun i j => cone a T m (site R i j))

def evolve (a : Input) (R : Nat) (u : Grid) : Grid :=
  make R (fun i j => repair (background a (site R i j))
    (read u i j) (read u (i+1) j) (read u (i-1) j) (read u i (j+1)) (read u i (j-1)))

def grid (a : Input) (T m R t : Nat) : Grid :=
  (evolve a R)^[t] (initial a T m R)

theorem initial_pr {α : Type} [Primcodable α] {a : α → Input} {T m R : α → Nat}
    (ha : Primrec a) (hT : Primrec T) (hm : Primrec m) (hR : Primrec R) :
    Primrec (fun z => initial (a z) (T z) (m z) (R z)) := by
  unfold initial
  apply make_pr hR
  exact seed_pr (ha.comp (Primrec.fst.comp Primrec.fst))
    (hT.comp (Primrec.fst.comp Primrec.fst)) (hm.comp (Primrec.fst.comp Primrec.fst))
    (hR.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd

private theorem local_pr {α : Type} [Primcodable α] {a : α → Input} {u : α → Grid}
    {R i j : α → Nat} (ha : Primrec a) (hR : Primrec R) (hu : Primrec u)
    (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => repair (background (a z) (site (R z) (i z) (j z)))
      (read (u z) (i z) (j z))
      (read (u z) (i z+1) (j z)) (read (u z) (i z-1) (j z))
      (read (u z) (i z) (j z+1)) (read (u z) (i z) (j z-1))) :=
  repair_pr (bg_pr ha hR hi hj) (read_pr hu hi hj)
    (read_pr hu (Primrec.succ.comp hi) hj)
    (read_pr hu (Primrec.nat_sub.comp hi (Primrec.const 1)) hj)
    (read_pr hu hi (Primrec.succ.comp hj))
    (read_pr hu hi (Primrec.nat_sub.comp hj (Primrec.const 1)))

theorem evolve_pr {α : Type} [Primcodable α] {a : α → Input} {R : α → Nat} {u : α → Grid}
    (ha : Primrec a) (hR : Primrec R) (hu : Primrec u) :
    Primrec (fun z => evolve (a z) (R z) (u z)) := by
  unfold evolve
  apply make_pr hR
  exact local_pr (ha.comp (Primrec.fst.comp Primrec.fst))
    (hR.comp (Primrec.fst.comp Primrec.fst)) (hu.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem grid_pr {α : Type} [Primcodable α] {a : α → Input} {T m R t : α → Nat}
    (ha : Primrec a) (hT : Primrec T) (hm : Primrec m) (hR : Primrec R) (ht : Primrec t) :
    Primrec (fun z => grid (a z) (T z) (m z) (R z) (t z)) :=
  Primrec.nat_iterate (h := fun z => evolve (a z) (R z)) ht (initial_pr ha hT hm hR)
    (evolve_pr (ha.comp Primrec.fst) (hR.comp Primrec.fst) Primrec.snd)

private theorem grid_succ (a : Input) (T m R t : Nat) :
    grid a T m R (t+1) = evolve a R (grid a T m R t) :=
  Function.iterate_succ_apply' _ _ _

/-- Only the inner square is asserted correct. Its proof uses all four
actual sites in the preceding layer, including the first transition at t=0. -/
theorem read_grid (a : Input) (T m R t i j : Nat)
    (li : t ≤ i) (lj : t ≤ j) (hi : i+t ≤ R+R) (hj : j+t ≤ R+R) :
    read (grid a T m R t) i j =
      relax (background a) (cone a T m) t (site R i j) := by
  induction t generalizing i j with
  | zero =>
    change read (initial a T m R) i j = _
    simp only [Nat.add_zero] at hi hj
    rw [initial,read_make hi hj]
    rfl
  | succ t ih =>
    have e : site R (i+1) j = E (site R i j) := by
      apply Prod.ext <;> simp only [site,E]
      omega
    have w : site R (i-1) j = W (site R i j) := by
      apply Prod.ext <;> simp only [site,W]
      omega
    have n : site R i (j+1) = N (site R i j) := by
      apply Prod.ext <;> simp only [site,N]
      omega
    have s : site R i (j-1) = S (site R i j) := by
      apply Prod.ext <;> simp only [site,S]
      omega
    rw [grid_succ, evolve, read_make (by omega) (by omega)]
    rw [ih i j (by omega) (by omega) (by omega) (by omega),
      ih (i+1) j (by omega) (by omega) (by omega) (by omega),
      ih (i-1) j (by omega) (by omega) (by omega) (by omega),
      ih i (j+1) (by omega) (by omega) (by omega) (by omega),
      ih i (j-1) (by omega) (by omega) (by omega) (by omega), e,w,n,s]
    rfl

def checkCell (u : Grid) (T k m i j : Nat) : Bool := decide (m < read u i j + T*k)

private theorem checkCell_pr {α : Type} [Primcodable α] {u : α → Grid} {T k m i j : α → Nat}
    (hu : Primrec u) (hT : Primrec T) (hk : Primrec k) (hm : Primrec m) (hi : Primrec i)
    (hj : Primrec j) :
    Primrec (fun z => checkCell (u z) (T z) (k z) (m z) (i z) (j z)) :=
  (Primrec.nat_lt.comp hm
    (Primrec.nat_add.comp (read_pr hu hi hj) (Primrec.nat_mul.comp hT hk))).decide

/-- All four queries use the same finite array. When k=0 the four axial
indices collapse onto the center, as in the original list of sites. -/
def trial (a : Input) (T k m t : Nat) : Bool :=
  let R := k+t
  let u := grid a T m R t
  checkCell u T k m (R+k) R &&
   (checkCell u T k m t R &&
    (checkCell u T k m R (R+k) && checkCell u T k m R t))

theorem trial_pr {α : Type} [Primcodable α] {a : α → Input} {T k m t : α → Nat}
    (ha : Primrec a) (hT : Primrec T) (hk : Primrec k) (hm : Primrec m) (ht : Primrec t) :
    Primrec (fun z => trial (a z) (T z) (k z) (m z) (t z)) := by
  have hR := Primrec.nat_add.comp hk ht
  have hg := grid_pr ha hT hm hR ht
  have hi := Primrec.nat_add.comp hR hk
  exact Primrec.and.comp (checkCell_pr hg hT hk hm hi hR)
    (Primrec.and.comp (checkCell_pr hg hT hk hm ht hR)
      (Primrec.and.comp (checkCell_pr hg hT hk hm hR hi) (checkCell_pr hg hT hk hm hR ht)))

theorem trial_eq (a : Input) (T k m t : Nat) : trial a T k m t = coneTrial a T k m t := by
  have e : site (k+t) (k+t+k) (k+t) = ((k:Int),0) := by
    apply Prod.ext <;> simp only [site] <;> omega
  have w : site (k+t) t (k+t) = (-(k:Int),0) := by
    apply Prod.ext <;> simp only [site] <;> omega
  have n : site (k+t) (k+t) (k+t+k) = (0,(k:Int)) := by
    apply Prod.ext <;> simp only [site] <;> omega
  have s : site (k+t) (k+t) t = (0,-(k:Int)) := by
    apply Prod.ext <;> simp only [site] <;> omega
  simp only [trial,checkCell,coneTrial,axialSites,List.all_cons,List.all_nil,Bool.and_true]
  rw [read_grid a T m (k+t) t (k+t+k) (k+t) (by omega) (by omega) (by omega) (by omega),
      read_grid a T m (k+t) t t (k+t) (by omega) (by omega) (by omega) (by omega),
      read_grid a T m (k+t) t (k+t) (k+t+k) (by omega) (by omega) (by omega) (by omega),
      read_grid a T m (k+t) t (k+t) t (by omega) (by omega) (by omega) (by omega), e,w,n,s]

theorem coneTrial_pr {α : Type} [Primcodable α] {a : α → Input} {T k m t : α → Nat}
    (ha : Primrec a) (hT : Primrec T) (hk : Primrec k) (hm : Primrec m) (ht : Primrec t) :
    Primrec (fun z => coneTrial (a z) (T z) (k z) (m z) (t z)) :=
  (trial_pr ha hT hk hm ht).of_eq (fun _ => trial_eq _ _ _ _ _)

end Arena.ConeMachine

namespace Arena

abbrev ConeInput := Input × Nat × Nat × Nat × Nat

theorem coneTrial_primrec : Primrec (fun z : ConeInput =>
    coneTrial z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) :=
  ConeMachine.coneTrial_pr Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

def squareTrial (z : ConeInput) : Bool :=
  coneTrial z.1 z.2.1 (squarePeriod (width z.1) (height z.1) z.2.2.1) z.2.2.2.1 z.2.2.2.2

theorem squareTrial_primrec : Primrec squareTrial :=
  ConeMachine.coneTrial_pr Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (width_pr.comp Primrec.fst)) (height_pr.comp Primrec.fst))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

theorem squareTrial_computable : Computable squareTrial := squareTrial_primrec.to_comp

/-- Only the inner Boolean test is a total algorithm. -/
theorem primitive_cone_criterion :
    ∃ d : ConeInput → Bool, Primrec d ∧ ∀ a : Input,
      WordExplosive (background a) ↔ ∃ T n : Nat, ∀ m : Nat, ∃ t : Nat,
        d (a,T,n,m,t) = true :=
  ⟨squareTrial, squareTrial_primrec, fun a => (wordExplosive_iff _).trans (cone_criterion a)⟩

theorem target_by_cone :
    LevineProblem ↔ ∃ d : Input → Bool, Computable d ∧ ∀ a,
      d a = true ↔ ∃ T n : Nat, ∀ m : Nat, ∃ t : Nat, squareTrial (a,T,n,m,t) = true := by
  rw [target_by_clock]
  simp only [cone_criterion,squareTrial]

end Arena
