import Arena.AltTraceRim
import Arena.AltTraceTest

/-! Continuation past a verified finite collar. At a flat end the
witness may be raised to the base and replaced by it. At a positive
end the guard prevents any fresh excess beyond the collar. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {b : Field} {V W a G : Signed} {X Y : Site} {r w r' w' B : Nat}

def Border (b : Field) (V : Signed) (X Y : Site) (r w : Nat) : Prop :=
  Guard b V X Y r w ∨
    ∃ a, Physical b a ∧ Cyl X a ∧ (∀ x, a x ≤ V x) ∧
      ∀ x, (r:Int) ≤ projection Y x → V x = a x

def Agrees (V W G : Signed) (Y : Site) (B : Nat) : Prop :=
  ∀ x, (projection Y x).natAbs ≤ B → W x = max (V x) (G x)

theorem Guard.congr (guard : Guard b a X Y r w)
    (eq : ∀ x, (r:Int) ≤ projection Y x → V x = a x) : Guard b V X Y r w := by
  intro G ph cy match' x high
  rw [eq x high]
  apply guard G ph cy _ _ high
  intro y lo hi; rw [← eq _ lo]; exact match' y lo hi

theorem Border.extend (e : Border b V X Y r w) (orth : projection Y X = 0)
    (same : ∀ x, (r:Int) ≤ projection Y x → W x = V x) (phys : Physical b G)
    (cy : Cyl X G) (eq : Agrees V W G Y B) (large : r+w+2*radius Y ≤ B) :
    ∃ h, Physical b h ∧ Cyl X h ∧ ∀ x, ((r:Int) ≤ projection Y x ∨ W x = max (V x) (G x)) →
      W x = max (V x) (h x) := by
  have cmp (x : Site) (lo : (r:Int) ≤ projection Y x) (hi : projection Y x ≤ B) :
      G x ≤ V x := by
    have := eq x (by omega)
    have := same _ lo
    omega
  rcases e with guard|⟨a,pa,ca,low,top⟩
  · have all := guard _ phys cy (fun x lo hi => cmp _ lo (by omega))
    refine ⟨G,phys,cy,?_⟩
    rintro x (h|h)
    · rw [same _ h,Int.max_eq_left (all x h)]
    · exact h
  let h (x : Site) := if projection Y x ≤ (r:Int)+radius Y then max (G x) (a x) else a x
  have mid (x : Site) (lo : (r:Int) ≤ projection Y x) (hi : projection Y x ≤ B) :
      max (G x) (a x) = a x := by
    have := cmp x lo hi
    rw [top x lo] at this
    exact Int.max_eq_right this
  have good : Good b h := (phys.1.join pa.1).cut pa.1 (by
    intro x y he hx hy
    have := projection_step Y he
    have := projection_step Y he.symm
    exact ⟨mid x (by omega) (by omega),mid y (by omega) (by omega)⟩)
  obtain ⟨M,hm⟩ := phys.2
  obtain ⟨L,hl⟩ := pa.2
  refine ⟨h,⟨good,max M L,fun x => by
    have := hm x; have := hl x; unfold h; split <;> omega⟩,?_,?_⟩
  · intro x
    unfold h
    rw [projection_shift,orth,Int.add_zero,cy,ca]
  · intro x ok
    have := low x
    unfold h
    split
    next small =>
      rcases ok with high|m
      · have := same _ high
        have := cmp x high (by omega)
        omega
      · omega
    next large => have := same x (by omega); omega

theorem borders (up : Border b V X Y r w) (down : Border b V X (neg Y) r' w')
    (orth : projection Y X = 0)
    (same : ∀ x, (r:Int) ≤ projection Y x → W x = V x)
    (same' : ∀ x, (r':Int) ≤ projection (neg Y) x → W x = V x)
    (phys : Physical b G) (cy : Cyl X G) (eq : Agrees V W G Y B)
    (large : r+w+2*radius Y ≤ B) (large' : r'+w'+2*radius (neg Y) ≤ B) :
    ∃ h, Physical b h ∧ Cyl X h ∧ ∀ x, W x = max (V x) (h x) := by
  obtain ⟨h,ph,ch,step⟩ := up.extend orth same phys cy eq large
  have start : Agrees V W h (neg Y) B := by
    intro x hx
    rw [projection_neg,Int.natAbs_neg] at hx
    exact step x (.inr (eq x hx))
  obtain ⟨g,pg,cg,done⟩ := down.extend (by rw [projection_neg,orth]; omega) same' ph ch start large'
  refine ⟨g,pg,cg,fun x => done x ?_⟩
  by_cases high : (r':Int) ≤ projection (neg Y) x
  · exact .inl high
  apply Or.inr
  apply step
  rw [projection_neg] at high
  by_cases hi : (r:Int) ≤ projection Y x
  · exact .inl hi
  exact .inr (eq x (by omega))

#print axioms borders
end Arena.Alt.Trace
