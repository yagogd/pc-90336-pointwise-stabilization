import Arena.TiltTangent

/-! A high value above the comparison line forces all contact offsets
away from the starting section. The additive constant is uniform in
both the physical field and the starting point. -/
namespace Arena.Slope

variable {b : Field} {G F : Signed} {p q D : Nat} {t s x y : Site} {n k : Int}

def RiseBound (b : Field) (p q : Nat) (t s : Site) (D : Nat) (n k : Int) : Prop :=
  ∃ B : Nat, ∀ G, Physical b G → Cyl (lattice p q t) G → SlopeBound G D →
    ∀ x j, 0 ≤ j → k*(G (scroll p q s x j) - G x) ≤ n*j+B

def Pass (b : Field) (p q : Nat) (t : Site) (n k : Int) : Prop :=
  ∃ F, Affine p q (times n (normal t)) F ∧ Room b p q t F n k 1 ∧
    (n = 0 ∨ Room b p q t F n k (-1))

theorem Frame.column (fr : Frame p q t s) (cg : Cyl (lattice p q t) G)
    (x : Site) (j : Int) :
    G (scroll p q s x j) =
      G (shift (repOf p q x) (times (level p q t x+j) (lattice p q s))) := by
  conv => lhs; rw [← move_rep fr.hp fr.hq x,fr.cyl_scroll cg]
  rw [scroll_shift,level,Int.add_comm j]

theorem SlopeBound.translate (bd : SlopeBound G D) (z : Site) :
    SlopeBound (fun x => G (shift x z)) D := fun _ _ e => bd _ _ (adj_shift e z)

theorem Cyl.translate (cg : Cyl t G) (z : Site) : Cyl t (fun x => G (shift x z)) := by
  intro x; dsimp only
  rw [shift_assoc,shift_comm t z,← shift_assoc,cg (shift x z)]

theorem radius_times (j : Int) (s : Site) : radius (times j s) = j.natAbs * radius s := by
  simp only [radius,times,Int.natAbs_mul,Nat.mul_add]

theorem rep_level (hp : 0 < p) (hq : 0 < q) (t x : Site) :
    level p q t (repOf p q x) = 0 := by
  have hh := congrArg (level p q t) (move_rep hp hq x)
  rw [level_affine hp hq t,normal_dot] at hh
  change level p q t (repOf p q x) + level p q t x = level p q t x at hh
  omega

theorem Frame.safe_of_high (fr : Frame p q t s) (hn : 0 ≤ n) (hk : 0 < k) (D : Nat) :
    ∃ B : Nat, ∀ (G F : Signed), Peak p q t s G n k F → Cyl (lattice p q t) G →
      SlopeBound G D → ∀ x j, radius x ≤ p+q → 0 ≤ j →
      n*j+B < k*(G (scroll p q s x j)-G x) → Safe p q t s G n k F := by
  obtain ⟨J,hJ⟩ := (level_affine fr.hp fr.hq t).slope_bound fr.hp fr.hq
  let R := p+q
  let T := lattice p q s
  let A := D*(R+R)
  let C := D*(R+(R+J*radius T))
  refine ⟨k.natAbs*(A+C),?_⟩
  intro G F pk cg bd x j hx hj high u l hu v e
  apply Int.le_of_not_gt; intro bad
  let z := level p q t u + l
  obtain ⟨hz,hit⟩ := hu
  have hz' : z.natAbs ≤ J := by
    have := hJ v u e.symm; dsimp [z]; omega
  have rep : radius (repOf p q u) ≤ R := rep_radius fr.hp fr.hq _
  have small : radius (shift (repOf p q u) (times z T)) ≤ R+J*radius T := by
    apply Nat.le_trans (radius_add _ _)
    rw [radius_times]; exact Nat.add_le_add rep (Nat.mul_le_mul_right _ hz')
  have low : G (scroll p q s u l) ≤ G x + C := by
    rw [fr.column cg]
    have h := bd.close x (shift (repOf p q u) (times z T))
    have r := Nat.le_trans (vec_rad x _) (Nat.add_le_add hx small)
    exact Int.le_trans h (Int.add_le_add_left (Int.ofNat_le.mpr (Nat.mul_le_mul_left D r)) _)
  let a := j - level p q t u
  have above : G (scroll p q s x j) ≤ G (scroll p q s u a) + A := by
    rw [fr.column cg u,show level p q t u+a = j by dsimp [a]; omega,scroll_shift]
    have h := (bd.translate (times j T)).close (repOf p q u) x
    have r := Nat.le_trans (vec_rad _ _) (Nat.add_le_add rep hx)
    exact Int.le_trans h (Int.add_le_add_left (Int.ofNat_le.mpr (Nat.mul_le_mul_left D r)) _)
  have mx := pk.upper u a (by dsimp [a]; omega)
  have hl := Int.mul_le_mul_of_nonneg_left low (Int.le_of_lt hk)
  have ha := Int.mul_le_mul_of_nonneg_left above (Int.le_of_lt hk)
  have nonneg := Int.mul_nonneg hn hz
  have scaled : ((k.natAbs*(A+C):Nat):Int) = k*A + k*C := by
    rw [Int.natCast_mul,Int.natCast_add,Int.natAbs_of_nonneg (Int.le_of_lt hk),Int.mul_add]
  rw [Int.mul_add] at hl ha nonneg
  rw [scaled,Int.mul_sub] at high
  unfold score at hit mx
  have aj : n*a = n*j - n*level p q t u := Int.mul_sub ..
  rw [aj] at mx
  omega

theorem Peak.pass (pk : Peak p q t s G n k F) (fr : Frame p q t s) (per : Axial b p q)
    (pg : Physical b G) (cg : Cyl (lattice p q t) G) (safe : Safe p q t s G n k F)
    (hn : 0 ≤ n) (hk : 0 < k) : Pass b p q t n k := by
  obtain ⟨J,ej⟩ := pk.extreme pg.2 hk (e:=1) (.inl rfl)
  refine ⟨F,pk.affine fr cg,ej.room pk safe fr per cg pg.1 hk hn (.inl rfl),?_⟩
  by_cases e : n = 0
  · exact .inl e
  · have hs : (-1:Int) = 1 ∨ ((-1:Int) = -1 ∧ 0 < n) := by omega
    obtain ⟨L,el⟩ := pk.extreme pg.2 hk hs
    exact .inr (el.room pk safe fr per cg pg.1 hk hn hs)

theorem Frame.rise (fr : Frame p q t s) (per : Axial b p q) (hn : 0 ≤ n) (hk : 0 < k)
    (D : Nat) (no : ¬Pass b p q t n k) : RiseBound b p q t s D n k := by
  obtain ⟨B,hB⟩ := fr.safe_of_high hn hk D
  refine ⟨B,?_⟩
  intro G pg cg bd x j hj
  apply Int.le_of_not_gt; intro high
  let i := cell p q x
  let r := repOf p q x
  let z := lattice p q i
  have pz : Period b z := fun y => per y i.1 i.2
  let H := fun y => G (shift y z)
  have ph : Physical b H := pg.move pz
  have ch : Cyl (lattice p q t) H := cg.translate z
  have dh : SlopeBound H D := bd.translate z
  have eq : shift r z = x := move_rep fr.hp fr.hq _
  have e : H (scroll p q s r j) = G (scroll p q s x j) := by
    dsimp only [H]; rw [scroll_shift,shift_assoc,shift_comm _ z,← shift_assoc,eq,scroll_shift]
  have hi : n*j+B < k*(H (scroll p q s r j)-H r) := by
    rw [e,show H r = G x by dsimp only [H]; rw [eq]]; exact high
  obtain ⟨F,pk⟩ := peak_exists p q t s ph.2 hn hk
  exact no (pk.pass fr per ph ch (hB H F pk ch dh r j (rep_radius fr.hp fr.hq _) hj hi) hn hk)

end Arena.Slope
