import Arena.TiltEnds

/-!
The endpoint 2 is excluded as well: a finite maximal envelope cannot dominate
twice a nonzero integral linear form up to any additive constant.
-/
namespace Arena.Slope

variable {b : Field} {d h : Signed} {a t : Site} {p q D : Nat}

theorem finite_strip (ha : a ≠ O) (R : Nat) (L U : Int) :
    ∃ B, ∀ x, (0 ≤ dot a x ∧ dot a x ≤ (R:Int)) ∧ L ≤ dot (turn a) x ∧
        dot (turn a) x ≤ U → radius x ≤ B := by
  refine ⟨radius a * (R+(L.natAbs+U.natAbs)),fun x hx =>
    transverse_bound ha x ?_ ?_⟩ <;> omega

theorem beyond {T n j : Int} (ht : 0 < T) (hn : (j.natAbs:Int) ≤ n) : j ≤ n*T := by
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ T by omega) (show 0 ≤ n by omega)
  omega

theorem EndCuts.window {M : Nat} (cuts : EndCuts b d a t M)
    (hh : Held b h) (lo : ∀ x, 0 ≤ h x) (ha : a ≠ O) (perp : dot a t = 0)
    (R K : Nat) :
    ∃ n : Nat, K ≤ n ∧ ∀ x, (dot a x).natAbs ≤ R →
      (dot (turn a) x - n*dot (turn a) t).natAbs ≤ radius (turn a) →
      h x + dot a x ≤ d x + M := by
  obtain ⟨n,hn,win⟩ := cuts h hh lo (radius a * (R+radius (turn a))) K
  refine ⟨n,hn,fun x hx hy => ?_⟩
  let z := vec (times n t) x
  have small : radius z ≤ radius a * (R+radius (turn a)) := by
    refine transverse_bound ha z ?_ ?_
    · simpa only [z,dot_vec,dot_times,perp,Int.mul_zero,Int.sub_zero] using hx
    · simpa only [z,dot_vec,dot_times] using hy
  have h0 := win z small
  rw [shift_comm,show shift (times n t) z = x from plus_vec ..] at h0
  simpa only [z,dot_vec,dot_times,perp,Int.mul_zero,Int.sub_zero] using h0

theorem exclude_twice (hb : Stable b) (hd : Cap b d) (grad : GradientBound b D)
    (s : Strip b a t) (C : Int) : ¬ ∀ x, 2 * dot a x ≤ d x + C := by
  intro high
  obtain ⟨M,N,c1,c2⟩ := both_ends hd grad s hb high
  obtain ⟨z,hz⟩ := unbounded_dot s.ne ((M:Int)+N)
  obtain ⟨u,hu,uz⟩ := hd.attains z
  let v : Signed := fun x => max (u x) 0
  have hv : Held b v := hu.join (Held.zero hb)
  have vn (x : Site) : 0 ≤ v x := Int.le_max_right ..
  obtain ⟨A,hA⟩ := hv.1.2
  let j := turn a
  let T := dot j t
  have tp : 0 < T := s.advance
  let R := A.natAbs+C.natAbs+(dot a z).natAbs
  let K := (dot j z).natAbs
  have nperp : dot a (-t.1,-t.2) = 0 := by
    have := s.transverse
    simp only [dot,Int.mul_neg] at this ⊢
    omega
  obtain ⟨r,hr,right⟩ := c1.window hv vn s.ne s.transverse R K
  obtain ⟨l,hl,left⟩ := c2.window hv vn s.ne nperp R K
  have nt : dot j (-t.1,-t.2) = -T := by simp only [T,dot,Int.mul_neg]; omega
  have start : -dot j z ≤ (l:Int) * T :=
    beyond tp (by simp only [Int.natAbs_neg]; unfold K at hl; omega)
  have stop : dot j z ≤ (r:Int) * T :=
    beyond tp (by unfold K at hr; omega)
  let U := fun x => (0 ≤ dot a x ∧ dot a x ≤ (R:Int)) ∧
    -((l:Int)*T) ≤ dot j x ∧ dot j x ≤ (r:Int)*T
  let f : Signed := fun x => v x + dot a x + (-((M:Int)+N))
  have ok : Good b f := (hv.1.1.tilt a).plus _
  have fz : f O ≤ 0 := by simp only [f,hv.2,dot_zero]; omega
  have fin : ∃ B : Nat, ∀ x, U x → radius x ≤ B := finite_strip s.ne R _ _
  have mem : U z := by unfold U R; omega
  have edge (x y : Site) (hx : U x) (e : Adj x y) (hy : ¬ U y) : f y ≤ d y := by
    unfold f
    by_cases low : dot a y < 0
    · have := hd.top _ hv y; omega
    by_cases hi : (R:Int) < dot a y
    · have := high y; have := hA y
      unfold R at hi; omega
    have bound : (dot a y).natAbs ≤ R := by omega
    have near := dot_adj j e
    unfold U at hx hy
    by_cases far : dot j y > (r:Int)*T
    · have check : (dot j y - (r:Int)*T).natAbs ≤ radius j := by omega
      have := right y bound check
      omega
    · have check : (dot (turn a) y - (l:Int)*dot (turn a) (-t.1,-t.2)).natAbs ≤
          radius (turn a) := by
        change (dot j y - (l:Int)*dot j (-t.1,-t.2)).natAbs ≤ radius j
        rw [nt,Int.mul_neg]; omega
      have := left y bound check
      omega
  have h0 := hd.comparison ok fz fin edge mem
  simp only [f,v,uz] at h0
  omega

theorem Good.freedom {f : Signed} (hf : Good b f) (hb : Stable b) (hn : ¬ Explosive b) :
    Local b f := by
  rw [local_iff hb]
  exact fun _ => patch_extension hb hn (fun x _ => hf x)

theorem double_good (hb : Stable b) (a : Site) : Good b (fun x => 2 * dot a x) := by
  intro x
  have h := (((Good.zero hb).tilt a).tilt a) x
  simp only [At] at h ⊢
  omega

/-- A fixed *one-sided* slope, no adjustable amplitude. The same integral
direction may be chosen for the whole family of rank-two periodic tables. -/
theorem ray_criterion (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (hb : Stable b) (ha : a ≠ O) :
    ¬ Explosive b ↔ ∃ C : Int, ∀ x, ∃ f, Held b f ∧ 2 * dot a x ≤ f x + C := by
  constructor
  · intro hn
    have l := (double_good hb a).freedom hb hn
    refine ⟨0,fun x => ?_⟩
    obtain ⟨v,hv,eq⟩ := l (radius x)
    exact ⟨_,hv.hold,by simp [eq O (by simp [O,radius]),eq x (Nat.le_refl _)]⟩
  · rintro ⟨C,all⟩ he
    obtain ⟨D,grad⟩ := (explosive_iff_gradient hp hq per hb).mp he
    obtain ⟨d,hd⟩ := cap_exists hb grad
    obtain ⟨t,s⟩ := strip_exists hp hq per ha
    apply exclude_twice hb hd grad s C
    intro x
    obtain ⟨f,hf,hx⟩ := all x
    exact Int.le_trans hx (Int.add_le_add_right (hd.top _ hf x) _)

theorem double_plane_iff (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (hb : Stable b) (ha : a ≠ O) :
    Local b (fun x => 2 * dot a x) ↔ ¬ Explosive b := by
  constructor
  · intro h
    apply (ray_criterion hp hq per hb ha).mpr
    refine ⟨0,fun x => ?_⟩
    obtain ⟨v,hv,eq⟩ := h (radius x)
    exact ⟨_,hv.hold,by simp [eq O (by simp [O,radius]),eq x (Nat.le_refl _)]⟩
  · exact (double_good hb a).freedom hb

end Arena.Slope
