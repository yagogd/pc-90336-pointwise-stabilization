import Arena.TiltChord

/-! The first two independent linked increments are small. The bound
depends only on the two periods, including in the case of a very long
initial chain of collinear increments. -/
namespace Arena.Slope

variable {b : Field} {p q D r : Nat} {s t x y v w a z i e : Site}
  {F H d : Signed} {l : Template} {k c A B : Int}

theorem Within.mono (h : Within v r) (le : r ≤ D) : Within v D :=
  ⟨Nat.le_trans h.1 le,Nat.le_trans h.2 le⟩

theorem Linked.first (h : Linked b p q v) (nv : v ≠ O) :
    ∃ w, w ≠ O ∧ Linked b p q w ∧ Shares b p q O w := by
  induction h with
  | start => exact False.elim (nv rfl)
  | @push z a k l loc pl vl mz hk ma P prev bound ih =>
    by_cases h : ∃ t, P t ≠ O
    · obtain ⟨t,nt⟩ := h; exact ih t nt
    · have eq : P a = O := Classical.byContradiction (fun g => h ⟨a,g⟩)
      have low := bound a
      rw [eq,dot_symm O,dot_zero,Int.mul_zero] at low
      have ha : a = O := Classical.byContradiction (fun n => Int.not_le_of_gt (norm_pos n) low)
      have zero : times k O = a := by simp [ha,times,O]
      have m0 : IntegerCell p q l O := Member.floor (k:=k) (by rwa [zero]) hk
      exact ⟨z,nv,.push loc pl vl mz hk ma P prev bound,_,pl,vl,m0,mz⟩

theorem line_pos_bound (u : Setting b p q D d) (lv : Linked b p q v)
    (nw : w ≠ O) (det : determinant w v = 0)
    (pos : 0 ≤ dot e v) (pw : 0 ≤ dot e w) (bw : dot e w ≤ r) :
    dot e v ≤ (radial p q*r : Nat) := by
  apply Int.le_of_not_gt; intro bad
  have large : 0 < dot e v := by omega
  have lpos : 0 < (radial p q:Int) := by have := radial_pos u.hp u.hq; omega
  have a := (lv.under u).scale (c:=(radial p q : Int)*dot e w) (Int.mul_nonneg (Int.le_of_lt lpos) pw)
  have he : times ((radial p q:Int)*dot e w) v = times (dot e v) (times (radial p q) w) := by
    have hh := congrArg (times (radial p q)) (det_scalar e det)
    apply Prod.ext <;> simp only [times,Prod.mk.injEq] at hh ⊢ <;> grind
  rw [he,Int.mul_one] at a
  have le : (radial p q:Int)*dot e w ≤ dot e v * 1 := by
    have hh := Int.mul_le_mul_of_nonneg_left bw (Int.le_of_lt lpos)
    rw [Int.natCast_mul] at bad; omega
  exact u.no_ray nw (Under.cancel (a.weaken u le) large)

theorem line_abs_bound (u : Setting b p q D d) (lv : Linked b p q v)
    (nw : w ≠ O) (det : determinant w v = 0) (bw : (dot e w).natAbs ≤ r) :
    (dot e v).natAbs ≤ radial p q*r := by
  have part (i : Site) (b : (dot i w).natAbs ≤ r) (pos : 0 ≤ dot i v) :
      dot i v ≤ (radial p q*r : Nat) := by
    by_cases h : 0 ≤ dot i w
    · exact line_pos_bound u lv nw det pos h (by omega)
    · apply line_pos_bound u lv (times_ne (c:=-1) (by decide) nw) _ pos
      · rw [dot_times]; omega
      · rw [dot_times]; omega
      · simp only [determinant,times] at det ⊢; grind
  by_cases h : 0 ≤ dot e v
  · have := part e bw h; omega
  · have := part (times (-1) e) (by rw [dot_left]; omega) (by rw [dot_left]; omega)
    rw [dot_left] at this; omega

theorem Linked.line_box (lv : Linked b p q v) (u : Setting b p q D d)
    (nw : w ≠ O) (det : determinant w v = 0) (bw : Within w r) :
    Within v (radial p q*r) := by
  have a := line_abs_bound (e:=(1,0)) (r:=r) u lv nw det (by simpa [dot] using bw.1)
  have c := line_abs_bound (e:=(0,1)) (r:=r) u lv nw det (by simpa [dot] using bw.2)
  simpa [Within,dot] using And.intro a c

theorem bound_next {x y : Int} {r B : Nat} (hk : 0 < k)
    (h : (k*x-y).natAbs ≤ k.natAbs*B) (small : y.natAbs ≤ k.natAbs*r) :
    x.natAbs ≤ r+B := by
  apply Nat.le_of_mul_le_mul_left _ (Int.natAbs_pos.mpr (Int.ne_of_gt hk))
  rw [← Int.natAbs_mul,Nat.mul_add]; omega

theorem parent_box (P : Site → Site) (bd : ∀ t, Within (P t) r)
    (bound : ∀ t, dot a t ≤ k * dot (P t) t) (hk : 0 < k) : Within a (k.natAbs*r) := by
  have part (i : Site) (c : dot (P i) i ≤ r) : dot a i ≤ (k.natAbs*r:Nat) := by
    rw [Int.natCast_mul,Int.natAbs_of_nonneg (Int.le_of_lt hk)]
    exact Int.le_trans (bound i) (Int.mul_le_mul_of_nonneg_left c (Int.le_of_lt hk))
  have a := part (1,0) (by have := (bd (1,0)).1; simp only [dot,Int.mul_one,Int.mul_zero]; omega)
  have c := part (0,1) (by have := (bd (0,1)).2; simp only [dot,Int.mul_one,Int.mul_zero]; omega)
  have d := part (-1,0) (by have := (bd (-1,0)).1; simp [dot]; omega)
  have e := part (0,-1) (by have := (bd (0,-1)).2; simp [dot]; omega)
  simp only [dot,Int.mul_neg,Int.mul_zero,Int.mul_one] at a c d e
  unfold Within; omega

theorem Linked.second (lv : Linked b p q v) (u : Setting b p q D d)
    (nw : w ≠ O) (bw : Within w (span p q)) (det : determinant w v ≠ 0) :
    ∃ z, Linked b p q z ∧ Within z (smallBox p q) ∧ determinant w z ≠ 0 := by
  induction lv with
  | start => simp [determinant,O] at det
  | @push z a k l loc pl vl mz hk ma P prev bound ih =>
    by_cases h : ∃ t, determinant w (P t) ≠ 0
    · obtain ⟨t,nt⟩ := h; exact ih t nt
    have bd (t : Site) : Within (P t) (radial p q*span p q) :=
      (prev t).line_box u nw (Classical.byContradiction fun g => h ⟨t,g⟩) bw
    obtain ⟨a1,a2⟩ := parent_box P bd bound hk
    obtain ⟨z1,z2⟩ := mz.diameter ma u.hp u.hq vl hk
    exact ⟨_,.push loc pl vl mz hk ma P prev bound,⟨bound_next hk z1 a1,bound_next hk z2 a2⟩,det⟩

theorem HasArea.basis (h : HasArea b p q) (u : Setting b p q D d) :
    ∃ v w, Linked b p q v ∧ Linked b p q w ∧ Within v (smallBox p q) ∧
      Within w (smallBox p q) ∧ determinant v w ≠ 0 := by
  obtain ⟨x,y,hx,hy,e⟩ := h
  obtain ⟨v,nv,lv,sh⟩ := hx.first (by intro eq; simp [eq,O,determinant] at e)
  have box : Within v (span p q) := by simpa [vec,O] using sh.diameter u.hp u.hq
  obtain ⟨z,lz,nz⟩ := HasArea.other (b:=b) (p:=p) (q:=q) (by exact ⟨x,y,hx,hy,e⟩) nv
  obtain ⟨w,lw,bw,g⟩ := lz.second u nv box nz
  exact ⟨v,w,lv,lw,box.mono (by unfold smallBox; omega),bw,g⟩

end Arena.Slope
