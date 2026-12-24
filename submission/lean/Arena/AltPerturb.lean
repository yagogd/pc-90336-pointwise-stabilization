import Arena.AltFace
import Arena.AltFront

/-! A rational profile touching actual fields on narrow bands. The
potential on a slow offer is a *single* legal perturbation, shared by
all rows. We do not enumerate active cycles or winding numbers. -/
namespace Arena.Alt
open Arena.Slope

def ActiveRow (b : Field) (F : Signed) (k : Int) (x : Site) (s : Dir → Prop) : Prop :=
  ∃ h : Signed, At b h x ∧
    (∀ y, Adj x y → k * (h y - h x) ≤ F y - F x) ∧
    ∀ e : Dir, k * (h (e.act x) - h x) = F (e.act x) - F x → s e

theorem ActiveRow.mono {b : Field} {F : Signed} {k : Int} {x : Site} {s t : Dir → Prop}
    (h : ActiveRow b F k x s) (add : ∀ e, s e → t e) : ActiveRow b F k x t := by
  obtain ⟨h,hh,fit,mask⟩ := h
  exact ⟨h,hh,fit,fun e a => add e (mask _ a)⟩

theorem Dir.move (e : Dir) (p q : Nat) (i x : Site) :
    e.act (moveBy p q i x) = moveBy p q i (e.act x) := by
  simp only [Dir.act,moveBy,shift]
  apply Prod.ext <;> simp only <;> omega

theorem adj_act {x y : Site} (e : Adj x y) : ∃ d : Dir, y = d.act x := by
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨.east,by simp [Dir.act,Dir.vec,shift,E]⟩
  · exact ⟨.west,by simp [Dir.act,Dir.vec,shift,W,Int.sub_eq_add_neg]⟩
  · exact ⟨.north,by simp [Dir.act,Dir.vec,shift,N]⟩
  · exact ⟨.south,by simp [Dir.act,Dir.vec,shift,S,Int.sub_eq_add_neg]⟩

variable {p q : Nat} {b : Field} {F L : Signed} {v u : Site} {k : Int}
    {X Y n : Site} {x : Site} {s : Dir → Prop}

theorem ActiveRow.back (per : Axial b p q) (aff : Affine p q v F) {i : Site}
    (row : ActiveRow b F k (moveBy p q i x) s) : ActiveRow b F k x s := by
  obtain ⟨h,hh,fit,mask⟩ := row
  refine ⟨fun y => h (moveBy p q i y), ?_, ?_, ?_⟩
  · have hb : b (moveBy p q i x) = b x := per x i.1 i.2
    obtain ⟨e,w,a,c⟩ := move_succ p q i x
    simp only [At,hb,e,w,a,c] at hh
    exact hh
  · intro y edge
    have := fit _ (Point.adj_move edge p q i)
    rw [aff _ i,aff _ i] at this
    dsimp only
    omega
  · intro e he
    apply mask
    simp only [Dir.move,aff _ _]
    dsimp only at he
    omega

theorem active_cell (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (aff : Affine p q v F) (row : ActiveRow b F k x s) :
    ActiveRow b F k (cell hp hq x).val s := by
  exact ActiveRow.back (i:=Slope.cell p q x) per aff (by
    change ActiveRow b F k (moveBy p q (Slope.cell p q x) (repOf p q x)) s
    rw [move_rep hp hq]
    exact row)

theorem affine_limit (hp : 0 < p) (hq : 0 < q) (h : Affine p q u L) :
    ∃ C : Int, 0 < C ∧ ∀ x y, Adj x y → L y - L x ≤ C := by
  obtain ⟨C,hC⟩ := finite_signed_bound L (p+q+1)
  refine ⟨2*(C:Int)+1,by omega,?_⟩
  intro x y he
  obtain ⟨e,rfl⟩ := adj_act he
  let i := Slope.cell p q x
  let r := repOf p q x
  have hr : radius r ≤ p+q := rep_radius hp hq x
  have he' := radius_adj (e.adj r)
  have low := hC r (by unfold Box; unfold radius at hr; omega)
  have high := hC (e.act r) (by unfold Box; unfold radius at hr he'; omega)
  have eq : moveBy p q i r = x := move_rep hp hq x
  conv => lhs; rw [← eq,Dir.move,h _ i,h _ i]
  omega

def joint (F G : Signed) (k d : Int) : Template :=
  fun x y => min ((F y-F x)/k) ((G y-G x)/d)

theorem joint_periodic (aff : Affine p q v F) (ag : Affine p q u L) (k d : Int) :
    TPeriodic p q (joint F L k d) := by
  intro x y i _
  have f : F (moveBy p q i y) - F (moveBy p q i x) = F y - F x := by
    rw [aff,aff]; omega
  have g : L (moveBy p q i y) - L (moveBy p q i x) = L y - L x := by
    rw [ag,ag]; omega
  simp only [joint,f,g]

theorem joint_fits (F G : Signed) {k d : Int} (hk : 0 < k) (hd : 0 < d) :
    Fits (joint F G k d) k F ∧ Fits (joint F G k d) d G := by
  constructor
  · intro x y _
    have := (Int.le_ediv_iff_mul_le hk).mp
      (Int.min_le_left ((F y-F x)/k) ((G y-G x)/d))
    rw [Int.mul_comm] at this
    exact this
  intro x y _
  have := (Int.le_ediv_iff_mul_le hd).mp
    (Int.min_le_right ((F y-F x)/k) ((G y-G x)/d))
  rw [Int.mul_comm] at this
  exact this

theorem joint_valid {C : Int} (hk : 0 < k) (hC : 0 < C)
    (bound : ∀ y, Adj x y → L y-L x ≤ C)
    (row : ActiveRow b F k x (fun e => L (e.act x) ≤ L x)) :
    ValidAt b (joint F (fun a => C*F a - L a) k (C*k)) x := by
  obtain ⟨h,hh,fit,mask⟩ := row
  have le (y : Site) (e : Adj x y) :
      h y - h x ≤ joint F (fun a => C*F a-L a) k (C*k) x y := by
    have f := fit _ e
    unfold joint
    apply Int.le_min.mpr
    refine ⟨(Int.le_ediv_iff_mul_le hk).mpr (by rw [Int.mul_comm]; exact f),
      (Int.le_ediv_iff_mul_le (Int.mul_pos hC hk)).mpr ?_⟩
    rw [Int.mul_comm,Int.mul_assoc]
    dsimp only
    by_cases tight : k*(h y-h x) = F y-F x
    · obtain ⟨dir,rfl⟩ := adj_act e
      have := mask dir tight
      rw [tight,Int.mul_sub]
      omega
    have pay := Int.mul_le_mul_of_nonneg_left (by omega : k*(h y-h x)+1 ≤ F y-F x)
      (Int.le_of_lt hC)
    rw [Int.mul_add,Int.mul_one,Int.mul_sub C (F y) (F x)] at pay
    have := bound y e
    omega
  have := le _ (.inl rfl)
  have := le _ (.inr (.inl rfl))
  have := le _ (.inr (.inr (.inl rfl)))
  have := le _ (.inr (.inr (.inr rfl)))
  unfold ValidAt
  unfold At at hh
  omega

theorem valid_shift {l : Template} (per : Axial b p q) (tp : TPeriodic p q l) (i : Site)
    (ok : ValidAt b l x) : ValidAt b l (moveBy p q i x) := by
  obtain ⟨e,w,n,s⟩ := move_succ p q i x
  have hb : b (moveBy p q i x) = b x := per x i.1 i.2
  rw [ValidAt,hb,e,w,n,s,tp _ _ _ (.inl rfl),tp _ _ _ (.inr (.inl rfl)),
    tp _ _ _ (.inr (.inr (.inl rfl))),tp _ _ _ (.inr (.inr (.inr rfl)))]
  exact ok

end Arena.Alt
