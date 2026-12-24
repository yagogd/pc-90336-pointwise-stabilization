import Arena.AltBasis

/-! A rational contact on one sufficiently wide finite band per residue
yields a genuine perturbation of the rational slope. The contact fields
and the heights of the bands may differ between residues. -/
namespace Arena.Alt.Face
open Arena.Slope

variable (f : Face)

def Peak (b : Field) (F : Signed) (k : Int) (Q : Site → Prop)
    (σ : Int) (W : Nat) (x : Site) : Prop :=
  Q x → ∃ (h : Signed) (y : Site) (a T : Int),
    Good b h ∧ repOf f.p f.q y = repOf f.p f.q x ∧ 0 ≤ f.Z y ∧ k*h y = F y + a ∧
    ∀ z, 0 ≤ f.Z z → (f.Y z-f.Y y).natAbs ≤ W →
      k*h z ≤ F z + a ∧ (k*h z = F z + a → Q z → W ≤ f.Z z ∧ -σ*f.Z z ≤ T)

variable {f} {b : Field} {F : Signed} {v x : Site} {k σ : Int}
    {Q : Site → Prop} {W B : Nat}

theorem Peak.mono (h : f.Peak b F k Q σ W x) (le : B ≤ W) : f.Peak b F k Q σ B x := by
  intro qx
  obtain ⟨h,y,a,t,good,r,l,e,hi⟩ := h qx
  refine ⟨h,y,a,t,good,r,l,e,?_⟩
  intro z hz hy
  obtain ⟨h,u⟩ := hi z hz (Nat.le_trans hy le)
  exact ⟨h,fun eq q => ⟨Int.le_trans (by omega : (B:Int) ≤ W) (u eq q).1,(u eq q).2⟩⟩

private theorem strips_to_bands (f : Face) (σ : Int) (hσ : σ = 1 ∨ σ = -1) (B : Nat) :
    ∃ W : Nat, ∀ {b F k Q x}, Point.Periodic Q f.p f.q → f.Peak b F k Q σ W x →
      Trap b f.p f.q F k Q (f.drive σ) f.axisY B x := by
  obtain ⟨R,error⟩ := f.coord_error
  obtain ⟨J,step⟩ := f.coord_step
  let W := B + 2*R + J
  refine ⟨W,?_⟩
  intro b F k Q x qp peak
  by_cases qx : Q x
  · obtain ⟨h,y,a,T,good,rep,lo,touch,zone⟩ := peak qx
    have qy : Q y := by
      have ex (z : Site) : Q (repOf f.p f.q z) ↔ Q z := by
        have := qp (repOf f.p f.q z) (Slope.cell f.p f.q z)
        rw [move_rep f.hp f.hq] at this
        exact this.symm
      rw [← ex y,rep,ex]
      exact qx
    let P (z : Site) := 0 ≤ f.Z z ∧ k*h z = F z + a ∧ -σ*f.Z z ≤ T + J
    have start := (zone _ lo (by omega)).2 touch qy
    refine ⟨y,P,f.area*(T+J)+R,rep,⟨lo,touch,by omega⟩,?_⟩
    intro z pz strip
    obtain ⟨hz,tie,cap⟩ := pz
    have vertical : (f.Y z - f.Y y).natAbs ≤ B + 2*R := by
      have := (error z).2
      have := (error y).2
      unfold HalfStrip at strip
      have hd : f.area * (f.Y z - f.Y y) ≤ ((B:Int)+2*R) := by
        rw [Int.mul_sub]; omega
      have he : f.area * (f.Y y - f.Y z) ≤ ((B:Int)+2*R) := by
        rw [Int.mul_sub]; omega
      have bound {t : Int} (h : f.area*t ≤ ((B:Int)+2*R)) : t ≤ (B:Int)+2*R := by
        by_cases ht : 0 ≤ t
        · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ f.area from f.area_pos) ht
          rw [Int.one_mul] at this
          omega
        omega
      have := bound hd
      have := bound he
      omega
    constructor
    · have hcap := Int.mul_le_mul_of_nonneg_left cap (Int.le_of_lt f.area_pos)
      have := (error z).1
      rw [drive_eq]
      rcases hσ with rfl|rfl <;>
        simp only [Int.neg_one_mul,Int.neg_neg,Int.one_mul,Int.mul_neg] at * <;> omega
    intro qz
    obtain ⟨bottom,top⟩ := (zone z hz (by unfold W; omega)).2 tie qz
    have near (u : Site) (e : Adj z u) : 0 ≤ f.Z u ∧ k*h u ≤ F u + a ∧ -σ*f.Z u ≤ T+J := by
      obtain ⟨a₁,a₂⟩ := step z u e
      have pos : 0 ≤ f.Z u := by unfold W at bottom; omega
      have cmp := (zone u pos (by unfold W; omega)).1
      refine ⟨pos,cmp,?_⟩
      rcases hσ with rfl | rfl <;>
        simp only [Int.neg_one_mul,Int.neg_neg,Int.one_mul] at top ⊢ <;> omega
    refine ⟨h,good z,?_,?_⟩
    · intro u e
      have := (near u e).2.1
      rw [Int.mul_sub]
      omega
    intro e eq
    obtain ⟨l,_,u⟩ := near _ (e.adj z)
    rw [Int.mul_sub] at eq
    exact ⟨l,by omega,u⟩
  exact Trap.empty qx

theorem perturb_width (f : Face) (σ : Int) (hσ : σ = 1 ∨ σ = -1) :
    ∃ W : Nat, ∀ {b : Field} {F : Signed} {v : Site} {k : Int} {Q : Site → Prop},
      Axial b f.p f.q → Affine f.p f.q v F → 0 < k → dot v f.t = k*f.m →
      Point.Periodic Q f.p f.q → (∀ x, f.Peak b F k Q σ W x) →
      f.Perturb b F k Q σ := by
  obtain ⟨B,hB⟩ := from_traps f.hp f.hq (f.drive σ) f.axisY
  obtain ⟨W,hW⟩ := strips_to_bands f σ hσ B
  refine ⟨W,?_⟩
  intro b F v k Q per aff hk ht period peaks
  obtain ⟨n,L,hn,af,row⟩ := hB per aff period (fun x => hW period (peaks x))
  obtain ⟨C,hC,limit⟩ := affine_limit f.hp f.hq af
  let u := fullSlope f.p f.q (direct (f.drive σ) f.axisY n)
  let G (x : Site) := C*F x - L x
  let w := shift (times C v) (times (-1) u)
  have ag : Affine f.p f.q w G := by
    simpa only [w,G,u,Int.neg_one_mul,Int.sub_eq_add_neg] using (aff.scale C).add (af.scale (-1))
  have hd := Int.mul_pos hC hk
  obtain ⟨fit,fit'⟩ := joint_fits F G hk hd
  refine ⟨joint F G k (C*k),w,C*k,joint_periodic aff ag _ _,
    fun x q => joint_valid hk hC (limit x) (row x q),fit,hd,⟨G,ag,fit'⟩,?_⟩
  have eq : σ*(dot w f.t-C*k*f.m) = n.1*f.area := by
    have eval : dot u f.t = -σ*n.1*f.area := f.proj_form n σ
    have e : dot w f.t = C*dot v f.t + (-1)*dot u f.t := by
      simp only [w,dot,shift,times]; grind
    rw [e,eval,ht]
    rcases hσ with rfl|rfl <;> grind
  rw [eq]
  exact Int.mul_pos hn f.area_pos

end Arena.Alt.Face
