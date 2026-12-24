import Arena.AltTraceLoop
import Arena.PointPlanar

/-! Two directions of a run. In the increasing direction a single
lower bound works for the entire family of paths. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {P : Site → Prop} {x y z X Y d : Site}

theorem Run.east (r : Run P X Y x d) :
    ∃ B : Int, ∀ T : Int, ∃ t,
      Reach (fun z => P z ∧ B ≤ projection X z) x t ∧
      T < projection X t ∧ projection Y t = projection Y x := by
  obtain ⟨L,hL⟩ := Planar.finite_path r.path (neg X) (neg X)
  let A (z : Site) := P z ∧ -L ≤ projection X z
  have one : Reach A x (shift x d) := hL.mono (by
    rintro z ⟨a,b,_⟩; rw [projection_neg] at b; exact ⟨a,by omega⟩)
  have fwd := r.forward
  have step (z : Site) (h : A z) : A (shift z d) := by
    refine ⟨(r.inv _).mpr h.1,?_⟩
    rw [projection_shift]; have := h.2; omega
  have many (n : Nat) : ∃ t, Reach A x t ∧ projection X x + n ≤ projection X t ∧
      projection Y t = projection Y x := by
    induction n with
    | zero => exact ⟨x,.base one.start,by omega,rfl⟩
    | succ n ih =>
      obtain ⟨t,c,h,e⟩ := ih
      exact ⟨_,one.trans (translate c d step),by rw [projection_shift]; omega,
        by rw [projection_shift,r.row,e,Int.add_zero]⟩
  refine ⟨-L,fun T => ?_⟩
  obtain ⟨t,c,h,e⟩ := many ((T-projection X x).toNat+1)
  exact ⟨t,c,by omega,e⟩

theorem Run.west (r : Run P X Y x d) (T : Int) :
    ∃ t, Reach P x t ∧ projection X t < T ∧ projection Y t = projection Y x := by
  have back : Run P (neg X) Y x (neg d) := by
    have e (z : Site) : shift (shift z (neg d)) d = z := by
      apply Prod.ext <;> simp only [shift,neg] <;> omega
    have inv : Invariant P (neg d) := by
      intro z; simpa only [e] using (r.inv (shift z (neg d))).symm
    have eq : shift (shift x d) (neg d) = x := by
      apply Prod.ext <;> simp only [shift,neg] <;> omega
    refine ⟨?_,?_,inv,?_⟩
    · simpa only [projection,neg,Int.neg_mul_neg] using r.forward
    · have h := r.row
      simp only [projection,neg,Int.mul_neg] at h ⊢
      omega
    · simpa only [eq] using translate r.path.symm (neg d) (fun z h => (inv z).mpr h)
  obtain ⟨_,many⟩ := back.east
  obtain ⟨t,c,h,e⟩ := many (-T)
  rw [projection_neg] at h
  exact ⟨t,c.mono (fun _ hz => hz.1),by omega,e⟩

theorem ascending (ny : Y ≠ O) : ∃ z, Adj O z ∧ 0 < projection Y z := by
  by_cases a : Y.1 = 0
  · have b : Y.2 ≠ 0 := fun h => ny (Prod.ext a h)
    by_cases c : 0 < Y.2
    · exact ⟨N O,.inr (.inr (.inl rfl)),by simpa [projection,N,O]⟩
    · exact ⟨S O,.inr (.inr (.inr rfl)),by simp [projection,S,O]; omega⟩
  · by_cases c : 0 < Y.1
    · exact ⟨E O,.inl rfl,by simpa [projection,E,O]⟩
    · exact ⟨W O,.inr (.inl rfl),by simp [projection,W,O]; omega⟩

theorem adjacent_step (a : Adj O d) (x : Site) : Adj x (shift x d) := by
  simpa only [O_shift,shift_comm d] using adj_shift a x

end Arena.Alt.Trace
