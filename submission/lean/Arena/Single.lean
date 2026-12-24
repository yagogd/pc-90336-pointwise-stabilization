import Arena.Ring
import Arena.ConeEffective
namespace Arena.Single
open ConeMachine

theorem cone_pin (a : Input) (m : Nat) : cone a m m = pin O m := by
  funext x
  by_cases hx : x = O
  · subst x
    have e := (testPeriod_spec a O).mpr (period_zero _)
    rw [cone,ite_eq_left e]; simp [pin,radius,O]
  · have hpos : 1 ≤ radius x := by
      apply Nat.le_of_not_gt
      intro h
      unfold radius at h
      exact hx (by apply Prod.ext <;> simp only [O] <;> omega)
    have h := Nat.mul_le_mul_left m hpos
    rw [Nat.mul_one] at h
    simp [pin,hx,cone,Nat.sub_eq_zero_of_le h]

/-- Every site appears. The offset k may exceed both coordinates. -/
theorem site_surjective (x : Site) : ∃ k i j, site k i j = x := by
  refine ⟨radius x,(x.1+radius x).toNat,(x.2+radius x).toNat,?_⟩
  apply Prod.ext <;> simp only [site,radius] <;> omega

abbrev TestData := Input × Nat × Nat × Nat × Nat × Nat

def test (a : Input) (k i j m t : Nat) : Bool :=
  let d := i+j+t
  let R := k+d
  decide (m < read (grid a m m R t) (i+d) (j+d) + 2*radius (site k i j))

theorem test_spec (a : Input) (k i j m t : Nat) :
    test a k i j m t = true ↔
      m < relax (background a) (pin O m) t (site k i j) + 2*radius (site k i j) := by
  let d := i+j+t
  let R := k+d
  have e : site R (i+d) (j+d) = site k i j := by
    apply Prod.ext <;> simp only [site,R,d] <;> omega
  have h := read_grid a m m R t (i+d) (j+d) (by unfold d; omega) (by unfold d; omega)
    (by unfold R d; omega) (by unfold R d; omega)
  rw [cone_pin,e] at h
  change decide (m < read (grid a m m R t) (i+d) (j+d) + 2*radius (site k i j)) = true ↔ _
  rw [h,decide_eq_true_eq]

theorem test_pr {α : Type} [Primcodable α] {a : α → Input} {k i j m t : α → Nat}
    (ha : Primrec a) (hk : Primrec k) (hi : Primrec i) (hj : Primrec j)
    (hm : Primrec m) (ht : Primrec t) :
    Primrec (fun z => test (a z) (k z) (i z) (j z) (m z) (t z)) := by
  have hd := Primrec.nat_add.comp (Primrec.nat_add.comp hi hj) ht
  have hR := Primrec.nat_add.comp hk hd
  have hg := grid_pr ha hm hm hR ht
  exact (Primrec.nat_lt.comp hm
    (Primrec.nat_add.comp (read_pr hg (Primrec.nat_add.comp hi hd)
      (Primrec.nat_add.comp hj hd))
      (Primrec.nat_mul.comp (Primrec.const 2) (radius_pr hk hi hj)))).decide

def run (z : TestData) :=
  test z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2

theorem run_pr : Primrec run :=
  test_pr Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

theorem criterion (a : Input) : WordExplosive (background a) ↔
    ∃ k i j : Nat, ∀ m : Nat, ∃ t : Nat, run (a,k,i,j,m,t) = true := by
  rw [wordExplosive_iff,one_pin_criterion (background_stable a)]
  simp only [run,test_spec]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨k,i,j,e⟩ := site_surjective x
    exact ⟨k,i,j,by rw [e]; exact h⟩
  · rintro ⟨k,i,j,h⟩
    exact ⟨_,h⟩

theorem effective_characterization : ∃ f : TestData → Bool, Primrec f ∧
    ∀ a, WordExplosive (background a) ↔
      ∃ k i j : Nat, ∀ m : Nat, ∃ t : Nat, f (a,k,i,j,m,t) = true :=
  ⟨run,run_pr,criterion⟩

end Arena.Single
