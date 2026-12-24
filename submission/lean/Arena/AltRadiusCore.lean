import Arena.TiltSpan
import Arena.AltApprox

/-! Arithmetic data for the uniform radius of linked increments. Only the
two-dimensional case is needed. The test for crossing a chord is kept
separate from its geometric proof. -/
namespace Arena.Alt.Radius
open Arena.Slope

def precision (L C : Nat) :=
  let H := L*C+C
  (2*H)*(2*L*(H+1))+1

def reach (L C : Nat) := (2*L+C+2)*precision L C + C
def bound (L C : Nat) := reach L C + 2*L*(reach L C * precision L C)

def band (L C : Nat) (m : Int) := (2*(L:Int)+C+2)*m+C

structure Data (A : Site → Prop) (Pair : Site → Site → Prop) (L C : Nat) : Prop where
  hL : 0 < L
  hC : 0 < C
  avoid : ∀ {x z u : Site} {a b k : Int}, A x → A z → u ≠ O → 0 ≤ a → 0 ≤ b →
    a+b ≤ k → 0 < k → shift (times a x) (times b z) = times k (times (L:Int) u) → False
  basis : ∃ u v, A u ∧ A v ∧ Within u (L*C+C) ∧ Within v (L*C+C) ∧ determinant u v ≠ 0
  cross : ∀ {x t}, A x → 0 < dot t x → ∃ p q, Pair p q ∧ 0 < dot t p ∧ dot t q ≤ 0
  diameter : ∀ {p q}, Pair p q → Within (vec p q) C
  slide : ∀ {p q}, Pair p q → ∀ u, Pair (shift p (times L u)) (shift q (times L u))
  enter : ∀ {x p q e}, A x → Pair p q → 0 < dot e p → dot e p < dot e x →
    0 < dot e q → dot e q < dot e x → determinant x p * determinant x q < 0 → A p ∧ A q

def rot (x : Site) : Site := (-x.2,x.1)
def inv (x : Site) : Site := (x.2,-x.1)

theorem rot_inv (x : Site) : rot (inv x) = x := by simp [rot,inv]
theorem rot_shift (x y : Site) : rot (shift x y) = shift (rot x) (rot y) := by
  simp only [rot,shift]
  apply Prod.ext <;> simp only <;> omega
theorem rot_scale (a : Int) (x : Site) : rot (times a x) = times a (rot x) := by
  simp [rot,times,Int.mul_neg]
theorem rot_dot (x y : Site) : dot (rot x) (rot y) = dot x y := by
  simp only [rot,dot]; grind
theorem rot_det (x y : Site) : determinant (rot x) (rot y) = determinant x y := by
  simp only [rot,determinant]; grind
theorem inv_box {x : Site} {H : Nat} (h : Within x H) : Within (inv x) H :=
  ⟨h.2,by simpa [inv] using h.1⟩

variable {A : Site → Prop} {Pair : Site → Site → Prop} {L C : Nat}

theorem Data.rotate (g : Data A Pair L C) :
    Data (fun x => A (rot x)) (fun p q => Pair (rot p) (rot q)) L C := by
  refine ⟨g.hL,g.hC,?_,?_,?_,?_,?_,?_⟩
  · intro x z u a b k hx hz ne ha hb le hk eq
    have e := congrArg rot eq
    rw [rot_shift,rot_scale,rot_scale,rot_scale,rot_scale] at e
    apply g.avoid hx hz _ ha hb le hk e
    intro h
    apply ne
    unfold rot O at h
    exact Prod.ext (congrArg Prod.snd h) (by have := congrArg Prod.fst h; simp only [O] at this ⊢; omega)
  · obtain ⟨u,v,hu,hv,bu,bv,ne⟩ := g.basis
    refine ⟨inv u,inv v,by simpa [rot_inv],by simpa [rot_inv],inv_box bu,inv_box bv,?_⟩
    rwa [←rot_det,rot_inv,rot_inv]
  · intro x t hx test
    obtain ⟨p,q,hp,up,lo⟩ := g.cross (t:=rot t) hx (by rwa [rot_dot])
    refine ⟨inv p,inv q,by simpa [rot_inv],?_,?_⟩
    · rwa [←rot_dot,rot_inv]
    · rwa [←rot_dot,rot_inv]
  · intro p q hp
    have h := g.diameter hp
    simp only [Within,rot,vec] at h ⊢
    omega
  · intro p q hp u
    rw [rot_shift,rot_shift,rot_scale]
    exact g.slide hp _
  intro x p q e hx hp a b c d s
  apply g.enter (e:=rot e) hx hp
  · rwa [rot_dot]
  · rwa [rot_dot,rot_dot]
  · rwa [rot_dot]
  · rwa [rot_dot,rot_dot]
  · rwa [rot_det,rot_det]

theorem band_reach (L C : Nat) : band L C (precision L C) = (reach L C : Int) := by
  simp only [reach,band,Int.natCast_mul,Int.natCast_add]; rfl

theorem band_mono {m n : Int} (L C : Nat) (h : m ≤ n) : band L C m ≤ band L C n := by
  unfold band
  have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(L:Int)+C+2 by omega)
  omega

end Arena.Alt.Radius
