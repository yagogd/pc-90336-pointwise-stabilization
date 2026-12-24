import Arena.RunPlace
import Arena.FinitePanelRoute

/-! Effective bounded path tests. Each offset path represents one fixed
finite list of points relative to the symbolic starting site. -/
namespace Arena.Runtime

open Arena.Pinned Arena.Finite.Paths

variable {x : Presburger.Env → Site} {P : Site → Prop} {T : Site → Site → Prop}
    {H f : Signed}

/- If an omitted route reaches its target, it already did so at its
starting site. Keep the stationary path, including when n = 0. -/
private theorem discard_routes (n : Nat) (u : Site) (keep : Site → Bool)
    (skip : ∀ a d, keep d ≠ true → T a (shift a d) → T a a) :
    (∃ r ∈ (paths n).filter (fun r => decide (r.1 = O) || keep r.1),
      Allowed P u r ∧ T u (shift u r.1)) ↔ Finds P T n u := by
  rw [finds_iff]
  constructor
  · rintro ⟨r,m,ok⟩
    exact ⟨r,(List.mem_filter.mp m).1,ok⟩
  rintro ⟨r,m,ok,hit⟩
  by_cases k : keep r.1 = true
  · exact ⟨r,List.mem_filter.mpr ⟨m,by simp [k]⟩,ok,hit⟩
  have path : Route P n u (shift u r.1) := route_iff.mpr ⟨r,m,rfl,ok⟩
  refine ⟨stay,List.mem_filter.mpr ⟨stay_mem n,by simp [stay]⟩,stay_iff.mpr path.reach.start,?_⟩
  rw [show stay.1 = O from rfl,shift_O]
  exact skip _ _ k hit

def Place.findsAfter (hx : Place x) (hp : Zone P) (n : Nat)
    (keep : Site → Bool) (skip : ∀ a d, keep d ≠ true → T a (Arena.shift a d) → T a a)
    (ht : ∀ d : Site, Rel (fun ρ => T (x ρ) (Arena.shift (x ρ) d))) :
    Rel (fun ρ => Finds P T n (x ρ)) := by
  let visit (r : PathCode) : Rel (fun ρ => Allowed P (x ρ) r) :=
    (Rel.listAll r.2.eraseDups (fun d => (hx.shift (Place.const d)).zone hp)).congr
      (by intros; simp only [Allowed,List.mem_eraseDups])
  let ps := (paths n).filter (fun r => decide (r.1 = O) || keep r.1)
  let routes := Rel.listAny ps (fun r => (visit r).and (ht r.1))
  exact routes.congr (fun ρ => discard_routes n (x ρ) keep skip)

def Place.finds (hx : Place x) (hp : Zone P) (n : Nat)
    (ht : ∀ d : Site, Rel (fun ρ => T (x ρ) (Arena.shift (x ρ) d))) :
    Rel (fun ρ => Finds P T n (x ρ)) :=
  hx.findsAfter hp n (fun _ => true) (fun _ _ h => False.elim (h rfl)) ht

namespace Panel

def inside (hh : Height H) (hf : Height f) (m : Int) (X Y : Site) (i j : Int) :
    Decidable (Inside H f m X Y i j) := by
  unfold Inside
  apply allSites
  let x := Place.current
  exact ((hh.sub hf).lt (Term.const m)).imp
    (((Term.const i).lt (x.projection X)).and ((Term.const j).lt (x.projection Y)))

def drainStep (hh : Height H) (hf : Height f) (m : Int) (X Y : Site) (M : Int) (n : Nat) :
    Decidable (DrainStep H f m X Y M n) := by
  unfold DrainStep
  apply allSites
  let x := Place.current
  let low : Zone (fun u => H u < f u + m) := hh.lt (hf.add (Term.const m))
  let seek := x.findsAfter low n (T:=fun u v => projection Y v < projection Y u)
    (fun d => decide (projection Y d < 0)) (by
      intro a d no hit
      rw [projection_shift] at hit
      simp only [ne_eq,decide_eq_true_eq] at no
      omega)
    (fun d => (Rel.param (projection Y d < 0)).congr (by
      intro ρ
      rw [projection_shift]
      omega))
  exact low.imp (((x.projection X).le (Term.const M)).and
    (((x.projection Y).le (Term.const M)).or seek))

def spillStep (hh : Height H) (hf : Height f) (m : Int) (X Y : Site)
    (i A L : Int) (n : Nat) : Decidable (SpillStep H f m X Y i A L n) := by
  unfold SpillStep
  apply allSites
  let x := Place.current
  let high := (hf.add (Term.const m)).lt hh
  let zone : Zone (fun u => f u + m < H u ∧ A ≤ projection Y u) :=
    high.and ((Term.const A).le (x.projection Y))
  apply high.imp
  apply ((Term.const L).le (x.projection Y)).imp
  apply x.findsAfter zone n (fun d => decide (projection X d < 0 ∨ 0 < projection Y d))
  · intro a d no hit
    rw [projection_shift X,projection_shift Y] at hit
    simp only [ne_eq,decide_eq_true_eq] at no
    omega
  intro d
  let y := x.shift (Place.const d)
  by_cases up : 0 < projection Y d
  · exact Rel.top.congr (by
      intro ρ
      rw [projection_shift Y]
      exact iff_of_true trivial (.inr (by omega)))
  exact ((y.projection X).le (Term.const i)).congr (by
    intro ρ
    rw [projection_shift Y]
    exact ⟨Or.inl,fun h => h.resolve_right (by omega)⟩)

def crossStep (hh : Height H) (hf : Height f) (m : Int) (X Y : Site)
    (i A L : Int) (n : Nat) : Decidable (CrossStep H f m X Y i A L n) := by
  unfold CrossStep
  apply allSites
  let x := Place.current
  let high := (hf.add (Term.const m)).lt hh
  let zone : Zone (fun u => f u + m < H u ∧ A ≤ projection Y u) :=
    high.and ((Term.const A).le (x.projection Y))
  apply high.imp
  apply ((Term.const L).le (x.projection Y)).imp
  apply x.findsAfter zone n (fun d => decide (projection X d < 0))
  · intro a d no hit
    rw [projection_shift] at hit
    simp only [ne_eq,decide_eq_true_eq] at no
    omega
  intro d
  exact ((x.shift (Place.const d)).projection X).le (Term.const i)

def box (hh : Height H) (hf : Height f) (m : Int) (X Y : Site) (M : Int) :
    Decidable (∀ x, H x < f x + m → projection X x ≤ M ∧ projection Y x ≤ M) := by
  apply allSites
  let x := Place.current
  exact (hh.lt (hf.add (Term.const m))).imp
    (((x.projection X).le (Term.const M)).and ((x.projection Y).le (Term.const M)))

def agree (hh : Height H) (hf : Height f) (m : Int) (X Y : Site) (R : Nat) :
    Decidable (∀ x, Point.Cone X Y R x → H x = f x + m) := by
  apply allSites
  exact (Place.current.cone X Y R).imp (hh.eq (hf.add (Term.const m)))

#print axioms crossStep
#print axioms spillStep
#print axioms drainStep
end Panel
end Arena.Runtime
