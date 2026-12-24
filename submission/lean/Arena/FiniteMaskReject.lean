import Arena.FiniteMaskSupply
import Arena.FiniteConeShot
import Arena.PinReject

/-! A finite failed-supply history followed by a repeatable escape,
or a failing relaxation at one specified width. Each certificate has
a finite verifier, even when neither search is promised to succeed. -/

namespace Arena.Finite

open Point

abbrev EscapeCode := List Site × Site × Site × Int × ShootCode
abbrev RejectCode := Nat × EscapeCode

def runTrace (ns : List Site) (p q D : Nat) (c : Signed)
    (A B E : Region) (ms : List Site) (r : Nat) (P : List Site) : List Site × Bool :=
  P.foldr (fun x z => (x::z.1,z.2 && (B x && !(supplyTest ns p q D c A B E ms r z.1 x))))
    ([],true)

def runTest (ns : List Site) (p q D : Nat) (c : Signed)
    (A B E : Region) (ms : List Site) (r : Nat) (P : List Site) : Bool :=
  (runTrace ns p q D c A B E ms r P).2

def guardRead (c : Signed) (B : Region) : Signed := fun x => bif B x then c x else -1

def escapeTest (ns : List Site) (p q D : Nat) (c : Signed)
    (A B E : Region) (ms : List Site) (r : Nat) (w : EscapeCode) : Bool :=
  let X := w.2.1
  let Y := w.2.2.1
  let t := w.2.2.2.1
  runTest ns p q D c A B E ms r w.1 &&
    shootTest (X::Y::ns) p q (D+t.natAbs+1) (coneTable (guardRead c B) X Y t)
      (fun x => decide (x ∈ w.1)) X w.2.2.2.2

def rejectTest (ns : List Site) (p q D : Nat) (c : Signed)
    (A B E : Region) (ms : List Site) (r : Nat) (w : RejectCode) : Bool :=
  escapeTest ns p q D c A B E ms r w.2 || !(relaxTest ns p q D c A B E ms (r+w.1))

variable {ns ms P : List Site} {p q D r : Nat} {c : Signed} {A B E : Region}

theorem runTrace_fst : (runTrace ns p q D c A B E ms r P).1 = P := by
  induction P with
  | nil => rfl
  | cons x P ih => exact congrArg (List.cons x) ih

private theorem flipBit (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

theorem runTest_iff (hp : 0 < p) (hq : 0 < q)
    (hc : Uniform ns p q D c) (ha : Uniform ns p q D A)
    (hb : Uniform ns p q D B) (he : Uniform ns p q D E)
    (sub : ∀ y, E y = true → Exceptions ms r y) :
    runTest ns p q D c A B E ms r P = true ↔
      Exterior.Run c (asSet A) (asSet B) (asSet E) P := by
  induction P with
  | nil => simp [runTest,runTrace,Exterior.Run]
  | cons x P ih =>
    change (runTest ns p q D c A B E ms r P &&
      (B x && !(supplyTest ns p q D c A B E ms r (runTrace ns p q D c A B E ms r P).1 x))) =
      true ↔ _
    rw [Exterior.Run,Bool.and_eq_true,ih,Bool.and_eq_true,flipBit,runTrace_fst,
      supplyTest_iff hp hq hc ha hb he sub]

theorem guardRead_eq (c : Signed) (B : Region) : guardRead c B = Exterior.guard c (asSet B) := by
  funext x
  cases h : B x <;> simp [guardRead,Exterior.guard,asSet,h]

theorem guardRead_uniform (hc : Uniform ns p q D c) (hb : Uniform ns p q D B) :
    Uniform ns p q D (guardRead c B) := by
  intro x y he
  simp only [guardRead,hc x y he,hb x y he]

theorem escapeTest_iff (hp : 0 < p) (hq : 0 < q)
    (hc : Uniform ns p q D c) (ha : Uniform ns p q D A)
    (hb : Uniform ns p q D B) (he : Uniform ns p q D E)
    (sub : ∀ y, E y = true → Exceptions ms r y) :
    Exterior.Escape c (asSet A) (asSet B) (asSet E) ↔
      ∃ w, escapeTest ns p q D c A B E ms r w = true := by
  have aux (P : List Site) (X Y : Site) (t : Int) :
      Shoots (coneTable (Exterior.guard c (asSet B)) X Y t) (fun x => x ∈ P) X ↔
      ∃ s, shootTest (X::Y::ns) p q (D+t.natAbs+1) (coneTable (guardRead c B) X Y t)
        (fun x => decide (x ∈ P)) X s = true := by
    rw [← shootTest_iff hp hq ((guardRead_uniform hc hb).corner X Y t),guardRead_eq]
    simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨P,X,Y,t,run,fire⟩
    obtain ⟨s,hs⟩ := (aux P X Y t).mp fire
    exact ⟨(P,X,Y,t,s),Bool.and_eq_true_iff.mpr
      ⟨(runTest_iff hp hq hc ha hb he sub).mpr run,hs⟩⟩
  · rintro ⟨⟨P,X,Y,t,s⟩,yes⟩
    obtain ⟨run,fire⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨P,X,Y,t,(runTest_iff hp hq hc ha hb he sub).mp run,(aux P X Y t).mpr ⟨s,fire⟩⟩

theorem rejectTest_iff (hp : 0 < p) (hq : 0 < q)
    (hc : Uniform ns p q D c) (ha : Uniform ns p q D A)
    (hb : Uniform ns p q D B) (he : Uniform ns p q D E)
    (sub : ∀ y, E y = true → Exceptions ms r y) :
    Exterior.Reject c (asSet A) (asSet B) (asSet E) ms r ↔
      ∃ w, rejectTest ns p q D c A B E ms r w = true := by
  simp only [Exterior.Reject,escapeTest_iff hp hq hc ha hb he sub,rejectTest,
    Bool.or_eq_true,flipBit,relaxTest_iff hp hq hc ha hb he]
  constructor
  · rintro (⟨w,hw⟩|⟨n,hn⟩)
    · exact ⟨(0,w),.inl hw⟩
    · exact ⟨(n,[],O,O,0,0,O,[],0,0),.inr hn⟩
  · rintro ⟨⟨n,w⟩,hw|hn⟩
    · exact .inl ⟨w,hw⟩
    · exact .inr ⟨n,hn⟩

#print axioms rejectTest_iff

end Arena.Finite
