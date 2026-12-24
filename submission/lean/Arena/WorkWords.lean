import Arena.PinFinite
import Arena.Words

/-!
Finite total activity on the infinite plane. For arbitrary nonnegative
inputs it has two equivalent witnesses, a legal stabilizing word and a
finitely supported supersolution. No periodicity is used.
-/

namespace Arena.Work
open Slope

def FiniteWork (a : Field) : Prop :=
  ∃ K : Nat, ∀ w, Legal a w → w.length ≤ K

def Small (u : Field) := Exterior.Bounded (fun x => 0 < u x)

def Certificate (a : Field) := ∃ v, Stabilizer a v ∧ Small v

variable {a u v : Field}

theorem bounded_list (l : List Site) : Exterior.Bounded (fun x => x ∈ l) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨R,hr⟩ := ih
    refine ⟨max (radius x) R,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | mem
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (hr z mem) (Nat.le_max_right ..)

theorem longest (h : FiniteWork a) : ∃ w, Legal a w ∧ Stable (chips a w) := by
  obtain ⟨K,bound⟩ := h
  obtain ⟨w,hw,top⟩ := intMax (Legal a) (fun u => u.length) [] .nil K
    (fun u hu => Int.ofNat_le.mpr (bound u hu))
  refine ⟨w,hw,fun x => Nat.le_of_not_gt (fun gt => ?_)⟩
  have more := top _ (hw.snoc gt)
  simp at more
  omega

theorem certificate_of_word (w : List Site) (h : Legal a w) (stable : Stable (chips a w)) :
    Certificate a := by
  obtain ⟨R,hr⟩ := bounded_list w
  refine ⟨visits w,fun x => ?_,R,fun x hx => hr x ?_⟩
  · have := h.balance x
    have := stable x
    omega
  · exact List.count_pos_iff.mp hx

/-- Count a word on a possibly redundant cover of its support. -/
theorem sum_covers (w l : List Site) (h : ∀ x ∈ w, x ∈ l) :
    w.length ≤ (l.map (visits w)).sum := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have pw := ih (fun y hy => h y (.tail _ hy))
    have step (s : List Site) :
        (s.map (visits w)).sum + (if x ∈ s then 1 else 0) ≤
          (s.map (visits (x::w))).sum := by
      induction s with
      | nil => simp
      | cons y s is =>
        simp only [List.map_cons,List.sum_cons,visits,List.count_cons,List.mem_cons] at *
        by_cases e : x = y
        · subst y
          simp at *
          split at is <;> omega
        · simp [e] at *
          omega
    have eq := step l
    rw [ite_eq_left (h x (.head _))] at eq
    rw [List.length_cons]
    omega

theorem finite_of_certificate (cert : Certificate a) : FiniteWork a := by
  obtain ⟨v,hv,small⟩ := cert
  obtain ⟨l,hl⟩ := Exterior.Bounded.list small
  refine ⟨(l.map v).sum,fun w hw => ?_⟩
  have le (x) := Nat.le_trans (hw.le_count_length x) (least_action hv _ _)
  have incl (x) (hx : x ∈ w) : x ∈ l :=
    (hl x).mpr (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hx) (le x))
  refine Nat.le_trans (sum_covers w l incl) ?_
  clear hl incl
  induction l with
  | nil => simp
  | cons x l ih => simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add (le x) ih

theorem finite_iff_certificate : FiniteWork a ↔ Certificate a := by
  constructor
  · intro h
    obtain ⟨w,hw,stable⟩ := longest h
    exact certificate_of_word w hw stable
  · exact finite_of_certificate

theorem finite_iff_word :
    FiniteWork a ↔ ∃ w, Legal a w ∧ Stable (chips a w) :=
  ⟨longest,by rintro ⟨w,hw,s⟩; exact finite_of_certificate (certificate_of_word w hw s)⟩

theorem finite_iff_small (h : Odometer a u) : FiniteWork a ↔ Small u := by
  constructor
  · intro fin
    obtain ⟨v,hv,R,hr⟩ := finite_iff_certificate.mp fin
    refine ⟨R,fun x hx => hr x ?_⟩
    obtain ⟨t,ht⟩ := h.2 x
    change 0 < u x at hx
    rw [← ht] at hx
    exact Nat.lt_of_lt_of_le hx (least_action hv _ _)
  · exact fun small => finite_of_certificate ⟨u,h.1,small⟩

end Arena.Work
