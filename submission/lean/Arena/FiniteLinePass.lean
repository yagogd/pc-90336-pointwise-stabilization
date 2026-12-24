import Arena.TiltInterior
import Arena.TiltStop

/-! A forward step at an attained or strictly interior rate brings
*every* integral member of its outgoing template into the linked set.
At a positive rate use an intermediate band to realize the common
template locally. At zero its rounded periodic member suffices. -/

namespace Arena.Slope

variable {b : Field} {p q : Nat} {t v : Site} {n k m d a c : Int} {l : Template}

theorem Anchor.include_at_rate (base : Anchor b p q (times n (normal t)) k)
    (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (hk : 0 < k) (hn : 0 ≤ n) (hd : 0 < d) (gap : n*d < m*k)
    (high : Attain b p q t m d) (pl : TPeriodic p q l) (vl : Valid b l)
    (enter : Member p q l (times n (normal t)) k)
    (leave : IntegerCell p q l v) : Linked b p q v := by
  by_cases zero : n = 0
  · have eq : times k O = times n (normal t) := by simp [zero,times,O]
    exact flat_link hp hq pl vl (Member.floor (k:=k) (by rwa [eq]) hk) leave
  apply base.push hk pl vl enter leave
  obtain ⟨f,af,lf⟩ := enter
  obtain ⟨g,ag,lg⟩ := leave
  refine ⟨g,ag,?_⟩
  exact (attain_zero hb p q t 1).to_local high hp hq ((af.rate hp hq).floor hk)
    (by decide) hd hk (by omega) gap (lf.floor hk) lg vl

theorem Pass.linked (pass : Pass b p q t n k)
    (hb : Stable b) (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hn : 0 ≤ n)
    (atn : Attain b p q t n k) (base : Anchor b p q (times n (normal t)) k) :
    ∃ a c l, TPeriodic p q l ∧ Valid b l ∧ 0 < c ∧ 0 ≤ a ∧ n*c < a*k ∧
      Member p q l (times n (normal t)) k ∧ Member p q l (times a (normal t)) c ∧
      Attain b p q t a c ∧ ∀ w, IntegerCell p q l w → Linked b p q w := by
  obtain ⟨a,c,l,pl,vl,hc,ha,sm,enter,leave,high⟩ := pass.improve hb hp hq hk hn atn
  exact ⟨a,c,l,pl,vl,hc,ha,sm,enter,leave,high,
    fun _ => base.include_at_rate hb hp hq hk hn hc sm high pl vl enter⟩

theorem Pass.linked_below (pass : Pass b p q t n k)
    (hb : Stable b) (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hn : 0 ≤ n)
    (hd : 0 < d) (gap : n*d < m*k) (atm : Attain b p q t m d)
    (base : Anchor b p q (times n (normal t)) k) :
    ∃ a c l, TPeriodic p q l ∧ Valid b l ∧ 0 < c ∧ 0 ≤ a ∧ n*c < a*k ∧
      Member p q l (times n (normal t)) k ∧ Member p q l (times a (normal t)) c ∧
      Attain b p q t a c ∧ ∀ w, IntegerCell p q l w → Linked b p q w := by
  apply pass.linked hb hp hq hk hn _ base
  obtain ⟨F,af,⟨l,_,_,_,vl,lf,_⟩,_⟩ := pass
  exact ⟨_,atm.before hb hp hq af lf vl hk hd hn gap,(af.rate hp hq).floor hk⟩

end Arena.Slope
