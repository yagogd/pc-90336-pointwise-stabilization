import Arena.AltAtlasPeriod

/-! A bounded least majorant of finite pins on a recurrent periodic
background is a table of clipped projections and two residues. -/
namespace Arena.Alt
open Arena.Point Arena.Slope

variable {b g u : Field} {X n x y : Site} {p q B K D P : Nat} {ns S : List Site}

theorem clip_aligned {t : Nat} (h : clip D (projection n x) = clip D (projection n y))
    (pos : 0 < D) (le : t ≤ D) (high : t ≤ (projection n x).natAbs) : Aligned t n x y := by
  unfold clip at h
  unfold Aligned
  omega

theorem projection_injective (det : determinant n X ≠ 0) (hn : projection n x = projection n y)
    (hx : projection X x = projection X y) : x = y := by
  have en : dot n (vec x y) = 0 := by
    change dot n x = dot n y at hn
    rw [dot_vec,hn,Int.sub_self]
  have ex : dot X (vec x y) = 0 := by
    change dot X x = dot X y at hx
    rw [dot_vec,hx,Int.sub_self]
  have zero := dot_independent det en ex
  rw [← plus_vec x y,zero,shift_O]

def StripLaw (u : Field) (n : Site) (B D P : Nat) : Prop :=
  ∀ L ≥ D, ∀ M, P ∣ M → ∀ x y, Congruent M x y →
    projection n x = projection n y → (projection n x).natAbs ≤ B →
    clip L (projection (perp n) x) = clip L (projection (perp n) y) → u x = u y

theorem strip_law (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (least : LeastMajorant b g u) (bound : ∀ x, u x ≤ K) (support : ∀ x, g x ≠ 0 → x ∈ S)
    (sectors : Sectors ns B u) (thin : ThinList ns) (n : Site) (ne : n ≠ O) :
    ∃ D P : Nat, 0 < P ∧ StripLaw u n B D P := by
  let X := perp n
  have orth : projection n X = 0 := by simp only [X,projection,perp]; grind
  have nx : X ≠ O := by
    intro e
    have := congrArg Prod.fst e
    have := congrArg Prod.snd e
    apply ne
    apply Prod.ext <;> simp only [O,X,perp] at * <;> omega
  have det : determinant n X ≠ 0 := by
    have e : determinant n X = projection n n := by simp only [X,projection,perp,determinant]; grind
    rw [e]
    exact Int.ne_of_gt (self_pos ne)
  have dn := det_swap (neg_swap (det_swap det))
  have no : projection n (neg X) = 0 := by simp only [projection,neg,Int.mul_neg] at *; omega
  obtain ⟨A,k,pk,up⟩ := strip_period hp hq per least bound support sectors thin nx orth det
  obtain ⟨C,j,pj,dn'⟩ := strip_period hp hq per least bound support sectors thin (neg_ne nx) no dn
  let a := k*(projection X X).natAbs
  let c := j*(projection (neg X) (neg X)).natAbs
  have pa : 0 < a := Nat.mul_pos pk (by have := self_pos nx; omega)
  have pc : 0 < c := Nat.mul_pos pj (by have := self_pos (neg_ne nx); omega)
  refine ⟨A+C+1,a*c,Nat.mul_pos pa pc,?_⟩
  intro L le M div x y cong eq small h
  change clip L (projection X x) = clip L (projection X y) at h
  by_cases close : (projection X x).natAbs < L
  · rw [projection_injective det eq (clip_small h close)]
  rcases clip_aligned h (by omega) (Nat.le_refl L) (by omega) with ahead|behind
  · have d : a ∣ M := Nat.dvd_trans (Nat.dvd_mul_right a c) div
    exact up.agree d pk nx det orth eq small (by omega) (by omega) cong
  · have d : c ∣ M := Nat.dvd_trans (Nat.dvd_mul_left c a) div
    exact dn'.agree d pj (neg_ne nx) dn no eq small (by rw [projection_neg]; omega)
      (by rw [projection_neg]; omega) cong

theorem strip_sync (all : ∀ n ∈ ns, ∃ D P : Nat, 0 < P ∧ StripLaw u n B D P) :
    ∃ D P : Nat, 0 < P ∧ ∀ n ∈ ns, StripLaw u n B D P := by
  induction ns with
  | nil => exact ⟨0,1,by decide,by simp⟩
  | cons n ns ih =>
    obtain ⟨D,P,a,first⟩ := all n (by simp)
    obtain ⟨E,Q,d,rest⟩ := ih (fun m h => all m (List.mem_cons_of_mem _ h))
    refine ⟨D+E,P*Q,Nat.mul_pos a d,?_⟩
    intro m hm L le M div
    rcases List.mem_cons.mp hm with rfl|e
    · exact first L (by omega) M (Nat.dvd_trans (Nat.dvd_mul_right P Q) div)
    · exact rest m e L (by omega) M (Nat.dvd_trans (Nat.dvd_mul_left Q P) div)

theorem atlas_of_sectors (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (least : LeastMajorant b g u) (bound : ∀ x, u x ≤ K) (support : ∀ x, g x ≠ 0 → x ∈ S)
    (sectors : Sectors ns B u) (thin : ThinList ns) :
    ∃ P D : Nat, 0 < P ∧ Atlas (ns ++ ns.map perp) P P D u := by
  obtain ⟨T,P,pos,law⟩ := strip_sync (fun n h => strip_law hp hq per least bound support
    sectors thin n (thin n h))
  let D := T+B+1
  refine ⟨P,D,pos,?_⟩
  intro x y same
  have agree (n) (hn : n ∈ ns) := same.2.2 n (List.mem_append_left _ hn)
  by_cases narrow : ∃ n ∈ ns, (projection n x).natAbs ≤ B
  · obtain ⟨n,hn,small⟩ := narrow
    have eq := clip_small (agree n hn) (by unfold D; omega)
    exact law n hn D (by unfold D; omega) P (Nat.dvd_refl P) x y
      (Congruent.of_residues pos same.1 same.2.1) eq small
      (same.2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨n,hn,rfl⟩)))
  · apply sectors
    intro n hn
    exact clip_aligned (agree n hn) (by unfold D; omega) (by unfold D; omega)
      (Nat.le_of_not_gt (fun h => narrow ⟨n,hn,Nat.le_of_lt h⟩))

theorem atlas_least (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b)
    (rec' : Recurrent b) (hu : LeastMajorant b g u) (bound : ∀ x, u x ≤ K)
    (support : ∀ x, g x ≠ 0 → x ∈ S) :
    ∃ (ns : List Site) (P D : Nat), 0 < P ∧ Atlas ns P P D u := by
  obtain ⟨D,_,sectors⟩ := sectors_least hp hq per hb rec' hu bound support
  exact ⟨_,atlas_of_sectors hp hq per hu bound support sectors (sensor_thin b p q)⟩

#print axioms atlas_least

end Arena.Alt
