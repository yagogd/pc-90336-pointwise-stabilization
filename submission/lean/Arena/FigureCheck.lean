import Arena.FigureData

namespace Arena.LowerCertificate.Figure

theorem outside (i j : Nat) (out : 49 < i ∨ 49 < j) : data i j = 0 := by
  unfold data
  split
  · omega
  · rfl

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem checked : square data 49 5000 = true := by decide +kernel

theorem segment {u : Field} (stable : Stabilizer (add (fun _ => 2) O 5000) u) :
    ∀ x : Int, x.natAbs ≤ 49 → 0 < u (x,0) :=
  square_forces outside checked stable

#print axioms checked
#print axioms segment
end Arena.LowerCertificate.Figure
