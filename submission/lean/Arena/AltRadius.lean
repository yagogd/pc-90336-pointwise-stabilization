import Arena.AltRadiusApprox
import Arena.AltRadiusBasis
import Arena.AltRadiusHull

/-! A uniform maximum-norm bound, independent of any unknown gradient
constant. The proof of the first-coordinate estimate does not need a
dominant-coordinate assumption, so quarter turns suffice. -/
namespace Arena.Alt.Radius
open Arena.Slope

variable {A : Site → Prop} {Pair : Site → Site → Prop} {L C : Nat} {x : Site}

theorem Data.east (g : Data A Pair L C) (hx : A x) : x.1 ≤ (bound L C:Int) := by
  apply Int.le_of_not_gt
  intro huge
  have large : (reach L C:Int) + 2*(L:Int)*((reach L C:Int)*precision L C) < x.1 := by
    simpa only [bound,Int.natCast_add,Int.natCast_mul,show ((2:Nat):Int) = 2 from rfl] using huge
  have nonneg := Int.natCast_nonneg (2*L*(reach L C*precision L C))
  simp only [Int.natCast_mul,show ((2:Nat):Int) = 2 from rfl] at nonneg
  have hX : 0 < x.1 := by omega
  obtain ⟨z,s,hz,box,hs,hd,wide⟩ := g.wide hX
  obtain ⟨u,hu,le,hq,tiny⟩ := g.approx hx (by omega : (reach L C:Int) < x.1) hs
  have := Int.mul_le_mul_of_nonneg_left le (show 0 ≤ 2*(L:Int) by omega)
  exact g.hull hx hz box hX hu hd wide hq tiny (by omega)

theorem Data.within (g : Data A Pair L C) (hx : A x) : Within x (bound L C) := by
  have a := g.east hx
  have b := g.rotate.east (x:=inv x) (by rwa [rot_inv])
  have c := g.rotate.rotate.east (x:=inv (inv x)) (by rwa [rot_inv,rot_inv])
  have d := g.rotate.rotate.rotate.east (x:=inv (inv (inv x))) (by rwa [rot_inv,rot_inv,rot_inv])
  simp only [inv] at b c d
  unfold Within
  omega

#print axioms Data.within

end Arena.Alt.Radius
