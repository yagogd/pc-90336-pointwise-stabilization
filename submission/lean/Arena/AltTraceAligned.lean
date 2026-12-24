import Arena.AltTracePlain

/-! A common refinement of the signatures needed for a finite collection
of panels. The height table is expressed against the already lifted
list of physical slopes. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned Arena.Finite

def AlignedData (ns V : List Site) (P Q D k : Nat) (H : Signed) (N : Nat)
    (L : List Panel) : Prop :=
  0 < P ∧ 0 < Q ∧ N < D ∧ ShapeData ns V P Q D k H ∧
  ∀ e ∈ L, e.X ∈ ns ∧ e.Y ∈ ns ∧ e.i.natAbs < D ∧ e.j.natAbs < D ∧
    Uniform ns P Q D (fun x => decide (H x ≤ e.f x + e.m)) ∧
    Uniform ns P Q D (fun x => decide (H x = e.f x + e.m))

variable {p q P Q D k N : Nat} {ns V : List Site} {H : Signed} {L J : List Panel}

theorem aligned_exists (hp : 0 < p) (hq : 0 < q) (sh : Shape V (p*q) H)
    (af : ∀ e ∈ L, Affine p q e.v e.f) (N : Nat) :
    ∃ ns P Q D, AlignedData ns V P Q D (p*q) H N L := by
  let F (e : Panel) (x : Site) := (decide (H x ≤ e.f x + e.m),decide (H x = e.f x + e.m))
  have table (e : Panel) (m : e ∈ L) : Tabular (F e) :=
    (sh.compare hp hq ((af e m).plus e.m)).combine (sh.equal hp hq (af e m) e.m) Prod.mk
  obtain ⟨ns,P,Q,J,hP,hQ,u⟩ := Tabular.simultaneous L F table
  obtain ⟨ms,U,W,K,_,hU,hW,s⟩ := sh
  obtain ⟨M,bd⟩ := bound_list (fun e : Panel => e.i.natAbs+e.j.natAbs) L
  let names := (ns ++ ms) ++ L.flatMap (fun e => [e.X,e.Y])
  let D := J+K+N+M+1
  have pos := Nat.mul_pos hP hU
  have pqs := Nat.mul_pos hQ hW
  refine ⟨names,P*U,Q*W,D,pos,pqs,by unfold D; omega,?_,?_⟩
  · exact (s.period pos pqs (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)).enlarge
      (fun _ m => List.mem_append_left _ (List.mem_append_right _ m)) (by unfold D; omega)
  intro e m
  have t : Uniform names (P*U) (Q*W) D (F e) :=
    ((u e m).period pos pqs (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)).enlarge
      (fun _ h => List.mem_append_left _ (List.mem_append_left _ h)) (by unfold D; omega)
  have := bd e m
  exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,m,by simp⟩),
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,m,by simp⟩),
    by unfold D; omega,by unfold D; omega,t.map Prod.fst,t.map Prod.snd⟩

theorem AlignedData.subset (data : AlignedData ns V P Q D k H N L) (sub : J ⊆ L) :
    AlignedData ns V P Q D k H N J :=
  ⟨data.1,data.2.1,data.2.2.1,data.2.2.2.1,fun e m => data.2.2.2.2 e (sub m)⟩

theorem AlignedData.uniform (data : AlignedData ns V P Q D k H N L) :
    Uniform ns P Q D (base H L) := base_uniform fun e m => (data.2.2.2.2 e m).2.2.2.2.2

theorem AlignedData.shape (data : AlignedData ns V P Q D k H N L) :
    ShapeData ns V P Q D k H := data.2.2.2.1

#print axioms aligned_exists
end Arena.Alt.Trace
