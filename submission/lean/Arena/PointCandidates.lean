import Arena.PointCodes

/-! A bounded list of subsets, with completeness up to membership. -/
namespace Arena.Point

def choices (xs : List Site) : List (List Site) :=
  xs.foldr (fun x L => L ++ L.map (x :: ·)) [[]]

def options (R : Nat) : List (List Site) :=
  choices ((fortSquare R).filter fun v => decide (radius v ≤ R))

def planeTest (V : List Site) : Bool :=
  (V.any fun x => decide (x = O)) &&
  (V.any fun x => V.any fun y => decide (determinant x y ≠ 0))

def SameSites (V W : List Site) : Prop := ∀ x, x ∈ V ↔ x ∈ W

variable {V W L : List Site} {f g : Face} {p q R : Nat} {hi : Bool} {v : Site}

theorem choices_subset (h : V ∈ choices L) : V ⊆ L := by
  induction L generalizing V with
  | nil =>
    simp [choices] at h
    simp [h]
  | cons x L ih =>
    change V ∈ choices L ++ (choices L).map (x :: ·) at h
    rcases List.mem_append.mp h with a|d
    · exact fun _ hy => List.mem_cons_of_mem _ (ih a hy)
    · obtain ⟨U,hu,rfl⟩ := List.mem_map.mp d
      intro y hy
      rcases List.mem_cons.mp hy with rfl|e
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hu e)

theorem choices_intersection (L V : List Site) :
    ∃ U ∈ choices L, ∀ x, x ∈ U ↔ x ∈ V ∧ x ∈ L := by
  induction L with
  | nil => exact ⟨[],by simp [choices]⟩
  | cons y L ih =>
    obtain ⟨U,hU,eq⟩ := ih
    change ∃ W ∈ choices L ++ (choices L).map (y :: ·), _
    by_cases keep : y ∈ V
    · refine ⟨y::U,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨U,hU,rfl⟩)),?_⟩
      intro x
      by_cases same : x = y
      · simp [same,keep]
      · simp [same,eq]
    · refine ⟨U,List.mem_append.mpr (.inl hU),?_⟩
      intro x
      by_cases same : x = y
      · simp [same,keep,eq]
      · simp [same,eq]

theorem option_bound (h : V ∈ options R) : BoundedList V R :=
  fun _ hx => of_decide_eq_true (List.mem_filter.mp (choices_subset h hx)).2

theorem option_exists (h : BoundedList V R) : ∃ U ∈ options R, SameSites V U := by
  obtain ⟨U,hU,eq⟩ := choices_intersection
    ((fortSquare R).filter fun v => decide (radius v ≤ R)) V
  exact ⟨U,hU,fun x => ⟨fun hx => (eq x).mpr ⟨hx,List.mem_filter.mpr
    ⟨radius_mem (h x hx),decide_eq_true (h x hx)⟩⟩,fun hx => ((eq x).mp hx).1⟩⟩

theorem planeTest_iff : planeTest V = true ↔ HasPlane V := by
  simp [planeTest,HasPlane]

theorem SameSites.symm (e : SameSites V W) : SameSites W V := fun x => (e x).symm

theorem SameSites.plane (e : SameSites V W) (h : HasPlane V) : HasPlane W := by
  obtain ⟨zero,x,hx,y,hy,det⟩ := h
  exact ⟨(e _).mp zero,x,(e x).mp hx,y,(e y).mp hy,det⟩

theorem SameSites.facet (e : SameSites V W) (h : Facet V f) : Facet W f := by
  refine ⟨fun x hx => h.top _ ((e x).mpr hx),fun x hx => h.range _ ((e x).mpr hx),?_⟩
  intro hi
  obtain ⟨x,hx,r⟩ := h.ends hi
  exact ⟨x,(e x).mp hx,r⟩

theorem SameSites.vertex (e : SameSites V W) (h : Vertex V f g v hi) : Vertex W f g v hi :=
  ⟨h.grid,e.facet h.first,e.facet h.second,(e v).mp h.mem,h.rim,h.rim',h.angle⟩

end Arena.Point
