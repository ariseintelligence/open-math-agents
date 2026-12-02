import NeighborPlan

namespace NonorthogonalSums

inductive PairingSide where
  | first
  | second

/-- A removal may use either prime for the nonzero pairings. An aligned
family records one axis neighbor and an arbitrary list of other neighbors. -/
inductive NeighborRemoval (X : Type*) where
  | isolated (center : X)
  | two (side : PairingSide) (center first second : X)
  | aligned (side : PairingSide) (center axis : X) (others : List X)
  | twoSided (side : PairingSide) (center axis : X) (others : List X)
  | shifted (side : PairingSide) (center axis shifted : X) (others : List X)

namespace NeighborRemoval

def directions {X : Type*} : NeighborRemoval X → List X
  | .isolated a => [a]
  | .two _ a b c => [c,a,b]
  | .aligned _ a b W => W ++ [a,b]
  | .twoSided _ a b W => W ++ [a,b]
  | .shifted _ a b c W => W ++ [c,a,b]

def map {X Y : Type*} (f : X → Y) : NeighborRemoval X → NeighborRemoval Y
  | .isolated a => .isolated (f a)
  | .two side a b c => .two side (f a) (f b) (f c)
  | .aligned side a b W => .aligned side (f a) (f b) (W.map f)
  | .twoSided side a b W => .twoSided side (f a) (f b) (W.map f)
  | .shifted side a b c W => .shifted side (f a) (f b) (f c) (W.map f)

theorem directions_map {X Y : Type*} (f : X → Y) (s : NeighborRemoval X) :
    (s.map f).directions = s.directions.map f := by
  cases s <;> simp [map,directions]

def add {X : Type*} [AddCommGroup X] (s : NeighborRemoval X) (T : Set X) : Set X :=
  match s with
  | .isolated a => adjoinSigned a T
  | .two _ a b c => adjoinSigned c (adjoinSigned a (adjoinSigned b T))
  | .aligned _ a b W => adjoinSignedFamily {x | x ∈ W} (adjoinSigned a (adjoinSigned b T))
  | .twoSided _ a b W => adjoinSignedFamily {x | x ∈ W} (adjoinSigned a (adjoinSigned b T))
  | .shifted _ a b c W => adjoinSignedFamily {x | x ∈ W} (adjoinSigned c (adjoinSigned a (adjoinSigned b T)))

theorem mem_add_iff {X : Type*} [AddCommGroup X] (s : NeighborRemoval X) (T : Set X) (x : X) :
    x ∈ s.add T ↔ x ∈ T ∨ ∃ z ∈ s.directions, x = z ∨ x = -z := by
  cases s with
  | isolated a =>
    change (x ∈ T ∨ x = a ∨ x = -a) ↔ x ∈ T ∨ ∃ z ∈ [a], x = z ∨ x = -z
    simp
  | two side a b c =>
    change (((x ∈ T ∨ x = b ∨ x = -b) ∨ x = a ∨ x = -a) ∨ x = c ∨ x = -c) ↔
      x ∈ T ∨ ∃ z ∈ [c,a,b], x = z ∨ x = -z
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    aesop
  | aligned side a b W =>
    change (((x ∈ T ∨ x = b ∨ x = -b) ∨ x = a ∨ x = -a) ∨
      x ∈ W ∨ x ∈ Neg.neg '' {z | z ∈ W}) ↔
      x ∈ T ∨ ∃ z ∈ W ++ [a,b], x = z ∨ x = -z
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Set.mem_image,Set.mem_ofPred_eq]
    aesop
  | twoSided side a b W =>
    change (((x ∈ T ∨ x = b ∨ x = -b) ∨ x = a ∨ x = -a) ∨
      x ∈ W ∨ x ∈ Neg.neg '' {z | z ∈ W}) ↔
      x ∈ T ∨ ∃ z ∈ W ++ [a,b], x = z ∨ x = -z
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Set.mem_image,Set.mem_ofPred_eq]
    aesop
  | shifted side a b c W =>
    change ((((x ∈ T ∨ x = b ∨ x = -b) ∨ x = a ∨ x = -a) ∨ x = c ∨ x = -c) ∨
      x ∈ W ∨ x ∈ Neg.neg '' {z | z ∈ W}) ↔
      x ∈ T ∨ ∃ z ∈ W ++ [c,a,b], x = z ∨ x = -z
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Set.mem_image,Set.mem_ofPred_eq]
    aesop


theorem tail_subset {X : Type*} [AddCommGroup X] (s : NeighborRemoval X) (T : Set X) :
    T ⊆ s.add T := fun x hx => (mem_add_iff s T x).mpr (Or.inl hx)

theorem direction_mem {X : Type*} [AddCommGroup X] (s : NeighborRemoval X) (T : Set X)
    (x : X) (hx : x ∈ s.directions) : x ∈ s.add T :=
  (mem_add_iff s T x).mpr (Or.inr ⟨x,hx,Or.inl rfl⟩)

theorem add_neg {X : Type*} [AddCommGroup X] (s : NeighborRemoval X) (T : Set X)
    (negT : ∀ x ∈ T, -x ∈ T) : ∀ x ∈ s.add T, -x ∈ s.add T := by
  intro x hx
  apply (mem_add_iff s T (-x)).mpr
  rcases (mem_add_iff s T x).mp hx with hx | ⟨z,hz,rfl | rfl⟩
  · exact Or.inl (negT _ hx)
  · exact Or.inr ⟨x,hz,Or.inr rfl⟩
  · exact Or.inr ⟨z,hz,Or.inl (neg_neg _)⟩

theorem image_add {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (s : NeighborRemoval X)
    (T : Set X) (f : X → Y) (negF : ∀ x ∈ s.add T, f (-x) = -(f x)) :
    f '' s.add T = (s.map f).add (f '' T) := by
  ext y
  rw [mem_add_iff,directions_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases (mem_add_iff s T x).mp hx with hx | ⟨z,hz,rfl | rfl⟩
    · exact Or.inl ⟨x,hx,rfl⟩
    · exact Or.inr ⟨f x,List.mem_map.mpr ⟨x,hz,rfl⟩,Or.inl rfl⟩
    · exact Or.inr ⟨f z,List.mem_map.mpr ⟨z,hz,rfl⟩,Or.inr (negF z (s.direction_mem T z hz))⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨z,hz,hy | hy⟩)
    · exact ⟨x,s.tail_subset T hx,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact ⟨x,s.direction_mem T x hx,hy.symm⟩
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact ⟨-x,(mem_add_iff s T _).mpr (Or.inr ⟨x,hx,Or.inr rfl⟩),
        (negF x (s.direction_mem T x hx)).trans hy.symm⟩

def twoConditions {X M N : Type*} [Zero M] [Zero N]
    (B : X → X → M) (D : X → X → N) (T : Set X) (a b c : X) : Prop :=
  B a b ≠ 0 ∧ B a c ≠ 0 ∧ D a b = 0 ∧ D a c = 0 ∧
    ∀ z ∈ T, B z a = 0 ∧ D a z = 0

def alignedConditions {X M N : Type*} [Zero M] [Neg M] [Zero N]
    (B : X → X → M) (D : X → X → N) (T : Set X) (a b : X) (W : Set X) : Prop :=
  B a b ≠ 0 ∧ D a b = 0 ∧ (∀ z ∈ T, B z a = 0 ∧ D a z = 0) ∧
    (∀ z ∈ W, B a z ≠ 0 ∧ B a z ≠ -(B a b)) ∧
    (∀ z ∈ W, B a z = B a b → B z b = 0 ∨ D z b ≠ 0) ∧ Set.InjOn (B a) W ∧
    ∀ z ∈ W, D a z = 0

def twoSidedConditions {X M N : Type*} [Zero M] [Neg M] [Zero N]
    (B : X → X → M) (D : X → X → N) (T : Set X) (a b : X) (W : Set X) : Prop :=
  B a b ≠ 0 ∧ D a b = 0 ∧ (∀ z ∈ T, B z a = 0 ∧ D a z = 0) ∧
    (∀ z ∈ W, B a z ≠ 0) ∧
    (∀ z ∈ W, (B a z = B a b ∨ B a z = -(B a b)) → B z b = 0 ∨ D z b ≠ 0) ∧
    (∀ x ∈ W, ∀ y ∈ W, B a x = B a b → B a y = -(B a b) → D x b = D y b → D x b = 0) ∧
    Set.InjOn (B a) W ∧ ∀ z ∈ W, D a z = 0

def shiftedConditions {X M N : Type*} [AddCommGroup M] [Zero N]
    (B : X → X → M) (D : X → X → N) (T : Set X) (a b c : X) (W : Set X) : Prop :=
  twoConditions B D T a b c ∧ B a c = B a b ∧ B c b ≠ 0 ∧
    (∀ z ∈ W, B a z ≠ 0 ∧ B a z ≠ -(B a b) ∧ B a z ≠ B a b ∧
      B a z ≠ -(B a b + B a b) ∧ B a z ≠ B a b + B a b) ∧
    Set.InjOn (B a) W ∧ ∀ z ∈ W, D a z = 0

def valid {X M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (B : X → X → M) (D : X → X → N) (T : Set X) : NeighborRemoval X → Prop
  | .isolated a => ∀ z ∈ T, B a z = 0 ∧ D a z = 0
  | .two .first a b c => twoConditions B D T a b c
  | .two .second a b c => twoConditions D B T a b c
  | .aligned .first a b W => alignedConditions B D T a b {x | x ∈ W}
  | .aligned .second a b W => alignedConditions D B T a b {x | x ∈ W}
  | .twoSided .first a b W => twoSidedConditions B D T a b {x | x ∈ W}
  | .twoSided .second a b W => twoSidedConditions D B T a b {x | x ∈ W}
  | .shifted .first a b c W => shiftedConditions B D T a b c {x | x ∈ W}
  | .shifted .second a b c W => shiftedConditions D B T a b c {x | x ∈ W}

private theorem map_twoConditions {X Y M N : Type*} [Zero M] [Zero N]
    (f : X → Y) (T S : Set X) (a b c : X) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hT : T ⊆ S)
    (B : X → X → M) (D : X → X → N) (B' : Y → Y → M) (D' : Y → Y → N)
    (hB : ∀ x ∈ S, ∀ y ∈ S, B' (f x) (f y) = B x y)
    (hD : ∀ x ∈ S, ∀ y ∈ S, D' (f x) (f y) = D x y)
    (old : twoConditions B D T a b c) :
    twoConditions B' D' (f '' T) (f a) (f b) (f c) := by
  obtain ⟨hOne,hTwo,hPerp₁,hPerp₂,hTail⟩ := old
  refine ⟨(hB _ ha _ hb).symm ▸ hOne,(hB _ ha _ hc).symm ▸ hTwo,
    (hD _ ha _ hb).trans hPerp₁,(hD _ ha _ hc).trans hPerp₂,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨(hB _ (hT hz) _ ha).trans (hTail z hz).1,(hD _ ha _ (hT hz)).trans (hTail z hz).2⟩

private theorem map_alignedConditions {X Y M N : Type*} [Zero M] [Neg M] [Zero N]
    (f : X → Y) (T W S : Set X) (a b : X) (ha : a ∈ S) (hb : b ∈ S) (hT : T ⊆ S) (hW : W ⊆ S)
    (B : X → X → M) (D : X → X → N) (B' : Y → Y → M) (D' : Y → Y → N)
    (hB : ∀ x ∈ S, ∀ y ∈ S, B' (f x) (f y) = B x y)
    (hD : ∀ x ∈ S, ∀ y ∈ S, D' (f x) (f y) = D x y)
    (old : alignedConditions B D T a b W) :
    alignedConditions B' D' (f '' T) (f a) (f b) (f '' W) := by
  obtain ⟨hPair,hPerp,hTail,hOuter,hAligned,hDistinct,hOrth⟩ := old
  refine ⟨(hB _ ha _ hb).symm ▸ hPair,(hD _ ha _ hb).trans hPerp,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨(hB _ (hT hz) _ ha).trans (hTail z hz).1,(hD _ ha _ (hT hz)).trans (hTail z hz).2⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [hB _ ha _ (hW hz),hB _ ha _ hb]
    exact hOuter z hz
  · rintro _ ⟨z,hz,rfl⟩ he
    rw [hB _ ha _ (hW hz),hB _ ha _ hb] at he
    rcases hAligned z hz he with hp | hr
    · exact Or.inl ((hB _ (hW hz) _ hb).trans hp)
    · exact Or.inr (fun h => hr ((hD _ (hW hz) _ hb).symm.trans h))
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [hB _ ha _ (hW hx),hB _ ha _ (hW hy)] at he
    exact congrArg f (hDistinct hx hy he)
  · rintro _ ⟨z,hz,rfl⟩
    exact (hD _ ha _ (hW hz)).trans (hOrth z hz)

private theorem map_twoSidedConditions {X Y M N : Type*} [Zero M] [Neg M] [Zero N]
    (f : X → Y) (T W S : Set X) (a b : X) (ha : a ∈ S) (hb : b ∈ S) (hT : T ⊆ S) (hW : W ⊆ S)
    (B : X → X → M) (D : X → X → N) (B' : Y → Y → M) (D' : Y → Y → N)
    (hB : ∀ x ∈ S, ∀ y ∈ S, B' (f x) (f y) = B x y)
    (hD : ∀ x ∈ S, ∀ y ∈ S, D' (f x) (f y) = D x y)
    (old : twoSidedConditions B D T a b W) :
    twoSidedConditions B' D' (f '' T) (f a) (f b) (f '' W) := by
  obtain ⟨hPair,hPerp,hTail,hOuter,hAligned,hReads,hDistinct,hOrth⟩ := old
  refine ⟨(hB _ ha _ hb).symm ▸ hPair,(hD _ ha _ hb).trans hPerp,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨(hB _ (hT hz) _ ha).trans (hTail z hz).1,(hD _ ha _ (hT hz)).trans (hTail z hz).2⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [hB _ ha _ (hW hz)]
    exact hOuter z hz
  · rintro _ ⟨z,hz,rfl⟩ he
    rw [hB _ ha _ (hW hz),hB _ ha _ hb] at he
    rcases hAligned z hz he with hp | hr
    · exact Or.inl ((hB _ (hW hz) _ hb).trans hp)
    · exact Or.inr (fun h => hr ((hD _ (hW hz) _ hb).symm.trans h))
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hPos hNeg he
    simp only [hB _ ha _ (hW hx), hB _ ha _ (hW hy), hB _ ha _ hb] at hPos hNeg
    simp only [hD _ (hW hx) _ hb, hD _ (hW hy) _ hb] at he ⊢
    exact hReads x hx y hy hPos hNeg he
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [hB _ ha _ (hW hx),hB _ ha _ (hW hy)] at he
    exact congrArg f (hDistinct hx hy he)
  · rintro _ ⟨z,hz,rfl⟩
    exact (hD _ ha _ (hW hz)).trans (hOrth z hz)

private theorem map_shiftedConditions {X Y M N : Type*} [AddCommGroup M] [Zero N]
    (f : X → Y) (T W S : Set X) (a b c : X) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hT : T ⊆ S) (hW : W ⊆ S)
    (B : X → X → M) (D : X → X → N) (B' : Y → Y → M) (D' : Y → Y → N)
    (hB : ∀ x ∈ S, ∀ y ∈ S, B' (f x) (f y) = B x y)
    (hD : ∀ x ∈ S, ∀ y ∈ S, D' (f x) (f y) = D x y)
    (old : shiftedConditions B D T a b c W) :
    shiftedConditions B' D' (f '' T) (f a) (f b) (f c) (f '' W) := by
  obtain ⟨hTwo,hSame,hShift,hOut,hDistinct,hOrth⟩ := old
  refine ⟨map_twoConditions f T S a b c ha hb hc hT B D B' D' hB hD hTwo,
    (hB _ ha _ hc).trans (hSame.trans (hB _ ha _ hb).symm),
    (hB _ hc _ hb).symm ▸ hShift,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [hB _ ha _ (hW hz),hB _ ha _ hb]
    exact hOut z hz
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [hB _ ha _ (hW hx),hB _ ha _ (hW hy)] at he
    exact congrArg f (hDistinct hx hy he)
  · rintro _ ⟨z,hz,rfl⟩
    exact (hD _ ha _ (hW hz)).trans (hOrth z hz)

set_option maxHeartbeats 1500000 in
theorem valid_map {X Y M N : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup M] [AddCommGroup N]
    (s : NeighborRemoval X) (T : Set X) (f : X → Y)
    (B : X → X → M) (D : X → X → N) (B' : Y → Y → M) (D' : Y → Y → N)
    (h : s.valid B D T)
    (pB : ∀ x ∈ s.add T, ∀ y ∈ s.add T, B' (f x) (f y) = B x y)
    (pD : ∀ x ∈ s.add T, ∀ y ∈ s.add T, D' (f x) (f y) = D x y) :
    (s.map f).valid B' D' (f '' T) := by
  have hT := s.tail_subset T
  have direction (x : X) (hx : x ∈ s.directions) : x ∈ s.add T := s.direction_mem T x hx
  cases s with
  | isolated a =>
    rintro _ ⟨z,hz,rfl⟩
    have ha := direction a (by simp [directions])
    exact ⟨(pB _ ha _ (hT hz)).trans (h _ hz).1,(pD _ ha _ (hT hz)).trans (h _ hz).2⟩
  | two side a b c =>
    have ha := direction a (by simp [directions])
    have hb := direction b (by simp [directions])
    have hc := direction c (by simp [directions])
    cases side
    · exact map_twoConditions f T _ a b c ha hb hc hT B D B' D' pB pD h
    · exact map_twoConditions f T _ a b c ha hb hc hT D B D' B' pD pB h
  | aligned side a b W =>
    have ha := direction a (by simp [directions])
    have hb := direction b (by simp [directions])
    have extras : {z | z ∈ W} ⊆ (NeighborRemoval.aligned side a b W).add T := by
      intro z hz
      exact direction z (by simp [directions, show z ∈ W from hz])
    have hW : f '' {x | x ∈ W} = {y | y ∈ W.map f} := by
      ext y
      simp only [Set.mem_image,Set.mem_ofPred_eq,List.mem_map]
    cases side
    · have he := map_alignedConditions f T {z | z ∈ W} _ a b ha hb hT extras B D B' D' pB pD h
      rw [hW] at he
      exact he
    · have he := map_alignedConditions f T {z | z ∈ W} _ a b ha hb hT extras D B D' B' pD pB h
      rw [hW] at he
      exact he
  | twoSided side a b W =>
    have ha := direction a (by simp [directions])
    have hb := direction b (by simp [directions])
    have extras : {z | z ∈ W} ⊆ (NeighborRemoval.twoSided side a b W).add T := by
      intro z hz
      exact direction z (by simp [directions, show z ∈ W from hz])
    have hW : f '' {x | x ∈ W} = {y | y ∈ W.map f} := by
      ext y
      simp only [Set.mem_image,Set.mem_ofPred_eq,List.mem_map]
    cases side
    · have he := map_twoSidedConditions f T {z | z ∈ W} _ a b ha hb hT extras B D B' D' pB pD h
      rw [hW] at he
      exact he
    · have he := map_twoSidedConditions f T {z | z ∈ W} _ a b ha hb hT extras D B D' B' pD pB h
      rw [hW] at he
      exact he
  | shifted side a b c W =>
    have ha := direction a (by simp [directions])
    have hb := direction b (by simp [directions])
    have hc := direction c (by simp [directions])
    have extras : {z | z ∈ W} ⊆ (NeighborRemoval.shifted side a b c W).add T := by
      intro z hz
      exact direction z (by simp [directions,show z ∈ W from hz])
    have hW : f '' {x | x ∈ W} = {y | y ∈ W.map f} := by
      ext y
      simp only [Set.mem_image,Set.mem_ofPred_eq,List.mem_map]
    cases side
    · have he := map_shiftedConditions f T {z | z ∈ W} _ a b c ha hb hc hT extras B D B' D' pB pD h
      rw [hW] at he
      exact he
    · have he := map_shiftedConditions f T {z | z ∈ W} _ a b c ha hb hc hT extras D B D' B' pD pB h
      rw [hW] at he
      exact he


end NeighborRemoval
end NonorthogonalSums

#print axioms NonorthogonalSums.NeighborRemoval.valid_map
