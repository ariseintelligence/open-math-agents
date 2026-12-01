import Mathlib

namespace NonorthogonalSums

def fourEdgeAt (a : Fin 6 → Fin 3) : Fin 4 → Fin 4 → Fin 3 :=
  ![![0,a 0,a 1,a 2],![a 0,0,a 3,a 4],![a 1,a 3,0,a 5],![a 2,a 4,a 5,0]]

theorem fourEdgeAt_digit (a : Fin 6 → Fin 3) (i j : Fin 4) :
    fourEdgeAt a i j = 0 ∨ ∃ k,fourEdgeAt a i j = a k := by
  fin_cases i <;> fin_cases j <;> first
  | exact Or.inl rfl
  | exact Or.inr ⟨0,rfl⟩
  | exact Or.inr ⟨1,rfl⟩
  | exact Or.inr ⟨2,rfl⟩
  | exact Or.inr ⟨3,rfl⟩
  | exact Or.inr ⟨4,rfl⟩
  | exact Or.inr ⟨5,rfl⟩

def fourEdgeRecolor (swap : Bool) (a : Fin 3) : Fin 3 :=
  if swap then if a = 1 then 2 else if a = 2 then 1 else 0 else a

def coveredFourColors (uv uw uz vw vz wz : Fin 3) : Prop :=
  (uv = 1 ∧ vw ≠ 1 ∧ vz ≠ 1 ∧ uv ≠ 2 ∧ uw ≠ 2 ∧ uz ≠ 2) ∨
  (uv ≠ 1 ∧ wz ≠ 1 ∧ uw = 1 ∧ uv ≠ 2 ∧ uw ≠ 2 ∧ uz ≠ 2 ∧ vw ≠ 2 ∧ vz ≠ 2) ∨
  (uw = 1 ∧ vz = 1 ∧ uz ≠ 1 ∧ vw ≠ 1 ∧ wz ≠ 1 ∧ uz = 2 ∧ vw = 2 ∧
    uv ≠ 2 ∧ uw ≠ 2 ∧ vz ≠ 2 ∧ wz ≠ 2) ∨
  (uv ≠ 1 ∧ wz ≠ 1 ∧ uw = 1 ∧ vw = 1 ∧ uv = 2 ∧ wz = 2 ∧
    uw ≠ 2 ∧ uz ≠ 2 ∧ vw ≠ 2 ∧ vz ≠ 2) ∨
  (uw = 1 ∧ vz = 1 ∧ wz = 1 ∧ uv ≠ 1 ∧ uz ≠ 1 ∧ vw ≠ 1 ∧ uz = 2 ∧ vw = 2 ∧
    uw ≠ 2 ∧ vz ≠ 2 ∧ wz ≠ 2) ∨
  (uv = 1 ∧ uw ≠ 2 ∧ uz ≠ 2 ∧ vw ≠ 2 ∧ vz ≠ 2)

set_option synthInstance.maxSize 512 in
instance (uv uw uz vw vz wz : Fin 3) : Decidable (coveredFourColors uv uw uz vw vz wz) := by
  unfold coveredFourColors
  infer_instance

def fourOrderRows : Fin 24 → Fin 4 → Fin 4 :=
![  ![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],
  ![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],
  ![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],
  ![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],
  ![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],
  ![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]
]

theorem fourOrderRows_bijective (i : Fin 24) : Function.Bijective (fourOrderRows i) := by
  have h : ∀ j : Fin 24, (∀ x y : Fin 4, fourOrderRows j x = fourOrderRows j y → x = y) ∧
      (∀ z,∃ x, fourOrderRows j x = z) := by decide
  exact ⟨(h i).1,(h i).2⟩

private def fourDigit (n : Fin 729) (i : Fin 6) : Fin 3 :=
  ⟨n.val / 3^i.val % 3,Nat.mod_lt _ (by decide)⟩

private theorem fourDigit_surj : Function.Surjective fourDigit := by
  intro a
  let n := (a 0).val + 3*(a 1).val + 9*(a 2).val +
    27*(a 3).val + 81*(a 4).val + 243*(a 5).val
  have h0 := (a 0).isLt
  have h1 := (a 1).isLt
  have h2 := (a 2).isLt
  have h3 := (a 3).isLt
  have h4 := (a 4).isLt
  have h5 := (a 5).isLt
  refine ⟨⟨n,by dsimp [n]; omega⟩,?_⟩
  funext i
  apply Fin.ext
  fin_cases i
  · change n / 1 % 3 = (a 0).val
    dsimp [n]
    omega
  · change n / 3 % 3 = (a 1).val
    dsimp [n]
    omega
  · change n / 9 % 3 = (a 2).val
    dsimp [n]
    omega
  · change n / 27 % 3 = (a 3).val
    dsimp [n]
    omega
  · change n / 81 % 3 = (a 4).val
    dsimp [n]
    omega
  · change n / 243 % 3 = (a 5).val
    dsimp [n]
    omega

private def fourColorCertificate : Array Nat :=
#[
  0,0,0,0,0,13,0,12,0,0,0,13,0,0,13,25,20,17,0,12,0,24,16,21,
  0,12,0,0,0,1,0,0,24,5,12,1,0,0,28,0,0,28,16,16,17,9,12,1,
  16,16,24,5,12,1,0,0,0,4,0,13,0,25,0,8,0,13,4,0,13,17,25,17,
  0,29,0,17,16,17,0,29,0,0,0,1,0,0,24,5,12,1,0,0,36,0,0,32,
  20,20,36,7,12,1,18,16,21,5,12,1,0,0,1,0,0,24,5,12,1,0,0,34,
  0,0,32,16,16,36,9,12,1,16,16,24,5,12,1,25,8,5,4,4,5,5,25,5,
  8,8,36,4,4,40,25,25,36,7,8,5,0,0,3,5,29,5,0,0,0,4,0,13,
  0,25,0,6,0,13,4,0,13,19,20,17,0,37,0,21,37,21,0,33,0,24,4,9,
  4,4,24,5,4,5,6,4,9,4,4,28,1,2,1,9,37,9,24,37,24,5,41,5,
  0,0,0,4,0,13,0,25,0,8,0,13,4,0,13,17,25,17,0,35,0,17,37,17,
  0,33,0,0,0,1,0,0,13,1,12,1,0,0,13,0,0,13,36,20,36,3,12,1,
  24,16,24,1,12,1,0,0,1,0,0,24,5,12,1,0,0,28,0,0,28,22,20,36,
  9,12,1,16,16,24,5,12,1,13,0,1,10,0,13,1,1,1,8,0,13,8,0,13,
  36,44,36,3,4,1,10,4,17,1,1,1,0,0,1,0,0,24,5,12,1,0,0,32,
  0,0,32,20,20,36,9,12,1,18,16,24,5,12,1,0,0,1,0,0,24,5,12,1,
  0,0,32,0,0,32,20,20,36,9,12,1,16,16,24,5,12,1,36,8,40,10,8,40,
  40,44,40,8,8,36,8,8,40,36,44,36,9,4,9,0,8,0,9,4,9,15,0,1,
  4,0,13,1,8,1,6,0,13,4,0,13,6,6,21,3,3,1,24,32,24,1,3,1,
  24,4,28,4,4,24,5,4,5,6,4,28,4,4,28,2,4,2,28,32,28,24,32,24,
  5,8,5,13,0,1,17,0,13,1,1,1,17,0,13,17,0,13,21,11,21,3,3,1,
  17,7,17,1,1,1,0,0,0,0,0,13,0,12,0,2,0,13,0,0,13,25,25,17,
  0,12,0,37,37,21,0,12,0,12,0,1,0,0,0,11,12,1,2,0,5,0,0,0,
  11,16,5,9,12,1,37,37,45,9,12,1,0,0,0,4,0,13,0,25,0,8,0,13,
  4,0,13,17,25,17,0,29,0,23,37,21,0,29,0,14,0,1,0,0,9,5,12,1,
  2,0,2,0,0,2,25,25,33,7,12,1,7,20,7,5,12,1,12,0,1,0,0,0,
  16,12,1,2,0,2,0,0,0,16,16,6,16,12,1,20,20,10,16,12,1,25,29,5,
  4,4,5,5,25,5,29,29,33,4,4,9,25,25,33,7,29,5,3,3,5,5,29,5,
  0,0,0,4,0,13,0,25,0,8,0,13,4,0,13,19,25,17,0,33,0,21,37,21,
  0,33,0,37,41,9,41,41,45,11,41,9,8,8,5,8,8,5,1,1,9,9,37,9,
  37,37,45,9,41,9,0,0,0,4,0,13,0,25,0,8,0,13,4,0,13,17,25,17,
  0,33,0,21,37,21,0,33,0
]

private def placement (n : Fin 729) : Fin 24 :=
  ⟨fourColorCertificate[n.val]! / 2 % 24,Nat.mod_lt _ (by decide)⟩

private def flipPlacement (n : Fin 729) : Bool :=
  fourColorCertificate[n.val]! % 2 == 1

def colorAfter (a : Fin 6 → Fin 3) (row : Fin 24) (flip : Bool) (i j : Fin 4) : Fin 3 :=
  fourEdgeRecolor flip (fourEdgeAt a (fourOrderRows row i) (fourOrderRows row j))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_four_certificate :
    ∀ n : Fin 729, (∃ i,fourDigit n i = 1) → (∃ j,fourDigit n j = 2) →
      let m := colorAfter (fourDigit n) (placement n) (flipPlacement n)
      coveredFourColors (m 0 1) (m 0 2) (m 0 3) (m 1 2) (m 1 3) (m 2 3) := by
  decide +kernel

/-- A finite certificate selects the relabeling and factor orientation
for each mixed six-edge coloring. The Lean kernel checks the selected rule. -/
theorem four_color_classification (a : Fin 6 → Fin 3)
    (h₁ : ∃ i,a i = 1) (h₂ : ∃ i,a i = 2) :
    ∃ row : Fin 24,∃ flip : Bool,
      let m := colorAfter a row flip
      coveredFourColors (m 0 1) (m 0 2) (m 0 3) (m 1 2) (m 1 3) (m 2 3) := by
  obtain ⟨n,rfl⟩ := fourDigit_surj a
  exact ⟨placement n,flipPlacement n,check_four_certificate n h₁ h₂⟩

end NonorthogonalSums

#print axioms NonorthogonalSums.four_color_classification
