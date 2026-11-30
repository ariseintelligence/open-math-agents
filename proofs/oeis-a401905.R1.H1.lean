import OMAReductions.R_oeis_a401905_R1

open OMA.S_oeis_a401905

namespace A401905Witness

private def addFusion (values : List ℚ) (indices : ℕ × ℕ) : Option (List ℚ) := do
  let a ← values[indices.1]?
  let b ← values[indices.2]?
  if |a - b| < 1 then
    some (values ++ [(a + b + 1) / 2])
  else none

private def run : List (ℕ × ℕ) → List ℚ → Option (List ℚ)
  | [], values => some values
  | step :: steps, values => addFusion values step >>= run steps

private theorem fusible_addFusion {values result : List ℚ} {indices : ℕ × ℕ}
    (hvalues : ∀ x ∈ values, Fusible x) (hresult : addFusion values indices = some result) :
    ∀ y ∈ result, Fusible y := by
  cases ha : values[indices.1]? with
  | none => simp [addFusion, ha] at hresult
  | some a =>
    cases hb : values[indices.2]? with
    | none => simp [addFusion, ha, hb] at hresult
    | some b =>
      by_cases hab : |a - b| < 1
      · have h : values ++ [(a + b + 1) / 2] = result := by
          simpa [addFusion, ha, hb, hab] using hresult
        subst result
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hvalues y hy
        · have hy' := List.mem_singleton.mp hy
          subst y
          intro S hzero hclosed
          exact hclosed a (hvalues a (List.mem_of_getElem? ha) S hzero hclosed)
            b (hvalues b (List.mem_of_getElem? hb) S hzero hclosed) hab
      · simp [addFusion, ha, hb, hab] at hresult

private theorem fusible_run {steps : List (ℕ × ℕ)} {values result : List ℚ}
    (hvalues : ∀ x ∈ values, Fusible x) (hresult : run steps values = some result) :
    ∀ y ∈ result, Fusible y := by
  induction steps generalizing values with
  | nil =>
    have heq : values = result := by simpa [run] using hresult
    exact heq ▸ hvalues
  | cons step steps ih =>
    cases hstep : addFusion values step with
    | none => simp [run, hstep] at hresult
    | some next =>
      exact ih (fusible_addFusion hvalues hstep) (by simpa [run, hstep] using hresult)

/-- Start at index 0 with the rational 0. Each pair appends one legal fusion of
two earlier values. The last operation produces the candidate over 5/2.
The indices were found using the meek-successor construction of Erickson,
Nivasch and Xu (LMCS 18(3), 2022, Section 7). -/
private def certificate : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (2, 0), (2, 3), (2, 4), (3, 0), (6, 0), (7, 0),
   (7, 8), (8, 0), (6, 10), (10, 0), (3, 12), (12, 0), (2, 14), (14, 0),
   (1, 16), (16, 0), (18, 0), (19, 0), (19, 20), (19, 21), (19, 22),
   (19, 23), (19, 24), (19, 25), (19, 26), (19, 27), (19, 28), (19, 29),
   (19, 30), (19, 31), (17, 32), (17, 33), (17, 34), (17, 35), (17, 36),
   (17, 37), (17, 38), (17, 39), (17, 40), (15, 41), (15, 42), (15, 43),
   (15, 44), (15, 45), (15, 46), (15, 47), (13, 48), (13, 49), (13, 50),
   (13, 51), (13, 52), (11, 53), (11, 54), (11, 55), (9, 56), (5, 57)]

private theorem candidate_fusible : Fusible (5 / 2 + 1 / 2 ^ 51 : ℚ) := by
  have hcheck :
      (run certificate [0]).any (fun xs => xs.contains (5 / 2 + 1 / 2 ^ 51 : ℚ)) =
        true := by decide +kernel
  cases hrun : run certificate [0] with
  | none => simp [hrun] at hcheck
  | some result =>
    have hzero : ∀ x ∈ ([0] : List ℚ), Fusible x := by
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact fun _ hz _ => hz
    exact fusible_run hzero hrun _ (by simpa [hrun] using hcheck)

end A401905Witness

theorem OMA.solution : OMA.R_oeis_a401905_R1.H1 := by
  change Fusible (5 / 2 + 1 / 2 ^ 51 : ℚ) ∧ 5 / 2 < 5 / 2 + 1 / 2 ^ 51
  exact ⟨A401905Witness.candidate_fusible, by norm_num⟩