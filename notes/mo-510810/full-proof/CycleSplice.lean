import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation

namespace CycleReturn

open Function

/-- An orbit segment whose vertices, including both endpoints, satisfy a predicate. -/
def OrbitSegment {α : Type*} (f : α → α) (allowed : α → Prop) (a b : α) : Prop :=
  ∃ n : ℕ, f^[n] a = b ∧ ∀ j ≤ n, allowed (f^[j] a)

namespace OrbitSegment

variable {α : Type*} {f : α → α} {allowed : α → Prop} {a b c : α}

theorem refl (ha : allowed a) : OrbitSegment f allowed a a := by
  refine ⟨0, rfl, ?_⟩
  intro j hj
  have : j = 0 := by omega
  simpa [this] using ha

theorem single (step : f a = b) (ha : allowed a) (hb : allowed b) :
    OrbitSegment f allowed a b := by
  refine ⟨1, by simpa using step, ?_⟩
  intro j hj
  have cases : j = 0 ∨ j = 1 := by omega
  rcases cases with rfl | rfl
  · simpa using ha
  · simpa [step] using hb

theorem trans (first : OrbitSegment f allowed a b) (last : OrbitSegment f allowed b c) :
    OrbitSegment f allowed a c := by
  obtain ⟨m, hm, pm⟩ := first
  obtain ⟨n, hn, pn⟩ := last
  refine ⟨n+m, by rw [iterate_add_apply, hm, hn], ?_⟩
  intro j hj
  by_cases hjm : j ≤ m
  · exact pm j hjm
  · have repr : j = j-m+m := by omega
    have atJ : f^[j] a = f^[j-m] b :=
      calc
        f^[j] a = f^[j-m+m] a := congrArg (fun i => f^[i] a) repr
        _ = f^[j-m] b := by rw [iterate_add_apply, hm]
    rw [atJ]
    exact pn _ (by omega)

end OrbitSegment

variable {α β : Type*}

/-- A function with an orbit from each vertex to every other vertex is injective. -/
theorem single_orbit_injective (f : α → α)
    (reach : ∀ a b, ∃ n : ℕ, f^[n] a = b) : Injective f := by
  intro x y equal
  obtain ⟨p, period⟩ := reach (f x) x
  obtain ⟨n, rfl⟩ := reach x y
  have returnX : f^[p+1] x = x := by simpa [iterate_succ_apply] using period
  have returnY : f^[p+1] (f^[n] x) = f^[n] x := by
    calc
      f^[p+1] (f^[n] x) = f^[p+1+n] x := (iterate_add_apply f _ _ _).symm
      _ = f^[n+(p+1)] x := congrArg (fun k => f^[k] x) (Nat.add_comm _ _)
      _ = f^[n] x := by rw [iterate_add_apply, returnX]
  calc
    x = f^[p] (f x) := period.symm
    _ = f^[p] (f (f^[n] x)) := congrArg (f^[p]) equal
    _ = f^[n] x := by simpa [iterate_succ_apply] using returnY

/-- A first orbit segment survives a change to the graph when each changed
vertex lies on a return segment to its start or on a segment beyond its end. -/
theorem preserve_first_passage (f : α → α) (injective : Injective f)
    (r : β → β → Prop) (embed : α → β) (a b : α) (reachable : ∃ n : ℕ, f^[n] a = b)
    (step : ∀ x, r (embed x) (embed (f x)) ∨
      (x ≠ a ∧ OrbitSegment f (· ≠ b) x a) ∨ OrbitSegment f (· ≠ a) b x) :
    Relation.ReflTransGen r (embed a) (embed b) := by
  classical
  let n := Nat.find reachable
  have finish : f^[n] a = b := Nat.find_spec reachable
  have earlier (j : ℕ) (hj : j < n) : f^[j] a ≠ b :=
    fun hit => (Nat.not_le_of_gt hj) (Nat.find_min' reachable hit)
  have before (j : ℕ) (hj : j < n) :
      r (embed (f^[j] a)) (embed (f (f^[j] a))) := by
    rcases step (f^[j] a) with survives | ⟨different, k, returns, excludes⟩ | ⟨k, arrives, excludes⟩
    · exact survives
    · have jPos : 0 < j := by
        by_cases zero : j = 0
        · exact (different (by simp [zero])).elim
        · omega
      have endFromHere : f^[n-j] (f^[j] a) = b := by
        rw [← iterate_add_apply, Nat.sub_add_cancel (by omega : j ≤ n)]
        exact finish
      have exits : k < n-j := by
        by_cases inside : n-j ≤ k
        · exact (excludes (n-j) inside endFromHere).elim
        · omega
      have rest : f^[n-j-k] a = b := by
        calc
          f^[n-j-k] a = f^[n-j-k] (f^[k] (f^[j] a)) := by rw [returns]
          _ = f^[n-j-k+k] (f^[j] a) := (iterate_add_apply f _ _ _).symm
          _ = b := by rw [Nat.sub_add_cancel (by omega : k ≤ n-j), endFromHere]
      exact (earlier _ (by omega) rest).elim
    · by_cases kj : k ≤ j
      · have equality : f^[k] (f^[j-k] a) = f^[k] b := by
          rw [← iterate_add_apply, Nat.add_sub_of_le kj, arrives]
        exact (earlier (j-k) (by omega) (injective.iterate k equality)).elim
      · have equality : f^[j] (f^[k-j] b) = f^[j] a := by
          rw [← iterate_add_apply, Nat.add_sub_of_le (by omega : j ≤ k), arrives]
        exact (excludes (k-j) (by omega) (injective.iterate j equality)).elim
  have pathPrefix (j : ℕ) (hj : j ≤ n) : Relation.ReflTransGen r (embed a) (embed (f^[j] a)) := by
    induction j with
    | zero => exact .refl
    | succ j ih =>
        rw [iterate_succ_apply']
        exact (ih (by omega)).tail (before j (by omega))
  simpa only [finish] using pathPrefix n (le_refl n)

end CycleReturn
