/-
Copyright 2026 Hong Haomiao (洪浩淼).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of vertices of maximum eccentricity. -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

/-- `distEven G v` counts the vertices at even distance from `v` in `G`. This is
DeLaVina's `dist_even(v)` invariant appearing in several WOWII conjectures.
Distance zero is even, so `v` itself is always counted. -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture107

open SimpleGraph

private def counterAdjBool (u v : Fin 10) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  ((a == 0 || a == 1) && b == 6) ||
  ((a == 2 || a == 3 || a == 4) && (b == 7 || b == 8 || b == 9)) ||
  (a == 5 && b == 9) ||
  (a == 6 && (b == 7 || b == 8 || b == 9))

private def counterGraph : SimpleGraph (Fin 10) where
  Adj u v := counterAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel counterGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (counterAdjBool u v = true))

private def distMat (u v : Fin 10) : ℕ :=
  let row : List ℕ :=
    match u.val with
    | 0 => [0, 2, 3, 3, 3, 3, 1, 2, 2, 2]
    | 1 => [2, 0, 3, 3, 3, 3, 1, 2, 2, 2]
    | 2 => [3, 3, 0, 2, 2, 2, 2, 1, 1, 1]
    | 3 => [3, 3, 2, 0, 2, 2, 2, 1, 1, 1]
    | 4 => [3, 3, 2, 2, 0, 2, 2, 1, 1, 1]
    | 5 => [3, 3, 2, 2, 2, 0, 2, 3, 3, 1]
    | 6 => [1, 1, 2, 2, 2, 2, 0, 1, 1, 1]
    | 7 => [2, 2, 1, 1, 1, 3, 1, 0, 2, 2]
    | 8 => [2, 2, 1, 1, 1, 3, 1, 2, 0, 2]
    | _ => [2, 2, 1, 1, 1, 1, 1, 2, 2, 0]
  row.getD v.val 0

private lemma distMat_self (u : Fin 10) : distMat u u = 0 := by
  fin_cases u <;> rfl

private lemma distMat_lip (u v w : Fin 10) (h : counterGraph.Adj u v) :
    distMat u w ≤ distMat v w + 1 := by
  revert h
  fin_cases u <;> fin_cases v <;> fin_cases w <;> decide

private lemma distMat_zero_eq (u v : Fin 10) (h : distMat u v = 0) : u = v := by
  revert h
  fin_cases u <;> fin_cases v <;> decide

private lemma distMat_step (u v : Fin 10) (h : 0 < distMat u v) :
    ∃ w : Fin 10, counterGraph.Adj u w ∧ distMat w v + 1 = distMat u v := by
  revert h
  fin_cases u <;> fin_cases v <;> decide

private lemma distMat_le_walk_length :
    ∀ {u v : Fin 10} (p : counterGraph.Walk u v), distMat u v ≤ p.length
  | u, _, .nil => by rw [distMat_self]; exact Nat.zero_le _
  | u, v, @Walk.cons _ _ _ w _ hadj q => by
    have ih := distMat_le_walk_length q
    have hlip := distMat_lip u w v hadj
    simp only [Walk.length_cons]
    omega

private lemma exists_walk_of_distMat :
    ∀ (k : ℕ) (u v : Fin 10), distMat u v = k →
      ∃ p : counterGraph.Walk u v, p.length = k
  | 0, u, v, h => by
    obtain rfl := distMat_zero_eq u v h
    exact ⟨.nil, rfl⟩
  | k + 1, u, v, h => by
    obtain ⟨w, hadj, hw⟩ := distMat_step u v (by omega)
    obtain ⟨q, hq⟩ := exists_walk_of_distMat k w v (by omega)
    exact ⟨.cons hadj q, by simp [hq]⟩

private lemma counterGraph_connected : counterGraph.Connected := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, _⟩ := exists_walk_of_distMat (distMat u v) u v rfl
  exact ⟨p⟩

private lemma dist_eq_distMat (u v : Fin 10) : counterGraph.dist u v = distMat u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_of_distMat (distMat u v) u v rfl
    exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := counterGraph_connected.exists_walk_length_eq_dist u v
    exact hp ▸ distMat_le_walk_length p

private lemma edist_eq_distMat (u v : Fin 10) : counterGraph.edist u v = (distMat u v : ℕ∞) := by
  rw [← (counterGraph_connected.preconnected u v).coe_dist_eq_edist, dist_eq_distMat]

private lemma eccent_eq (u : Fin 10) :
    counterGraph.eccent u = ((Finset.univ.sup (distMat u) : ℕ) : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro v
    rw [edist_eq_distMat]
    exact_mod_cast Finset.le_sup (f := distMat u) (Finset.mem_univ v)
  · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 10))
      Finset.univ_nonempty (distMat u)
    rw [hv, ← edist_eq_distMat]
    exact SimpleGraph.edist_le_eccent

private lemma ediam_eq : counterGraph.ediam = (3 : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.ediam_le_iff]
    intro u v
    rw [edist_eq_distMat]
    have hle : distMat u v ≤ 3 := by
      fin_cases u <;> fin_cases v <;> decide
    exact_mod_cast hle
  · have h3 : counterGraph.edist 0 2 = (3 : ℕ∞) := by
      rw [edist_eq_distMat]; rfl
    rw [← h3]
    exact SimpleGraph.edist_le_ediam

private lemma mem_maxEccentricityVertices_iff (v : Fin 10) :
    v ∈ counterGraph.maxEccentricityVertices ↔ Finset.univ.sup (distMat v) = 3 := by
  unfold SimpleGraph.maxEccentricityVertices
  simp only [Set.mem_ofPred_eq, eccent_eq, ediam_eq]
  exact_mod_cast Iff.rfl

private lemma distEven_eq_five (v : Fin 10) : counterGraph.distEven v = 5 := by
  unfold SimpleGraph.distEven
  have hfilt : (Finset.univ.filter fun w : Fin 10 => Even (counterGraph.dist v w)) =
      (Finset.univ.filter fun w : Fin 10 => distMat v w % 2 = 0) := by
    ext w
    simp [dist_eq_distMat, Nat.even_iff]
  rw [hfilt]
  fin_cases v <;> decide

private lemma indepNum_ge_six : 6 ≤ counterGraph.indepNum := by
  have hind : counterGraph.IsNIndepSet 6 ({0, 1, 2, 3, 4, 5} : Finset (Fin 10)) := by
    refine ⟨?_, by decide⟩
    intro u hu v hv _
    revert hu hv
    fin_cases u <;> fin_cases v <;> decide
  unfold SimpleGraph.indepNum
  refine le_csSup ⟨10, ?_⟩ ⟨_, hind⟩
  rintro n ⟨s, _, rfl⟩
  exact s.card_le_univ

open scoped Classical in
/--
WOWII Conjecture 107 claims that for a simple connected graph $G$,
$$\alpha(G) \le \max_v \mathrm{dist}_{\mathrm{even}}(v) \cdot
\left\lceil \tfrac{1}{2} \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$
where $\alpha(G)$ is the independence number, $\mathrm{dist}_{\mathrm{even}}(v)$ is the number of
vertices at even distance from $v$ (including $v$), $B$ is the periphery (the vertices of largest
eccentricity) and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the positive distances
$d(b, v)$ over ordered pairs with $b \in B$. The statement assumes two vertices, since $K_1$ gives
$1 \le 0$.

The claim is false.
-/
theorem conjecture107 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (G.indepNum : ℤ) ≤ Finset.univ.sup (fun v => G.distEven v) * ⌈avgB / 2⌉ := by
  intro hall
  have hbound := hall (Fin 10) counterGraph counterGraph_connected
  dsimp only at hbound
  have hB : (Finset.univ.filter fun v : Fin 10 => v ∈ counterGraph.maxEccentricityVertices) =
      {0, 1, 2, 3, 4, 5, 7, 8} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_maxEccentricityVertices_iff]
    fin_cases v <;> decide
  have hPB_eq :
      (((Finset.univ.filter fun v : Fin 10 => v ∈ counterGraph.maxEccentricityVertices) ×ˢ
        Finset.univ).filter fun p => 0 < counterGraph.dist p.1 p.2) =
      ((({0, 1, 2, 3, 4, 5, 7, 8} : Finset (Fin 10)) ×ˢ Finset.univ).filter fun p =>
        0 < distMat p.1 p.2) := by
    rw [hB]
    ext p
    simp [dist_eq_distMat]
  rw [hPB_eq] at hbound
  have hsum_nat :
      (∑ p ∈ ((({0, 1, 2, 3, 4, 5, 7, 8} : Finset (Fin 10)) ×ˢ Finset.univ).filter fun p =>
        0 < distMat p.1 p.2), counterGraph.dist p.1 p.2) = 144 := by
    have hcongr :
        (∑ p ∈ ((({0, 1, 2, 3, 4, 5, 7, 8} : Finset (Fin 10)) ×ˢ Finset.univ).filter fun p =>
          0 < distMat p.1 p.2), counterGraph.dist p.1 p.2) =
        (∑ p ∈ ((({0, 1, 2, 3, 4, 5, 7, 8} : Finset (Fin 10)) ×ˢ Finset.univ).filter fun p =>
          0 < distMat p.1 p.2), distMat p.1 p.2) :=
      Finset.sum_congr rfl fun p _ => dist_eq_distMat p.1 p.2
    rw [hcongr]
    decide
  have hsum_real :
      (∑ p ∈ ((({0, 1, 2, 3, 4, 5, 7, 8} : Finset (Fin 10)) ×ˢ Finset.univ).filter fun p =>
        0 < distMat p.1 p.2), (counterGraph.dist p.1 p.2 : ℝ)) = 144 := by
    rw [← Nat.cast_sum, hsum_nat]
    norm_num
  have hcard :
      (((({0, 1, 2, 3, 4, 5, 7, 8} : Finset (Fin 10)) ×ˢ Finset.univ).filter fun p =>
        0 < distMat p.1 p.2).card) = 72 := by
    decide
  rw [hsum_real, hcard] at hbound
  have hsup : Finset.univ.sup (fun v : Fin 10 => counterGraph.distEven v) = 5 := by
    have : (fun v : Fin 10 => counterGraph.distEven v) = fun _ => 5 := funext distEven_eq_five
    rw [this]
    decide
  rw [hsup] at hbound
  have hceil : ⌈((144 : ℝ) / (72 : ℕ)) / 2⌉ = (1 : ℤ) := by
    have : ((144 : ℝ) / (72 : ℕ)) / 2 = (1 : ℤ) := by norm_num
    rw [this, Int.ceil_intCast]
  rw [hceil] at hbound
  have hind : (6 : ℤ) ≤ (counterGraph.indepNum : ℤ) := by exact_mod_cast indepNum_ge_six
  omega

end WrittenOnTheWallII.GraphConjecture107
