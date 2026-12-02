import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_194_aux

private def entry (c d z : ℂ) (i : Fin 5) (j : Fin 4) : ℂ :=
  1 + (if i.val = 4 then d * (if j.val = 0 then 1 else if j.val = 1 then -1 else 0)
    else c * (if j.val = i.val then 1 else if j.val = (i.val + 1) % 4 then z
      else if j.val = (i.val + 2) % 4 then -z else -1))

def term (c d z : ℂ) (f : Fin 4 → Fin 5) : ℂ := ∏ j, entry c d z (f j) j

private def assignments : List (Fin 4 → Fin 5) := [
  ![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 1, 3, 2], ![0, 1, 3, 4], ![0, 1, 4, 2],
  ![0, 1, 4, 3], ![0, 2, 1, 3], ![0, 2, 1, 4], ![0, 2, 3, 1], ![0, 2, 3, 4],
  ![0, 2, 4, 1], ![0, 2, 4, 3], ![0, 3, 1, 2], ![0, 3, 1, 4], ![0, 3, 2, 1],
  ![0, 3, 2, 4], ![0, 3, 4, 1], ![0, 3, 4, 2], ![0, 4, 1, 2], ![0, 4, 1, 3],
  ![0, 4, 2, 1], ![0, 4, 2, 3], ![0, 4, 3, 1], ![0, 4, 3, 2], ![1, 0, 2, 3],
  ![1, 0, 2, 4], ![1, 0, 3, 2], ![1, 0, 3, 4], ![1, 0, 4, 2], ![1, 0, 4, 3],
  ![1, 2, 0, 3], ![1, 2, 0, 4], ![1, 2, 3, 0], ![1, 2, 3, 4], ![1, 2, 4, 0],
  ![1, 2, 4, 3], ![1, 3, 0, 2], ![1, 3, 0, 4], ![1, 3, 2, 0], ![1, 3, 2, 4],
  ![1, 3, 4, 0], ![1, 3, 4, 2], ![1, 4, 0, 2], ![1, 4, 0, 3], ![1, 4, 2, 0],
  ![1, 4, 2, 3], ![1, 4, 3, 0], ![1, 4, 3, 2], ![2, 0, 1, 3], ![2, 0, 1, 4],
  ![2, 0, 3, 1], ![2, 0, 3, 4], ![2, 0, 4, 1], ![2, 0, 4, 3], ![2, 1, 0, 3],
  ![2, 1, 0, 4], ![2, 1, 3, 0], ![2, 1, 3, 4], ![2, 1, 4, 0], ![2, 1, 4, 3],
  ![2, 3, 0, 1], ![2, 3, 0, 4], ![2, 3, 1, 0], ![2, 3, 1, 4], ![2, 3, 4, 0],
  ![2, 3, 4, 1], ![2, 4, 0, 1], ![2, 4, 0, 3], ![2, 4, 1, 0], ![2, 4, 1, 3],
  ![2, 4, 3, 0], ![2, 4, 3, 1], ![3, 0, 1, 2], ![3, 0, 1, 4], ![3, 0, 2, 1],
  ![3, 0, 2, 4], ![3, 0, 4, 1], ![3, 0, 4, 2], ![3, 1, 0, 2], ![3, 1, 0, 4],
  ![3, 1, 2, 0], ![3, 1, 2, 4], ![3, 1, 4, 0], ![3, 1, 4, 2], ![3, 2, 0, 1],
  ![3, 2, 0, 4], ![3, 2, 1, 0], ![3, 2, 1, 4], ![3, 2, 4, 0], ![3, 2, 4, 1],
  ![3, 4, 0, 1], ![3, 4, 0, 2], ![3, 4, 1, 0], ![3, 4, 1, 2], ![3, 4, 2, 0],
  ![3, 4, 2, 1], ![4, 0, 1, 2], ![4, 0, 1, 3], ![4, 0, 2, 1], ![4, 0, 2, 3],
  ![4, 0, 3, 1], ![4, 0, 3, 2], ![4, 1, 0, 2], ![4, 1, 0, 3], ![4, 1, 2, 0],
  ![4, 1, 2, 3], ![4, 1, 3, 0], ![4, 1, 3, 2], ![4, 2, 0, 1], ![4, 2, 0, 3],
  ![4, 2, 1, 0], ![4, 2, 1, 3], ![4, 2, 3, 0], ![4, 2, 3, 1], ![4, 3, 0, 1],
  ![4, 3, 0, 2], ![4, 3, 1, 0], ![4, 3, 1, 2], ![4, 3, 2, 0], ![4, 3, 2, 1]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem assignments_complete : ∀ f : Fin 4 → Fin 5, f ∈ assignments ↔ Function.Injective f := by
  change ∀ f : Fin 4 → Fin 5, f ∈ assignments ↔ ∀ a b, f a = f b → a = b
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem assignments_distinct : assignments.Nodup := by decide +kernel

private theorem sum_assignments (g : (Fin 4 → Fin 5) → ℂ) :
    (∑ f : Fin 4 ↪ Fin 5, g f) = (assignments.map g).sum := by
  classical
  let e := (Equiv.subtypeInjectiveEquivEmbedding (Fin 4) (Fin 5)).symm
  calc
    (∑ f : Fin 4 ↪ Fin 5, g f) = ∑ f : {f : Fin 4 → Fin 5 // Function.Injective f}, g f.val :=
      Fintype.sum_equiv e _ _ (by intro f; rfl)
    _ = ∑ f ∈ assignments.toFinset, g f :=
      (Finset.sum_subtype _ (fun f => List.mem_toFinset.trans (assignments_complete f)) _).symm
    _ = (assignments.map g).sum := List.sum_toFinset _ assignments_distinct

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem expansion (c d z : ℂ) :
    (∑ f : Fin 4 ↪ Fin 5, term c d z f) =
      120 + (1 + z ^ 2) * (24 * c ^ 2 + (2 - 8 * z + 2 * z ^ 2) * c ^ 4) := by
  rw [sum_assignments]
  norm_num [assignments, term, Fin.prod_univ_succ, entry]
  ring

end PEqualNP.Outside.L_gct_194_aux

theorem PEqualNP.Outside.L_gct_194 : (∀ c d : ℂ, (∑ f : Fin 4 ↪ Fin 5, ∏ j : Fin 4, (1 + (if (f j).val = 4 then d * (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0) else c * (if j.val = (f j).val then (1 : ℂ) else if j.val = ((f j).val + 1) % 4 then Complex.I else if j.val = ((f j).val + 2) % 4 then -Complex.I else -1)))) = 120) := by
  intro c d
  change (∑ f : Fin 4 ↪ Fin 5, PEqualNP.Outside.L_gct_194_aux.term c d Complex.I f) = 120
  rw [PEqualNP.Outside.L_gct_194_aux.expansion, Complex.I_sq]
  ring
