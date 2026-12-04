import OMAStatements.S_mo_222862
import Mathlib

open Filter Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_222862.main := by
  intro f M hpos hmono _ t hf hM g
  refine ⟨hf.rpow hM (Or.inl (hpos t).ne'), ?_, ?_⟩
  · intro fLeft mLeft hfl hml
    have hge : f (t - 1) ≤ fLeft := by
      refine ge_of_tendsto hfl ?_
      have : Ioo (t - 1) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (by linarith)
      filter_upwards [this] with s hs
      exact hmono hs.1.le
    have hfl0 : fLeft ≠ 0 := (lt_of_lt_of_le (hpos _) hge).ne'
    exact tendsto_const_nhds.sub (hfl.rpow hml (Or.inl hfl0))
  · intro df dM hdf hdM
    exact hdf.rpow hdM (hpos t)
