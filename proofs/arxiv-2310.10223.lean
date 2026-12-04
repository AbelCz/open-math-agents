import OMAStatements.S_arxiv_2310_10223

-- Problem: A Laurent Phenomenon for the Cayley Plane
-- Upstream: formal-conjectures statements/arxiv-2310.10223.lean:0 (declaration OMA.S_arxiv_2310_10223.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_10223.main := by
  intro a x z ha hx hz h1 h2 h3
  have px13 : x 13 = x 1 := by have := hx 1; norm_num at this; exact this
  have pa13 : a 13 = a 1 := by have := ha 1; norm_num at this; exact this
  have px14 : x 14 = x 2 := by have := hx 2; norm_num at this; exact this
  have pa14 : a 14 = a 2 := by have := ha 2; norm_num at this; exact this
  have px15 : x 15 = x 3 := by have := hx 3; norm_num at this; exact this
  have pa15 : a 15 = a 3 := by have := ha 3; norm_num at this; exact this
  have px16 : x 16 = x 4 := by have := hx 4; norm_num at this; exact this
  have pa16 : a 16 = a 4 := by have := ha 4; norm_num at this; exact this
  have px17 : x 17 = x 5 := by have := hx 5; norm_num at this; exact this
  have pa17 : a 17 = a 5 := by have := ha 5; norm_num at this; exact this
  have px18 : x 18 = x 6 := by have := hx 6; norm_num at this; exact this
  have pa18 : a 18 = a 6 := by have := ha 6; norm_num at this; exact this
  have px19 : x 19 = x 7 := by have := hx 7; norm_num at this; exact this
  have pa19 : a 19 = a 7 := by have := ha 7; norm_num at this; exact this
  have px20 : x 20 = x 8 := by have := hx 8; norm_num at this; exact this
  have pa20 : a 20 = a 8 := by have := ha 8; norm_num at this; exact this
  have px21 : x 21 = x 9 := by have := hx 9; norm_num at this; exact this
  have pa21 : a 21 = a 9 := by have := ha 9; norm_num at this; exact this
  have px22 : x 22 = x 10 := by have := hx 10; norm_num at this; exact this
  have pa22 : a 22 = a 10 := by have := ha 10; norm_num at this; exact this
  have px23 : x 23 = x 11 := by have := hx 11; norm_num at this; exact this
  have pa23 : a 23 = a 11 := by have := ha 11; norm_num at this; exact this
  have px24 : x 24 = x 12 := by have := hx 12; norm_num at this; exact this
  have pa24 : a 24 = a 12 := by have := ha 12; norm_num at this; exact this
  have pz4 : z 4 = z 1 := by have := hz 1; norm_num at this; exact this
  have pz5 : z 5 = z 2 := by have := hz 2; norm_num at this; exact this
  have pz6 : z 6 = z 3 := by have := hz 3; norm_num at this; exact this
  have pz7 : z 7 = z 4 := by have := hz 4; norm_num at this; exact this
  have pz8 : z 8 = z 5 := by have := hz 5; norm_num at this; exact this
  have pz9 : z 9 = z 6 := by have := hz 6; norm_num at this; exact this
  have pz10 : z 10 = z 7 := by have := hz 7; norm_num at this; exact this
  have pz11 : z 11 = z 8 := by have := hz 8; norm_num at this; exact this
  have pz12 : z 12 = z 9 := by have := hz 9; norm_num at this; exact this
  have pz13 : z 13 = z 10 := by have := hz 10; norm_num at this; exact this
  have pz14 : z 14 = z 11 := by have := hz 11; norm_num at this; exact this
  have pz15 : z 15 = z 12 := by have := hz 12; norm_num at this; exact this
  have pz16 : z 16 = z 13 := by have := hz 13; norm_num at this; exact this
  have pz17 : z 17 = z 14 := by have := hz 14; norm_num at this; exact this
  have pz18 : z 18 = z 15 := by have := hz 15; norm_num at this; exact this
  have pz19 : z 19 = z 16 := by have := hz 16; norm_num at this; exact this
  have pz20 : z 20 = z 17 := by have := hz 17; norm_num at this; exact this
  have pz21 : z 21 = z 18 := by have := hz 18; norm_num at this; exact this
  have pz22 : z 22 = z 19 := by have := hz 19; norm_num at this; exact this
  have pz23 : z 23 = z 20 := by have := hz 20; norm_num at this; exact this
  have pz24 : z 24 = z 21 := by have := hz 21; norm_num at this; exact this
  have r1_1 : x 2 * x 7 = a 7 * x 4 + a 2 * z 3 + a 9 * x 5 + a 4 * a 12 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h1 1
  have r1_10 : x 11 * x 4 = a 4 * x 1 + a 11 * z 3 + a 6 * x 2 + a 1 * a 9 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h1 10
  have r1_11 : x 12 * x 5 = a 5 * x 2 + a 12 * z 1 + a 7 * x 3 + a 2 * a 10 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h1 11
  have r1_2 : x 3 * x 8 = a 8 * x 5 + a 3 * z 1 + a 10 * x 6 + a 5 * a 1 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h1 2
  have r1_3 : x 4 * x 9 = a 9 * x 6 + a 4 * z 2 + a 11 * x 7 + a 6 * a 2 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h1 3
  have r1_4 : x 5 * x 10 = a 10 * x 7 + a 5 * z 3 + a 12 * x 8 + a 7 * a 3 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h1 4
  have r1_5 : x 6 * x 11 = a 11 * x 8 + a 6 * z 1 + a 1 * x 9 + a 8 * a 4 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h1 5
  have r1_8 : x 9 * x 2 = a 2 * x 11 + a 9 * z 1 + a 4 * x 12 + a 11 * a 7 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h1 8
  have r1_9 : x 10 * x 3 = a 3 * x 12 + a 10 * z 2 + a 5 * x 1 + a 12 * a 8 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h1 9
  have r2_0 : x 1 * x 5 = x 3 * z 3 - a 3 * x 2 - a 10 * x 4 + a 1 * a 12 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h2 0
  have r2_11 : x 12 * x 4 = x 2 * z 2 - a 2 * x 1 - a 9 * x 3 + a 12 * a 11 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h2 11
  have r2_2 : x 3 * x 7 = x 5 * z 2 - a 5 * x 4 - a 12 * x 6 + a 3 * a 2 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h2 2
  have r2_6 : x 7 * x 11 = x 9 * z 3 - a 9 * x 8 - a 4 * x 10 + a 7 * a 6 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h2 6
  have r2_8 : x 9 * x 1 = x 11 * z 2 - a 11 * x 10 - a 6 * x 12 + a 9 * a 8 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h2 8
  have r3_1 : z 2 * z 3 = x 4 * x 10 + x 7 * x 1 + a 3 * a 9 + a 6 * a 12 := by
    simpa [px13, pa13, px14, pa14, px15, pa15, px16, pa16, px17, pa17, px18, pa18, px19, pa19, px20, pa20, px21, pa21, px22, pa22, px23, pa23, px24, pa24, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24] using h3 1
  refine ⟨?_, ?_⟩
  · unfold OMA.S_arxiv_2310_10223.y
    norm_num
    linear_combination (x 2*x 3) * r3_1 + (x 1*x 3) * r1_1 + (a 9*x 3) * r2_0 + (x 2*x 4) * r1_9 + (a 3*x 2) * r2_11
  · unfold OMA.S_arxiv_2310_10223.u
    norm_num
    rw [pa14]
    linear_combination (-x 9/2) * r2_0 + (a 3/2) * r1_8 + (a 10/2) * r1_3 + (x 11/2) * r2_2 + (-a 5/2) * r1_10 + (-a 12/2) * r1_5 + (x 3/2) * r2_6 + (-x 5/2) * r2_8 + (-a 4/2) * r1_9 + (a 6/2) * r1_11 + (-a 9/2) * r1_2 + (a 11/2) * r1_4
