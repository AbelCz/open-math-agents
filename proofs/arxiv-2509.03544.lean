import OMAStatements.S_arxiv_2509_03544

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_03544.main) := by
  decide +kernel
