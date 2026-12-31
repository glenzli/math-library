# Approximation theory — Ch.73 actual weighted grid lower bound, asymptotic and full Exercise3

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent complete source lines111–117; exercise3 lines159–163 and full answer4075–4091.

- 111–117 theorem h-a1a187f6f6d8c26a: 实际加权网格下界：所有高平滑坐标置零且临界坐标为正、和L的差层向量由真正 lFill 注入实际 jIndex，L≥m时恰 binom(L−1,m−1) 个且每个差层张量2^(L−m) 个节点，实际差层互斥使 N_L^w≥2^(L−m) binom(L−1,m−1)。固定参数下结合已验实际正余隙上界，真实点数双边阶 2^L(1+L)^(m−1)，统一充分大 L≥2m、显式正上下常数。 利用已验 sPositive 正整数临界层、真实 lFill/lCrit 左逆与成本恒等式、真差层乘积在R/S分解；精确子集计数、组合数下界和已验 b_upper 得双边阶，不把虚构网格或额外输入当作已证结论。仅计111–117。
- 159–163 exercise h-87fd074ccd77c291: 完整配答：实际加权差层网格互斥并及精确N，真临界方向有限分组、点数上界和真正正临界层下界、两个严格几何余隙分别为 w_i−1>0 和 s_i−tw_i>0，相应有限几何积；任一等号造成相应余隙级数实际非 Summable（非声称实际有限网格发散）。 复用独立已验实际网格 a_grid_difference_partition/a_grid_exact_count、b_grouped_upper/b_upper、两余隙几何和及饱和发散与本章实际临界注入下界，原题及完整4075–4091配答所有结论闭合。
