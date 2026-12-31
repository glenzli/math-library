# Approximation theory — Ch.73 actual weighted grid union and exact disjoint difference-layer count

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent complete source lines86–91; no exercise counted.

- 86–91 theorem h-9889d44627442305: 实际带权预算索引 jIndex 对应的真实张量 dyadic 网格并及点数；正权重保证向下封闭，每个实际采样点按逐坐标最小差层重标仍在预算；真实差层张量互斥且覆盖完整网格，精确 N_L^w=Σ_{l∈I_L}∏ h_{l_i}，h_0=1,h_l=2^(l−1)；附单调及等权退化、未去重上界。 复用已验真实 jIndex、rH/rHGrid、逐坐标嵌套差层及不交，实际有限并基数而非替代的抽象计数。只计86–91独立正文，原配答4077支持此部分，不计仍需上下界的完整Ex3。
