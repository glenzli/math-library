# Approximation theory — Ch.75 true multidimensional minimal layer and merged weight

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete source28–35; no paired exercise claimed.

- 28–35 theorem h-ed2414b1dc76cd87: 真实任意维稀疏公共网格rGrid每点有唯一最小多层j，坐标x_i∈H_{j_i}；真实张量网格含点恰各j_i≤l_i，总最小层q=Σj_i≤L恰在实际公共网格，不排除零合并权重点。真正合并实权重bWeight=2^(−q)c_{d,L−q}，c_{d,t}是全部u_i≥0、Σu≤t的实际有限∏gV(u_i)和；真实规则oA为这些公共实权重的有限加权和。 复用真网格覆盖/互斥，逐坐标最小层得到唯一性；不容纳该节点的各张量实际点权重为零，允许层l↔j+u有严格有限双射及预算差，实际权重因子g_normalized_weight乘积导出2^(−q)因子，真实bWeight及oA合并等式。仅计28–35，不计37起真实生成函数、系数界和Ex2。
