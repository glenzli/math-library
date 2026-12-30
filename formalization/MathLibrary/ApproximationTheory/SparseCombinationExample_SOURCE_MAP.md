# Approximation theory — Ch.72 shell count, actual constant exactness, signed weight and example

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent source line66; exercise2 lines125–129 and full answer3954–3973.

- 66–66 theorem h-0e0b4bdd07c11c09: 真实组合壳层像集基数≤d；任意实际张量梯形 Q_j 常数1响应1，每个差值张量常数响应只在全零层为1，A_L1=1；正负组合并不确保实际合并权重均非负，二维L=2原点属于真实网格、真实合并权重−1/4。 复用真实 mResponse 单频零层和真实组合 shell；零延拓权重 sWeight 由实际稀疏采样证明，按二维层和第一坐标精确有限双射累加，原点权重严格计算，非抽象负系数。
- 125–129 exercise h-ea9395a48bcb5393: 完整配答：对任意函数真实差值张量展开，合法坐标子集与正负符号、|ell|=|j|+|epsilon|、实际重组和系数截断，m<0 排除、m≥d系数0，m<d交错二项式，准确壳层式；真实三维 L=1 的三个单位层张量减去2倍零层张量，常数响应3−2=1。 复用上一批已严格验证的实际组合表达与 Mathlib 交错二项式，真实三维 oSparse 有限层集显式等于四个向量，逐项符号和常数均内核计算；不把具体例当成抽象形式。
