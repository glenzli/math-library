# 第36章练习36.3：黄金负范数方框及第一象限计数

[题面](../../../books/classical-number-theory/36_logarithmic_counts_of_indefinite_representations.md) 78–82 行；[配答](../../../books/classical-number-theory/SOLUTIONS.md) 1940–1949 行；固定修订 83557766cc91383beb8d514e1de88083b5494b33。

原黄金二次型 $F(X,Y)=X^2-XY-Y^2=-1$ 的真实半开区间：$u=-1/v$, $1\le v<U=\varphi^2$；由 $U+U^{-1}=3$ 得 $2\le v-u<3$，所以 $2/\sqrt5\le Y<3/\sqrt5<2$，唯一整数代表 $(1,1)$。实际整数保持矩阵及其全部有符号整数幂给出所有解且不重复。根坐标严格为 $v_k=\varphi U^k,u_k=\psi U^{-k}$，$\sqrt5Y_k=v_k-u_k>0$；$\sqrt5 X_k=U^{k+1}-U^{-(k+1)}$，因此 v 正的第一象限恰对应 $k\ge0$，负根整体变号的 Y 为负。直接利用真实根坐标、反解和高度，证明 $U^{|k|}/6\le H\le4U^{|k|}$。真实方框及第一象限有限集成员与原方程、坐标绝对值高度及严格正坐标完整双向对应；用指数区间上下界夹出实际集合基数，同时给出对所有实 $R\ge4$ 的 $4\log R/\log U$ 与 $\log R/\log U$ 主项误差的统一显式常数界。无未经证明的一般计数公式。

[来源索引](../../source-anchors/book-classical-number-theory/golden-minus-log-count.jsonl)；[锚](../../source-anchors/book-classical-number-theory/appendix-dv-golden-minus-log-count.md)。
