# 第36章练习36.1：Pell 表示值一的精确方框计数

[题面](../../../books/classical-number-theory/36_logarithmic_counts_of_indefinite_representations.md) 66–70 行；[配答](../../../books/classical-number-theory/SOLUTIONS.md) 1924–1932 行；固定修订 83557766cc91383beb8d514e1de88083b5494b33。

以已验收的原整数方程唯一代表和实际 $M$ 矩阵整数幂、整个保持群在非零值表示上的自由作用及根线尺度为基础，证明实际原向量的有符号参数单射、根坐标 $v_k=U^k,u_k=U^{-k}$、高度 $|X|>|Y|$、负指数的坐标变号规律。精确的指数范围由 $U^{|k|}+U^{-|k|}=2|X|$ 得到 $|k|\le \lfloor\log(R+\sqrt{R^2-1})/\log U\rfloor$，适用于所有实 $R\ge1$。真实方框及严格第一象限有限集成员条件与原方程相符，实际参数无重复；基数分别 $4m+2,m$。实际矩阵运算给出 $(1,0),(3,2),(17,12),(99,70),(577,408)$，所以 $R=100$ 时 $m=3$ 而实际计数 14 与 3。由 $R\le R+\sqrt{R^2-1}\le2R$ 直接证明两种计数相对 $4\log R/\log U$ 和 $\log R/\log U$ 的全域显式有界误差。没有使用未经证明的一般轨道计数定理，也未通过穷举方框内整数坐标求计数。

[来源索引](../../source-anchors/book-classical-number-theory/pell-one-log-count.jsonl)；[锚](../../source-anchors/book-classical-number-theory/appendix-dt-pell-one-log-count.md)。
