# Approximation Theory — Ch79 Exercise 1 exact gcd reduction, full fiber cardinal and reduced rule

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Exercise L74–78 and exact paired answer L4450–4460, anchors h-821bc0b61da2874c / h-72c73d31524839c2.

习题79.1全配答：真实整数生成格点最大公因数 g 约去后 N/g 个不同位置，每一位置恰重复 g 次；真实原平均规则严格等于缩小平均，含退化单点。 在原真 lGeneratorGCD 定义上实际取 M=N/g、z′_i=z_i/g，整除推出 N=gM、z=gz′且两因子正；任一缩小 gcd q 给出原公共因子 gq，故由原 gcd 最大公因性质及正 g 消去证 q=1，而非把互素作为输入。真实 torus 节点逐坐标比例等价，真实同点 iff 证明每隔 M 重复。原 native Fin N 索引通过 finProdFinEquiv 转为 Fin g×Fin M，实际节点只依赖第二坐标，缩小互素 N/M 证明给出全局注入；真有限节点像相等、card=M，且每个真实不同位置的原指标 fiber 与 Fin g 确切双射/card=g。真实原 lRule 对 Fin N 的实际 f 求值和按该双射重排，g次重复消去后等于 lRule M z′；M=1 时实际节点集仅 {θ} 且规则=f(θ)。证明适用于 N>0 的全部 g，自然覆盖题设 g>1；无代理、无假设所求 gcd/节点计数。
