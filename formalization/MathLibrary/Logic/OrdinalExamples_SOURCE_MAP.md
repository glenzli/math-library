# 两个具体字典良序及双后继超限递推：精确来源

- [真实书域13锚](../../source-anchors/book-logic-and-set-theory/13-ordinal-examples.md)，[固定独立源索引](../../source-anchors/book-logic-and-set-theory/ordinal-examples.jsonl)。
- 固定 rev dea445f3a2bc0b0ee7af880891724509c0231dc1；真实第13章 SHA256 b7a4ed0e4e8d94cf732c5fda820df0d4da9fb8472320d9a998b5bc618d78380d；全5配对答案聚合 SHA256 bc03bcc246a2e3e2d027b3770225d1fbb19048d7ef4d7c2e9773d663ba83c3，精确匹配独立严格审核。只读固定 Git，未读取活动共享答案。
- 直接复用 Mathlib 实际自然数、Fin2、关系同构传递良序/求序型、真实 Sum.Lex 与序数加法、真正 Ordinal.limitRecOn 零/后继/极限递归、实际序数上确界。未发现这两个教材具体配对结果为 Mathlib 现成直接结论；已有一般递归、标准序数类型及自映射结果不重复计数，无自定义仓库依赖。
- 13.1 ：在实际 ℕ×Fin 2 真实定义两字典序，分别构造实际关系等价：真实编号2n+i及除/mod反解，真实拼接 Sum.Lex 中按第二坐标在两个支路的 n。逐实际有限坐标及严格关系计算得两个实际关系同构，利用 Mathlib 同构继承真良序并得真序型ω和ω+ω。任一第一关系真前段编号注入 Fin(编号)，有限；第二关系实际(0,1)真前段包含自然数 n↦(n,0) 注入，无限。假设有实际序同构，逆映将这一无限前段注入真有限前段，矛盾；此外两真实序型严格不同。
- 13.3：真实 Ordinal.limitRecOn 构造双后继函数，每个构形内核证明方程。精确限定实际域 Iio(ω+3)，定义三个实际 RecRules 并核验限制函数。任一满足原规则的实际函数，与真实递归限制逐真实序数超限归纳相等，极限阶段逐真实前段成员相等，再用实际上确界；因此唯一。全递推严格单调，实际大序数后继用双后继严格增长、非零极限用 succ a 仍处于早层，严格继承。实际自然数归纳2n，ω 上确界两边分别由所有偶数有限序数低于ω且任意自然数≤对应偶数；直接真实递推给ω、ω+2、ω+4三个指定值，并严格核验三个索引都在实际 ω+3 的真定义域。
- 两个完整实际配对练习 / 两条独立锚声明。13.2/4/5不计，非内部整个ZF公理编码。实际书域13唯一页；不改已释放文件和共享入口。复现 lake build MathLibrary.Logic.OrdinalExamples；python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/ordinal-examples.jsonl。
