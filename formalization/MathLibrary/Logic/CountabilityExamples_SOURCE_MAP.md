# 具体三角配对、有理区间和双无限对角集合：来源

- [真实源书域02锚](../../source-anchors/book-logic-and-set-theory/02-countability-examples.md)、[独立源索引](../../source-anchors/book-logic-and-set-theory/countability-examples.jsonl)。
- 固定 dea445f3a2bc0b0ee7af880891724509c0231dc1；第02章 SHA256 44961290bc010c48a8262751ef74002ccc0b1254545c858220d3e77b027e5e83、五配对答案聚合 SHA256 ba612f37bb577ac64bfd141d025425aa09744faf0dbab9876127ed67e073cba5，均精确匹配严格独立审核。只读固定 Git 原文，未读取或修改活动共享答案。
- Mathlib 实际自然数算术、Fin 有限基数、ℚ 的可数性、真有理数运算序、子类型和 Cantor–Bernstein 直接复用。无自定义仓库依赖；未发现这一具体教材三角编号和行优先反例、具体有理点注入与递增满射障碍、真实余数加强对角的整个配对结果，不重复 Mathlib 一般可数性和 CSB。
- 2.1：实际 T_n=n(n+1)/2，证明真实后继公式及严格单调；真 c(a,b) 在由坐标和决定的半开块，由块互斥、加法消去实际证明单射。精确算31及47，实际47唯一原像(2,7)。给任何假设行优先注入，实际 m=g(1,0)，从真 Fin(m+1) 到 Fin m 的注入违反 Mathlib 有限基数不等式。
- 2.3：实际有理区间子类型 a<x<b，b≤a无成员所以真空/有限；a<b构造实际 x_n=a+(b-a)/(n+2) 逐有理序证明入区间及严格下降，实际注入给无限；Mathlib 可数性给反注入、真 Cantor–Bernstein 使可列。若有严格递增满射，真实中点比 f0 小且在区间，实际满射原像与单调矛盾。
- 2.5：真实三余数类 D，实际 3n 必入、3n+2 必不入、3n+1 iff 不在 S_n，逐自然数算术验证，故任何名单项在真专属对角点不等于D。真实两余数注入D及补集，真子类型投影反向注入，再以 Mathlib Cantor–Bernstein分别证两个实际集合都可列。
- 三个真实完整配对题 / 三独立内核锚声明。实际书域唯一02页；2.2和2.4未计，真实外部Lean数学标准公理核验。复现 lake build MathLibrary.Logic.CountabilityExamples 和 python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/countability-examples.jsonl。
