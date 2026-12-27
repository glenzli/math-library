# 特殊函数数学正文对应

## 有限 q-二项式

- 独立源对象 2：教材《特殊函数》第 76.2 节 Gaussian 二项式 Pascal 递推（包括两个边界）和有限 q-二项式定理。原文索引、Git 修订、逐区间哈希、稳定 Math Workspace 锚和三条对应 Lean 声明见 [来源索引](../../source-anchors/book-special-functions/q-binomial.jsonl)。
- [锚文稿](../../source-anchors/book-special-functions/01-q-binomial.md) 本身只覆盖两个有限恒等式；相关定义、非零分母和三角指数的差分均在 Lean 模块中展开。未宣称根式、无限乘积、无限 q-二项式定理、经典极限或其余章节已形式化。
- Mathlib v4.29.1 已有有限乘积、求和、幂和域代数基础事实，当前本地检索未找到直接的 Gaussian q-二项式恒等式。新增模块由上述基础事实证明 quotient Pascal 递推，再从加权系数递推和有限和移位独立推导有限积展开。一般域版本使用条件每一个正整数幂都不等于一，实际教材专门化由实 nome $0<q<1$ 保证这一条件，并允许任意复数 $z$。
- 独立模块验证（固定 Lean 和 Mathlib，无需改公共聚合）：

  ```sh
  cd formalization
  lake build MathLibrary.SpecialFunctions.QBinomial
  python3 verify_sources.py --index source-anchors/book-special-functions/q-binomial.jsonl
  ```

  本模块的核公理限于 `propext`、`Classical.choice`、`Quot.sound`。Math Workspace 只在本批隔离的锚文稿和源码快照运行，避免覆盖其他并发工作的准备、契约及聚合状态。
