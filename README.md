# Math Library

[English](README.en.md)

Math Library 是一套从本科基础延伸到研究生理论和现代专题的数学教材。学科按先修关系展开，每册用定义、证明、算例和习题解答讲清一条主线；要用到书外的结论时，给出来源与适用范围。

维护者：[glenzli](https://github.com/glenzli)，负责选题、取舍、判断和最终修订。AI 协助查阅、推导、编写和复核。

## 从哪里读起

**[完整书目 · 16 个卷群](books/CATALOG.md)**。每本书都有独立目录；有英文正文的条目另附英文版入口。

- **分析**：[数学分析](books/mathematical-analysis/README.md) → [测度与积分](books/measure-and-integration/README.md) → [泛函分析](books/functional-analysis/README.md)。
- **代数与几何**：[线性代数](books/linear-algebra/README.md) → [抽象代数](books/abstract-algebra/README.md) → [交换代数与代数几何](books/commutative-algebra-and-algebraic-geometry/README.md)。
- **拓扑**：[点集拓扑](books/point-set-topology/README.md) → [代数拓扑与同伦论](books/algebraic-topology/README.md)。
- **概率**：[概率论与数理统计](books/probability-and-statistics/README.md) → [随机过程](books/stochastic-processes/README.md) → [随机微积分](books/stochastic-calculus/README.md)。
- **专题主线**：[Langlands 纲领入门](books/langlands-program/README.md)从数论例子进入；[形式化数学与可检查证明](books/formal-mathematics/README.md)从纸笔证明进入 Lean。

可以直接阅读 Markdown，或用各册的 `book.json` 在 Markdown Book 中打开。学科覆盖用 [MSC 2020 一级](books/MSC2020_COVERAGE_MATRIX.md)和[二级覆盖矩阵](books/MSC2020_LEVEL2_COVERAGE.md)查漏；它们不替代各册的先修顺序和完成状态。全书的学科路线与两阶段建设见[现代数学总纲](books/MODERN_MATHEMATICS_MASTER_PLAN.md)。

## 编写与验证

- **教材正文**：按[写作规范](books/SKILL.md)说明假设、结论和证明责任，区分书内证明、外部输入和未解决问题。
- **仓库检查**：`make check` 使用 Python 3 和 Git 检查 Markdown、公式标记、本地链接和部分书册结构。通过不等于数学证明已逐条复核。
- **Lean 形式化**：先写审教材，再分批形式化。只有已与正文陈述对齐并通过相应检查的条目才计入形式化；[形式化登记](books/FORMALIZATION_REGISTER.jsonl)是教材对象清单；已复核的模块级证据见[形式化来源索引与复核说明](formalization/README.md#来源索引)。

## 许可

正文采用 [知识共享署名—非商业性使用—禁止演绎 4.0 国际许可协议（CC BY-NC-ND 4.0）](LICENSE)。引用请注明 **glenzli，《相应书名》，Math Library** 并附仓库或书页链接。外部资料及另有权利声明的素材遵循各自许可。
