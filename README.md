# Math Library

[English](README.en.md)

**既然 AI 在数学推理上已经不亚于大多数人类，而额度又这么丰厚，那何不干一件有点离谱的事：把人类的数学系统地整理成教材，然后逐步全部形式化？**

从大学里熟悉的微积分、线性代数，一路写到现代数学的各个分支，再往前追一追正在发生的研究。不只是把定义和定理堆在一起，还要有推导、证明、反例、算例和习题。最后，尽可能把那些数学陈述交给 Lean 检查一遍。

这显然不是个能轻易宣布完成的项目。数学还在生长，我们也还在写。

维护者：[glenzli](https://github.com/glenzli)。人与 AI 一起选题、推导、编写、审阅；最终的编辑判断和修订由维护者负责。

## 阅读路线

[完整书目](books/CATALOG.md) · [现代数学总纲](books/MODERN_MATHEMATICS_MASTER_PLAN.md) · [MSC 2020 一级矩阵](books/MSC2020_COVERAGE_MATRIX.md) · [二级矩阵](books/MSC2020_LEVEL2_COVERAGE.md)

| 如果想学… | 可以从这里出发 |
| --- | --- |
| 分析 | [数学分析](books/mathematical-analysis/README.md) → [测度与积分](books/measure-and-integration/README.md) → [泛函分析](books/functional-analysis/README.md) |
| 代数与几何 | [线性代数](books/linear-algebra/README.md) → [抽象代数](books/abstract-algebra/README.md) → [交换代数与代数几何](books/commutative-algebra-and-algebraic-geometry/README.md) |
| 拓扑 | [点集拓扑](books/point-set-topology/README.md) → [代数拓扑与同伦论](books/algebraic-topology/README.md) |
| 概率 | [概率论与数理统计](books/probability-and-statistics/README.md) → [随机过程](books/stochastic-processes/README.md) → [随机微积分](books/stochastic-calculus/README.md) |
| 现代数论 | [经典数论](books/classical-number-theory/README.md) → [Langlands 纲领入门](books/langlands-program/README.md) |
| 可检查的数学 | [形式化数学与可检查证明](books/formal-mathematics/README.md) → [Lean 工程](formalization/README.md) |

可以按学科或先修关系进入书目。直接读 Markdown 即可；每册也提供 `book.json`，可以在 Markdown Book 中阅读。

## 现在写到哪了？

<!-- progress:begin -->
数据快照：[dda8443d](https://github.com/glenzli/math-library/commit/dda8443d2d74cd16c2ce4ac48b7e2fba075f2893) · 2027-01-02（已提交内容；非实时工作区）

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/progress/zh-dark.svg">
  <img alt="教材 535 册；正文 11,426 章；Lean 源文件 4,965；MSC 二级教学入口 530/534；完整形式化证据片段 7,020；有完整证据章节 829/11,426（7.3%）；编号对象全部匹配章节 148/11,426（1.3%）。初稿 11,426/11,426，中文复审 771，英文正文 127。" src="assets/progress/zh-light.svg">
</picture>

- 初稿：11,426/11,426 个当前目录编号正文文件存在；这是当前书目覆盖，不是全数学完成率。
- 中文复审：771/11,426 章登记过实质教材语体与数学复审（非人工通审或重新验证）。双语化：127/11,426 章有实际英文正文，不等于本轮双语复审完成。
- MSC：盘点 63 个一级类；530 个二级类已有至少一处教学材料入口，不表示整个类别已写完。
- 形式化：7,221 条来源索引记录，按原文路径与片段哈希去重后 7,168 个片段。 完整证据中本库证明 6,587、Mathlib 精确复用 433；部分/待处理 101、待核定修正 5、混合状态 42 未计入完整。
- 章节覆盖：829/11,426 章（7.3%）有至少一处完整证据与当前原文片段匹配；148/11,426 章（1.3%）全部可识别编号对象与题解均有完整证据，为保守的编号对象覆盖口径，不代表未编号叙述已完成。
- 教材对象登记目前 5,413 条；登记与形式化来源索引范围不同且仍在扩充，不以其作为全库形式化百分比的分母。

### 按学科看进度

| 学科（点击进入书目） | 册 | 初稿章 | 中文复审章 | 双语正文 | Lean 有证据章 | Lean 编号全匹配章 | 完整证据片段 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [导读、历史与教育](books/CATALOG.md#education) | 13 | 52 | 0 | 0 | 0 | 0 | 0 |
| [逻辑与形式化](books/CATALOG.md#logic) | 13 | 471 | 0 | 0 | 35 | 5 | 280 |
| [离散数学](books/CATALOG.md#discrete-mathematics) | 12 | 1,032 | 0 | 0 | 48 | 12 | 340 |
| [基础代数与表示](books/CATALOG.md#algebra-and-representation) | 39 | 491 | 0 | 0 | 39 | 2 | 244 |
| [现代代数与几何](books/CATALOG.md#modern-algebra-and-geometry) | 32 | 622 | 55 | 127 | 59 | 4 | 330 |
| [数论与 Langlands](books/CATALOG.md#number-theory-and-langlands) | 12 | 196 | 0 | 0 | 43 | 22 | 350 |
| [线性代数与数值方法](books/CATALOG.md#linear-and-numerical-mathematics) | 22 | 938 | 120 | 0 | 95 | 9 | 881 |
| [实分析、复分析与逼近](books/CATALOG.md#analysis-foundations) | 33 | 926 | 348 | 0 | 114 | 45 | 1,560 |
| [调和分析、泛函分析与算子](books/CATALOG.md#analysis-and-operators) | 29 | 876 | 150 | 0 | 26 | 0 | 234 |
| [方程与演化](books/CATALOG.md#equations-and-evolution) | 27 | 292 | 0 | 0 | 16 | 0 | 71 |
| [几何与拓扑](books/CATALOG.md#geometry-and-topology) | 69 | 1,490 | 46 | 0 | 148 | 9 | 910 |
| [概率、统计与信息](books/CATALOG.md#probability-statistics-and-information) | 90 | 1,628 | 52 | 0 | 51 | 6 | 495 |
| [数学计算](books/CATALOG.md#mathematical-computing) | 9 | 162 | 0 | 0 | 22 | 8 | 249 |
| [优化与决策](books/CATALOG.md#optimization-and-decisions) | 28 | 691 | 0 | 0 | 62 | 14 | 536 |
| [数理物理](books/CATALOG.md#mathematical-physics) | 74 | 1,077 | 0 | 0 | 66 | 10 | 518 |
| [应用建模](books/CATALOG.md#applied-modeling) | 33 | 482 | 0 | 0 | 5 | 2 | 22 |

> 章数：书目对应 book.json 中存在的非零编号正文；含子卷，不重复计算翻译。完整证据：来源索引已登记 proved/mathlib、声明与标准公理元数据齐全且同一片段无其他未完成状态；按文件路径和原文 SHA-256 去重。有证据章要求当前原文区间 SHA-256 匹配。编号全匹配章要求当前整章文件哈希一致，按教材登记器现有编号规则识别的全部非开放证明对象均有对应完整证据，习题配答须结论已核对且当前原文区间匹配；不包含未编号叙述，不将未识别对象或开放问题算作已证。统计脚本只读 Git 快照，不重新审查数学或执行 Lean。
<!-- progress:end -->

## 怎么做下去

1. **写成教材。** 把定义、命题、证明、实例和反例放进清晰的学习路线。
2. **校验。** 检查假设、推导、依赖、例题与题解。区分本书证明、外部结论和未解决问题。
3. **形式化。** 将原文中的数学对象逐条和 Lean 声明对应；能精确复用 Mathlib 就复用，缺少的证明再补。只有经过相应独立验收的来源证据才登记为完整。

[写作规范](books/SKILL.md) · [教材对象登记](books/FORMALIZATION_REGISTER.jsonl) · [形式化及来源索引](formalization/README.md#来源索引)

`make check` 检查教材结构、公式标记、本地链接与若干写作规则，不等同于数学证明的全面复核。进度看板用 `python3 tools/update_readme_progress.py` 更新，只读已提交的 Git 数据，不启动 Lean 或 Lake。

## 许可

正文采用 [知识共享署名—非商业性使用—禁止演绎 4.0 国际许可协议（CC BY-NC-ND 4.0）](LICENSE)。引用请注明 **glenzli，《相应书名》，Math Library** 并附仓库或书页链接。外部资料及另有权利声明的素材遵循各自许可。
