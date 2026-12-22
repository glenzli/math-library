# 项重写理论

本书从具体例子进入项重写理论，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [局部汇合何时足以保证唯一正规形](01_introduction_to_term_rewriting_theory.md)
2. [替换次序怎样保证归约停下来](02_rewrite_orderings.md)
3. [怎样给一套不完备的改写规则补上一条规则](03_completion_critical_example.md)
4. [一阶项的合一与最一般代换](04_first_order_unification_and_mgu.md)
5. [用临界对检查局部汇合](05_critical_pairs_and_local_confluence.md)
6. [正交重写与平行归约](06_orthogonal_rewriting_and_parallel_reduction.md)
7. [依赖对与终止性](07_dependency_pairs_and_termination.md)
8. [依赖图的强连通分量与链的删减](08_dependency_graph_components_and_chain_pruning.md)
9. [最内优先终止与正规参数](09_innermost_termination_and_normal_arguments.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

正交系统不借助终止性即可证明汇合；依赖对则只追踪可能延续的调用来证明终止。第八章用合一模板近似依赖图，以强连通分量及非增解释逐批删对。第九章证明最内依赖链判据，并将最内终止与普通正规化区分。
