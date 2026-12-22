# 计算机科学的数学基础

以有限字母表、递归对象、集合和状态迁移为起点，需要逻辑和离散数学。

当前版本为扩写中的阶段稿。

## 正文

1. [有限字、正规语言与确定有限自动机](01_finite_words_and_automata.md)
2. [正规语言的并、交与积自动机](02_regular_language_operations.md)
3. [非确定自动机与子集构造](03_nondeterministic_automata_and_subset_construction.md)
4. [正则语言的抽引引理](04_pumping_lemma_for_regular_languages.md)
5. [上下文无关文法与推导树](05_context_free_grammars_and_derivation_trees.md)
6. [上下文无关文法的 Chomsky 范式](06_chomsky_normal_form.md)
7. [CYK：逐段填表，找回整棵推导树](07_cyk_membership_and_parse_trees.md)
8. [上下文无关语言的抽引与正则限制](08_context_free_pumping_and_regular_intersection.md)
9. [一个栈为什么恰好读出上下文无关语言](09_pushdown_automata_and_grammar_equivalence.md)
10. [把任意栈运行写成配对括号](10_dyck_languages_and_regular_control.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与计算逻辑、组合数学、形式化数学中的归纳对象和证明阅读连接。

后续可从两条主线继续：

1. 下推自动机、与上下文无关文法的等价，以及歧义和确定性的区别。
2. 语法递归、简单程序语义、类型系统与正确性证明。

第九章构造下推自动机和上下文无关文法的双向转换；第十章将栈配对、有限控制和输出分别交给 Dyck 语言、正则限制与字的同态。
