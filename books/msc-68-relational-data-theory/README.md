# 关系数据的数学基础

开班登记保存班号、课程号和时段，课程目录保存课程号和名称。一次查询可以把它们合成读者需要的记录。反过来拆分一张登记表时，原来的记录能否经连接准确恢复，取决于两表共有的属性以及数据所满足的约束。

从有限集合、映射和笛卡儿积即可开始。各章都使用同一套带属性名的元组记号，每章五道题，可直接跳到完整题解。

1. [把两张表接起来](01_finite_relations_and_queries.md)从有限关系出发，用限制映射和相容元组定义投影、选择和自然连接，并给出有限合取查询的见证语义。
2. [一组属性可以确定什么](02_functional_dependencies_and_closure.md)从行对的一致性定义函数依赖，证明属性闭包判据与 Armstrong 规则的完备性，再用闭包识别候选键。
3. [拆表后怎样恢复记录与约束](03_lossless_decomposition_and_preservation.md)证明二分解无损的充要条件，给出局部依赖保持的闭包算法，并检验逐步 BCNF 分解的保证。

[习题解答](SOLUTIONS.md)

## 从依赖到设计

4. [把函数依赖压缩成可逐条检查的覆盖](04_minimal_covers_for_dependencies.md)区分删掉整条规则与缩短左侧，证明极小覆盖的存在，并计算一套供拆表使用的规则。
5. [把约束留在子表，并把原来的行接回来](05_third_normal_form_and_synthesis.md)定义局部的主属性，证明第三范式合成兼具无损性与依赖保持。

## 从查询到连接计算

6. [怎样证明一个查询的答案永远包含在另一个里面](06_conjunctive_queries_and_containment.md)用规范数据库刻画带输出与常量的查询包含性，并讨论哪些原子可从查询体删去。
7. [连接树上的局部见证怎样合成完整记录](07_acyclic_joins_and_semijoin_reduction.md)用双向半连接删去无法参与无环全局连接的行。

## 并发事务与调度

8. [交错的读写何时等价于依次完成](08_transaction_schedules_and_conflict_serializability.md)用相邻交换与优先图判定冲突可串行化，并区分读源和读值。
9. [用锁点确定串行次序，用资源全序排除循环等待](09_two_phase_locking_and_deadlock.md)以共享锁和独占锁证明两阶段锁的串行化保证，再核对资源全序排除死锁的前提。

## 递归查询

10. [规则递归时怎样得到最小的关系答案](10_positive_datalog_and_least_fixed_points.md)从活跃域与正规则出发，证明逐轮推导得到最小不动点，并用有限证明树和路径长度解释首次出现的轮次。
11. [怎样只用新事实推动递归](11_seminaive_evaluation_and_delta_joins.md)按规则中第一个新事实的位置划分连接，证明半朴素计算与直接计算逐轮等价。
