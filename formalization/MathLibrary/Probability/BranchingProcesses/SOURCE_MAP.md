# 分支过程：概率生成函数与灭绝递推

本批来源是 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的 [分支过程第一章](../../../../books/branching-processes/01_introduction_to_branching_processes.md) 和配对题解。所用章节与练习 1.3 配对块均与当前独立审阅正文一致；原独立证明审阅证据是已释放的 WorkResult `review-s3-branching-processes-01-12-result`，树 `083c09d9b60ecfa0da121702cf13f266519eb53b`。索引记录 2 个完整对应对象（定义 1.3、命题 1.4）、4 个部分对应对象（命题 1.5、定理 1.6、例题 1.7、练习 1.3），不给整章完成标记。

## 语义及边界

[ProbabilityGeneratingFunction.lean](ProbabilityGeneratingFunction.lean) 的 `pgf` 给出计数质量律的实值级数；`pmf_pgf_eq_integral` 用 PMF 计数分布及 Mathlib 的积分求和定理核对期望定义。 `pgf_properties` 和 `pmf_pgf_properties` 同时核验映入闭单位区间、单调性、连续性、两个端点。只使用归一非负质量，不限制支撑上界或平均子代数。

`extinction_probability_least_fixed_point` 对实际概率测度的递增事件列证明并集概率的最小不动点表述，不把结论本身作为输入；它的输入有第零代灭绝概率为零、以及逐代概率递推。递推由教材命题 1.5 承担；本批尚未实现标签 IID 子代变量、原随机家系及子树独立性所诱导的递推，所以该命题和依赖的最小不动点定理、例题、习题一律记为部分对应。`extinction_event_probability_le_of_pgf_le` 和 `zero_or_three_extinction_bounds` 核验练习两问的条件性结论，三次式的严格界由第二次迭代和上界不等式得到，未解根。零或二的两根及条件灭绝概率精确核验；例题永不灭绝的补事件和附随第二代算例尚未单独形式化。

Math Workspace 0.16.0 在本章临时原样快照上运行 prepare 时输出 0 preview entries、0 pages；项目配置无 Lean project、无相应稳定 h-*。因此按工程既有的 Git 修订、精确源文件/区间 SHA-256、教材 book manifest locator 及练习/题解标识登记，不合成虚假的稳定符号或全量 capture。

## 局部验证与集成

Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。模块独立检查并编译到任务私有目录，随后以该私有 olean 为首个搜索根导入，重放 21 个公开 Lean 声明（3 个定义、18 个定理）的 `#check`、`#print axioms`，公理为允许的 `propext`、`Classical.choice`、`Quot.sound`。无占位符或自定义公理。另直接用工程 `verify_sources.verify_index` 比对上述 6 个精确源位置并将导入检查得到的 21 个公理清单逐项对比，全部一致。书册严格 OET 和叙事检查均为 0 错误、0 警告。

共享聚合入口、配置、索引不属于本批；本批未编辑它们，也未对共享工程发起全量构建。待共享维护者集成该模块后可运行：

```sh
lake build MathLibrary.Probability.BranchingProcesses.ProbabilityGeneratingFunction
python3 verify_sources.py --index MathLibrary/Probability/BranchingProcesses/SOURCE_INDEX.jsonl
```
