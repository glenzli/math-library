# Math Library Lean 形式化

Lake 工程根目录为 `formalization/`，Lean 模块根为 `MathLibrary`。`MathLibrary.lean` 导出已纳入公共构建的模块。线性代数模块位于 `MathLibrary/LinearAlgebra/`，数学分析模块位于 `MathLibrary/Analysis/`。

## 构建和复核

`lean-toolchain` 固定 Lean 4.29.1，`lake-manifest.json` 固定 Mathlib v4.29.1 及传递依赖的 Git 修订。本地已有依赖缓存时，直接运行以下命令。首次构建可以先用 `lake exe cache get` 取得依赖和编译缓存。

```sh
cd formalization
lake build MathLibrary
python3 verify_sources.py
```

在同一目录运行 `lake env lean <相对模块路径>.lean` 可以单独检查模块。模块文件按数学主题命名，公共入口由共享工程维护者集成。

**复核环境注意：** `verify_sources.py` 在校验来源哈希后会调用 `lake env lean` 重放声明与公理检查，即使使用 `--index` 也是如此；它并非纯静态来源检查器。若复用共享依赖缓存、缓存来源或依赖配置尚未核对，不应直接运行 Lake 或该包装器。对已有固定依赖的隔离或恢复环境，先确认工具链、各依赖源码与 `.olean` 修订及哈希一致，再采用已验证的直接 Lean 调用及独立导入审计，并记录精确命令、来源与公理凭据。上述 Lake 命令适用于其依赖配置已核对的常规工程环境。

## 来源索引

`SOURCE_INDEX.jsonl` 记录线性代数的逐对象审阅结果。每条记录附有教材 Git 修订、原始文件与字节行区间、原文标题、整文件与区间的 SHA-256、语义说明，以及可复核的 Lean 声明和传递公理。习题与题解分别保留原 `data-mb-exercise` 和 `data-mb-solution` 标识。正文中的显示编号用于定位。数学分析批次的条目见 [数学分析来源说明](MathLibrary/Analysis/SOURCE_MAP.md)。

[全书形式化登记](../books/FORMALIZATION_REGISTER.jsonl)与模块级来源索引是不同的记录层。独立验收模块的 `*_SOURCE_INDEX.jsonl` 或对应稳定锚索引记录实际已验证的教材对象（例如[加权格点维数无关界](MathLibrary/ApproximationTheory/WeightedRankOneLatticeDimensionBound_SOURCE_INDEX.jsonl)）。新增模块可能尚未纳入 `MathLibrary.lean` 的公共入口；公共构建成功不等同于每个独立模块的来源与公理复核，也不应据声明数推算原书对象覆盖率。

- `mathlib` 表示原对象的全部断言可由列出的 Mathlib 和 Lean 基础库声明直接对应。
- `proved` 表示原对象的全部断言已对应，其中有本库新增的声明。
- `partial` 记录已有证据和明确缺项。`pending` 记录仍待处理的对象，`correction` 记录有数学依据的待核定问题。

配对题解另有状态和审阅说明。`conclusions_matched` 表示题解所给的答案或数学断言已核对。题面指定证明方法时，索引会同时核对相应方法条件。覆盖数按原对象计算。

复核命令从指定 Git 修订读取教材，校验两个哈希和原文标识，再用 `#check` 与 `#print axioms` 重放声明检查。公理清单允许 `propext`、`Classical.choice` 和 `Quot.sound`。索引中的语义结论来自逐项对照。

分目录索引可通过 `--index` 复核。路径相对于 `formalization/`，可重复提供 `--index`，在同一次运行中检查多份索引。

```sh
python3 verify_sources.py --index MathLibrary/Analysis/SOURCE_INDEX.jsonl
```

首批以 `3d168f1f9c5c91646fef8acdae71728fced63090` 为来源。Math Workspace 0.16.0 对隔离的原样教材快照运行 `prepare`，稳定 `h-*` 对象计数为零。正文条目以原文标题与语义说明关联，习题保留教材已有标识。题解哈希直接从该修订的 `SOLUTIONS.md` 计算。

## 稳定来源锚

`source-anchors/` 保存经过复核的教材对象及相应的局部来源索引。索引保留教材原修订、原文区间和 SHA-256。带锚文稿路径的条目还记录 Math Workspace 生成的 `h-*` 标识和锚文稿本身的 SHA-256。新增 Lean 声明将这个标识写入紧邻声明的文档字符串。已有标准声明直接通过索引列出。

锚文稿采用带编号的页名，如 `01-coordinate-flags.md`，也可采用附录页名。在同一工程中独立编号的来源可放入 `book-<slug>/`，让 Math Workspace 分别识别各册页序。`h-*` 标识独立于卷册和页码。

在 `formalization/` 下用已安装的 Math Workspace 运行以下检查。

```sh
math-workspace prepare
math-workspace lean verify
math-workspace lean coverage
python3 verify_sources.py --index source-anchors/linear-algebra/coordinate-flags.jsonl
```

覆盖报告统计稳定源文稿中的锚点。局部索引中的 `partial` 条目记录已经对应的分项与仍待证明的分项。新增的语义契约在已审对象的隔离快照中记录。
