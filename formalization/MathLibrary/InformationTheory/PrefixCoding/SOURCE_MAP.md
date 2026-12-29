# 有限二元前缀码的 Lean 来源核对

来源固定为教材修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`。对象的原文闭行区间、整文件及区间 SHA-256、练习和题解的原始配对标识均在本目录的索引中。稳定锚位于同一编号页。编译使用 Lean 4.29.1 与 Mathlib 修订 `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

| 教材对象 | Lean 对应 | 核对内容 |
| --- | --- | --- |
| 定理 8.1 | `MathLibrary.InformationTheory.PrefixCoding.kraft_binary` | 指定码长的二元前缀码存在当且仅当 Kraft 和至多为一。 |
| 推论 8.2 | `InformationTheory.kraft_mcmillan_inequality` | 唯一译码蕴含 Kraft 界。此条直接登记 Mathlib 定理。 |
| 练习 8.1 及题解 | `MathLibrary.InformationTheory.PrefixCoding.kraft_examples` | 四个显式码词、两组 Kraft 和、第二组不可实现，以及两条一比特码占据所有二比特分支。 |

## 数学对应

Kraft 必要性的证据是在同一深度计算后代词。异标签之间双向禁止前缀关系，所以各自占用的词集合两两不交。充分性对有限标签集作强归纳。移除一个具有最大指定长度的标签，先构造其余词，再在该长度下保留的空位选出最后一个词。定理对自然数长度成立，包含原文的正长度情形。零长度码词只可能独占一个码。

唯一译码先用单符号序列给出编码的单射。将有限标签集与其码词像集对应后，教材的源符号序列唯一恢复条件给出 `InformationTheory.UniquelyDecodable`。有限和在该单射下保持不变，二元字母表的基数为二。隔离验证用源符号序列的假设重放了这个转换。

练习用 `Bool` 的 `false` 和 `true` 表示 0 和 1。四个码词保持题解中的顺序。算式给出 Kraft 和 $1$ 与 $5/4$。另逐个核对了四个二比特词的首位，所以第二组不可实现的两条说明都得到验证。

- [原文](../../../../books/information-theory/08_lossless_source_coding_and_kraft.md)
- [配对题解](../../../../books/information-theory/SOLUTIONS.md#第八章)
- [Lean 模块](Kraft.lean)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../source-anchors/book-information-theory/01-kraft-prefix-codes.md)

## 复核

两个本地声明的稳定锚已在隔离 Math Workspace 中构建、扫描和核对。推论的锚记录已在同一编号页校验，其证明由来源索引重放 Mathlib 声明。三个对象的语义审阅以冻结教材为准。

在此模块纳入公共构建之后，可在 `formalization/` 运行如下命令。隔离构建复用了当前固定的 Mathlib 编译依赖。

```sh
python3 verify_sources.py --index MathLibrary/InformationTheory/PrefixCoding/SOURCE_INDEX.jsonl
```
