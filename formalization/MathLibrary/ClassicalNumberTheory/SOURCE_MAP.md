# 《经典数论》来源对应

第一批对应第一章《整除、素数与无穷性》及本章的五道配对题解。教材修订为 `83557766cc91383beb8d514e1de88083b5494b33`，核对使用 Lean 4.29.1 与清单中的 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。 [第一章](../../../books/classical-number-theory/01_divisibility_and_primes.md) · [配对题解](../../../books/classical-number-theory/SOLUTIONS.md#第一章)

| 状态 | 对象数 | 第一章原文编号 |
| --- | ---: | --- |
| `proved` | 10 | 正文 1.2、1.5、1.8、1.9、1.10、1.14，习题 1.2–1.5 |
| `mathlib` | 9 | 正文 1.1、1.3、1.4、1.6、1.7、1.11–1.13，习题 1.1 |
| `partial` | 0 | |

每道习题及其配对题解计为一个对象。五道题解的结论均已对照。习题 1.4 的声明显式构造由所有不超过上界的素数组成的有限表，再用素数无穷性从表外选取素数。习题 1.5 检查题解的阶乘见证和整段连续指标。

Lean 模块使用 `n.toNat.Prime` 表示整数 `n` 的素性，并证明它等价于原书的正因子刻画。索引记录教材和题解的行区间、整文件及区间的 SHA-256、语义复核和声明的传递公理。锚文稿保留各对象和题解的 Math Workspace 标识。 [Lean 模块](DivisibilityAndPrimes.lean) · [来源索引](../../source-anchors/book-classical-number-theory/SOURCE_INDEX.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/01-divisibility-and-primes.md)

从仓库根目录执行以下命令，构建本批模块和良序性条目所引用的 Mathlib 模块，然后复核索引。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.DivisibilityAndPrimes +Mathlib.Data.Int.LeastGreatest
python3 verify_sources.py --index source-anchors/book-classical-number-theory/SOURCE_INDEX.jsonl
```

来源索引的公理清单以 `#print axioms` 为准，允许的公理为 `propext`、`Classical.choice` 和 `Quot.sound`。
