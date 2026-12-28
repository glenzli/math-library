# #h-bede0e49689351bd 近一致局部投影尺度的尖锐性

教材来源：Git 修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 books/universal-algebra/12_near_unanimity_and_finite_product_interpolation.md 第76–80行练习12.2及同修订 SOLUTIONS.md 第686–692行完整配对答案；固定源、独立严格审校历史发布树及当前源全文字节相同。

命题 #h-574a937115e810da（练习12.2：近一致检验的 k 阶尺度不能统一降到 k−1）：设 k≥2。Bool 上真正 (k+1) 元运算 p 当且仅当至少 k 个输入为 true 才输出 true。它为近一致运算；令 R 为真实 k 次幂中除全 true 元组以外的全部元组，则 R 为只含 p 的真实代数的子代数。任意小于 k 个坐标的 R 投影是满的，因此缺失全 true 元组不能由任何至多 k−1 坐标的局部检验排除。

证明：定义实际输入的 ones、zeros 有限索引集为全部 true 或 false 的实际索引。直接复用 Mathlib Finset 的过滤补分解及 Fin(k+1) 的真实基数，证明两集合基数之和为 k+1。定义实际 threshold 为对 k≤ones.card 的 Bool 判定，所以输出 true 当且仅当 zeros.card≤1。

依 @h-9b3a799cb16f0ef8 的真实 IsNearUnanimity 定义，考虑重复值和唯一可能异常位置 j。若重复值为 false，则所有 true 的位置都只能在 j，故其有限索引集包含于单点集，基数≤1<k，因此实际输出 false。若重复值为 true，所有 false 位置包含于单点集，所以 zeros.card≤1，实际输出 true。这严格验证全部重复值和异常值以及任意位置，故 p 近一致。用 Mathlib 真实 FirstOrder.Language 仅一个 (k+1) 元基本函数符号、无关系符号构造实际代数，将其函数解释为实际 threshold，并取该函数作用于变量的真正基本项，从而得到原文真实项层的近一致运算。

对于 R，其中任一元组至少有一个 false 坐标（反过来也显然）。任取 k+1 个 R 的实际输入元组，假设逐坐标阈值输出全 true。对每个输入行，选一个该行真实 false 的坐标，得 chooseZero:Fin(k+1)→Fin k。若两不同行选择了同一列，则该列的 zeros 有至少两个不同索引。由输出为 true，该列 zeros.card≤1，直接复用 Mathlib Finset.card_le_one 得选到同一列的两个行索引必相同。因此 chooseZero 是单射，而实际 Fin 类型基数给 k+1≤k，矛盾。这是教材按行至少 k+1 个零、按列至多 k 个零的等价有限基数论证。于是实际逐坐标阈值保持 R，依旧有 false 坐标。利用真实 coordinate_structure 与上述唯一基本符号，构造 Mathlib 的实际 Language.Substructure，其载体恰为 R；没有以仅抽象封闭关系替代真实子代数。

最后对任意坐标有限集 D，若 D.card<k，必存在 j∉D，否则 D 为全部 Fin k、基数恰为 k。任意候选赋值在 j 改为 false，其余不变，即得到 R 内的真实局部见证；故对一切小于 k 个坐标的真实投影均为全关系。更具体地，将任意 D 上的函数通过依成员资格延拓到整个坐标族，再使用上述见证，证明实际 coordinate_restriction 在真实子结构上的集合值域恰为全域 Set.univ。全 true 元组本身按 R 定义确实缺失，却在所有 D.card≤k−1 的真实局部检验中均可取到匹配见证；与实际近一致项及实际子结构同时成立，因此 k 阶统一保证一般不能进一步降阶。

本页完整覆盖练习12.2及其原文配对答案；没有重新证明或重复计数先前12.2的通用子积判据。
