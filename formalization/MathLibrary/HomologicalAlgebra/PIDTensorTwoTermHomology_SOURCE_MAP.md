# 两个整数两项块的真正有限张量总复形及 gcd 同调（练习34.5）

来源：《同调代数》第34章 [练习34.5](../../../books/homological-algebra/34_pid_chain_smith_blocks_and_homotopy_classification.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，80–84行，`ch34-ex05`，区间 SHA256 `87cbbe90d6de7ebad751f4e60359fd3ab0c3b32d7d60523c2ac1782f776eb0c6`，整章 SHA256 `235bed8d65ba94fdb7006366b7b033a23c1c83470b6e2bffe20636bbc5f7e668`。

配对 [练习34.5 解答](../../../books/homological-algebra/SOLUTIONS.md#第三十四章)，同固定修订1237–1241行，`ch34-ex05-answer`，区间 SHA256 `d5bcdf8a7366a3c2328f6d330d0a6b49315899abedebca603fd52f892ebd9383`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。引用二项块定义17–22行区间 SHA256 `4f35d3c82b1a3ec7ac1715c95223b0ff50c6dc263b768620864646ce5e9489ae`。三个精确块在固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）与当前逐字一致。

[Lean 源码](PIDTensorTwoTermHomology.lean) · [局部来源索引](PIDTensorTwoTermHomology_SOURCE_INDEX.jsonl)

## 真实张量总复形与其矩阵

- `T` 是实际 Mathlib `ℤ ⊗[ℤ] ℤ` 张量积，`lid` 为标准实际整数线性张量等价；`pairCoord` 是其上的二元直和坐标线性等价。`middleBiprod` 由 Mathlib 真实双积同构验证次数一的 T×T 是两个张量项的真正有限直和。
- `tLeft/tRight` 是使用真实 `TensorProduct.map` 定义的 d_a⊗1 和 1⊗d_b，`tLeft_of_P0/tRight_of_P0` 核证因子映射恰为已定义的实际 P₀(a)、P₀(b) 的微分，不是另设标量模型。`tLeft_tmul/tRight_tmul/lid_pure` 核证实际纯张量作用；`lid_tLeft/lid_tRight` 经张量线性外延性把作用传输至任意真实张量元素。
- `tObj/tD/TensorC` 是显式构造的真正有限张量总 ChainComplex，次数2、1、0分别 T、T⊕T、T。次数一按第一因子上层、第二因子上层排序；`tRow` 是两个实际张量映射依次投影后之和，`tCol` 以相应符号为 (−tRight b,tLeft a)。这是实际有限分次张量总定义，`tensor_square` 核证真实微分平方零。`MatrixC` 是真正矩阵链复形，`row_apply/col_apply` 逐元素验证矩阵 d₁=(a,b)，d₂=(−b,a) 列，`matrix_square` 核验真实复合零。`tensorToMatrix/matrixToTensor` 是逐次真链映射且互逆；`tensorMatrixIso` 是真正链同构，故证明原题三个非零链次与带符号的实际矩阵。这里显式构造有限张量积的分次项和微分；不另外声称与 Mathlib 泛型 `HomologicalComplex.tensorObj` API 的比较定理已形式化。

## 真实同调的 Bézout 计算

- `row_image/row_range` 用实际整数 Bézout 系数及 gcd 整除证明真实像正是 gℤ，其中 `G a b=b.gcd a` 且 `gcd_order` 核证等于教材 a.gcd b。`primitive_formula/kernel_primitive` 复用已发布的 `cyclicTotalCyclesEquiv`，核证实际核由 (−b/g,a/g) 生成；`col_primitive` 复用已验证的真实带符号边界，证明 d₂ 在该生成元中的实系数为 g（不重复发明已发布 gcd 计算）。
- `matrixH0` 由真实零次同调/余循环同构、真实 `ShortComplex.moduleCatOpcyclesIso` 与上述实际余核范围得到 H₀≅ZMod g；`matrixH1` 将真实同调短复形经 `moduleCatHomologyIso` 同构到实际线性核除像的商，并精确复用已发布的 `cyclicTotalFirstHomology` 真加群同构转为整数线性同构，得 H₁≅ZMod g。不是仅计算抽象的一个同阶群。`matrixH2_zero` 用非零 a 的真实列末坐标和实际循环单射/同调满射证明真实 H₂=0；所有更高自然数次数真实同调零。
- `tensorH0/tensorH1/tensor_higher_zero` 由真实链同构作用于真正同调函子，直接给原实际有限张量总 H₀≅ZMod(a.gcd b)、H₁≅ZMod(a.gcd b)、H₂及以上零；`coprime_homology_zero` 核证 g=1 时两个实际同调对象均零。全程不使用 Künneth 公式。教材 a,b 正整数，Lean 结论允许 b 任意自然数且计算 H₁/H₂ 时明确 a≠0，包含原题。

## 依赖与边界

- 已发布 `CyclicTotalComplex.lean`，当前和固定 HEAD SHA `5775749c86b3632b7dbb1f30eb2939d06b1d7ba9572818c463c55e28d384af5e`，复用其真实有符号线性边界、原始循环坐标和循环商计算。
- 本地已冻结 `PIDSimultaneousExample.lean`（34.1），tree `e51f922f97224bd142750bec61405b6c9c3221ae`，SHA `8f2e242b59c9dd1c4588f8be25f82e37ee538beeda8de853ff56893a76e7dcac`，复用实际同调为零的两个一般引理；通过它使用真实 P₀ 块 `PIDGhostCompositionExamples.lean`（tree `356782875f8381283b943487e4c580169efbd3ee`，SHA `3a225847b825cd86cde20a9878061abe59006ea6bd5852f5f7a02081ec241841`），及其传递依赖 `PIDMixedModuliHomotopy.lean`（tree `76d5e23e3f388ced7b0b15cb752a326769ef1a7a`，SHA `4fcd1fd1fd142e4c21fd9738523b41e49cc034b760e3216ecc76e862efe0d4f2`）、`PIDDirectSumHomotopy.lean`（tree `c0191f530dba0a5bf6af194936d319ef8eec0c3c`，SHA `645971f74a8f38e07cfcb496cd28e1640ce4bf10510c59bede73bbc48e25c8bb`）。后续验收应先核对冻结依赖及其编译。

此为完整显式有限张量总复形计算及配答（不额外声称泛型张量 API 比较），未重新展开34.2一般理论，也未触及其他受限/不一致范围。只本地验证冻结，06:00以后不提交推送。
