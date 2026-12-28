# 未正规化二次循环范数恒等（练习 24.5）

来源：《同调代数》第24章，[练习 24.5](../../../books/homological-algebra/24_hochschild_homology_and_connes_operator.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，94–98行，`ch24-ex05`，区间 SHA256 `05f87227e0ee805f3d13044c30a0ca800d58601cec97af5935e7faad3d53c14b`，固定修订整章 SHA256 `26e085548c12263eb672cf746ab1d4ba6f6d7b0b491f449ac332614985bc25ac`。

配对 [练习 24.5 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十四章)，851–859行，`ch24-ex05-answer`，区间 SHA256 `11f372b58123714605a076b875c6d2af87ce710da5f7f709bbbcb1bc89cec755`，固定修订整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。题答完整字节在 HEAD、独立严格数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 和当前文件均逐字一致。审校后的整章 SHA256 `73e169d480b4ef4fd930a9b497a7e059a39c5a02600ac0023064114598339b3c`，和当前整章一致；审校整章较 HEAD 有结合性明示、一般证明措辞、HKR 比较扩充，本题题答及所需公式不变，不覆盖那些不同的一般命题。

[Lean 源码](CyclicNormDegreeTwo.lean) · [局部来源索引](CyclicNormDegreeTwo_SOURCE_INDEX.jsonl)

- `C1/C2,t1/t2,N1/N2` 是实际未正规化张量模块、真实带符号轮换和范数。 `t2` 由张量结合器逆与交换器构造；`N2_tmul` 给三个纯张量循环轮换。
- `leftFace/middleFace/cyclicFace` 是真正线性化的乘法面。 `bPrime/b` 是两种带符号边界，`cyclicFace_tmul` 明确保留 ca 的顺序。
- `primeNorm_expansion/normBoundary_expansion` 分别给原题解同一六项，`cyclic_norm_identity_tmul` 对任意三个元素成立，`cyclic_norm_identity` 经张量泛性质推广成两真实线性映射相等。
- 完整题答；没有假设 A 交换，不限制特征；不冒认一般 n 范数恒等、正规化 Connes B 或混合 HKR 比较。24 个实际核验证声明，仅标准公理。独立本地冻结，没有提交或推送。
