# Characteristic-two Hochschild mixed orbit

- Exact source: [books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md:93–97](../../../books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md#L93-L97), SHA256 `f63f01422995122b00fb870cca353b7dd7ae1fcabf14aa0590fcd7fb6e5be8df`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:930–934](../../../books/homological-algebra/SOLUTIONS.md#L930-L934), SHA256 `269f572d02ed94bb494be8d19456ab4fe4414406354d38ad7f9d2c2d8f61fa07`.
- Fixed Git revision: `f104b6279a32803f76620b384375608e73b83982`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: 25–44: `a3e56c8999fe821fe8785e931eba3e0af891d4af97549cc0aaac1de30621a700`.
- Published direct/transitive dependencies exact SHA: BinaryLengthTwoHochschild `0f38baf2ec14f0e4cf24728e8baf760ff9e84bffdc052add1cd7f852009e9cfd`, TensorAlgebraHochschildOne `4e378f6e7c521cec19e149b91f84055f80e4a33b8f84d91b05e633c9c4862b66`, TensorAlgebraHochschildZero `1abce32a6be89b5bacbdc4e706c4f59555639bf3b1163b75895d01339a07595c`, FreeAlgebraWordCutResolution `d6d51f005c124be2cd456c294985a2580df925f0cfe349e905cafd7703cd727b`.

## Mathematical scope

原题93–97、配对解答930–934及旋转小复形、正规化 bar 同调的语境25–44在固定 Git base、独立数学审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 Git 与工作树逐字一致。复用已发表且精确核验的 BinaryLengthTwoHochschild 模块，它的 A 是真实自由张量代数（通过真实 k-代数同构识别 FreeAlgebra k Bool），词基与真正规规化 bar 同调、长度二的明确基均已建立。Coord 是 k 的双坐标空间（xy,yx）；rho 为真正交换坐标的线性变换，differential 为 I−rho。wordEmbed 和 markEmbed 各自构造真实普通词与标记链线性嵌入，wordEmbed_coeff、markEmbed_coeff 从实际词/标记坐标读回原系数，故两嵌入确实单射。boundary_compare 对任意双坐标向量独立证明实际标记链边界恰由该 differential 在两个识别下表示。differential_matrix 逐项核验真实线性映射在两个标准基的矩阵 [[1,−1],[−1,1]]；characteristic_two_matrix 由真正 CharP k 2 证明四项都是1。orbitSum=(1,1) 非零，differential_kernel 在任意域验证实际核恰由它张成，differential_image 在特征二证明实际像也是该一维子模，kernel_eq_image 因此真成立。hh1Orbit 取之前已证明的实际长度二一次同调基的中间项；hh1_orbit_coordinates 通过真正规规化 bar HH₁ 到小复形核的已证线性同构核验其真实标记链坐标恰为 xy+yx，hh1_orbit_ne_zero 以真实基的非零性质证明是非零实际同调类，而非只证明链非零。hh0_orbit_zero 在真实正规化 bar 零次余核中用真正类 [yx]=[xy] 与 2=0 证明普通词和 xy+yx 的类为零；original_chain_is_boundary 还由真实像等式给该词和一个实际标记链边界原像。完整原题与配对解答，只计此具体混合轨道结论，不将一般高次 HH 或 Tor-bar 比较冒称已证。

## Verification

30 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
