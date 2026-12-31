# #h-55d82ab5d179fd9a 无限秩时的零次投影比较

例 #h-b6f9308d2c2d0df5（9.5 节）　将离散自然数空间映到一点，取常值整数层，并在一点取自由系数模 $L=\bigoplus_j\mathbb Z e_j$。自然的零次投影比较是

$$
\left(\prod_n\mathbb Z\right)\otimes_{\mathbb Z}L\longrightarrow\prod_n L,
\qquad a\otimes b\longmapsto (a_n b)_n .
$$

用张量与直和的自然同构把源写成以 $j$ 为指标的有限支撑列，列的取值是整数序列。按 $n$ 逐行求值不会增大这些列的支撑，故每个像的各行有一份共同的有限支撑集。右边的序列 $(e_n)_n$ 逐行都是合法截面，却在每个 $n$ 的第 $n$ 个坐标取 $1$，从而没有共同的有限支撑。这证明比较映射不满。Lean 使用从零开始的自然数指标，平移指标给出原文的编号。
