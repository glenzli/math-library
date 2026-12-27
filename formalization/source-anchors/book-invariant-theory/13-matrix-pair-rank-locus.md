# #h-4700b2ee16c44a89 矩形配对的秩点集与坐标代数
教材来源为 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的 `books/invariant-theory/11_tensor_commutants_and_gl_pairing_invariants.md` 第 44 行。

命题 #h-ca5621987cd753ee（矩形配对的秩点集与坐标代数）：设 $A\in\mathrm{Mat}_{n\times p}(\mathbb C)$，$B\in\mathrm{Mat}_{q\times n}(\mathbb C)$。记 $D_n$ 为秩至多 $n$ 的 $q\times p$ 矩阵构成的点集，$I_{n+1}$ 为泛型 $q\times p$ 矩阵的全部 $(n+1)$ 阶子式生成的理想。若没有这个阶数的子式，取 $I_{n+1}=(0)$。代入 $X\mapsto BA$ 的坐标环同态的核为 $\sqrt{I_{n+1}}$，并诱导坐标代数 $\mathbb C[D_n]$ 到矩阵对的 $GL_n(\mathbb C)$ 不变量代数的同构。坐标类 $[X_{ij}]$ 的像是 $(BA)_{ij}$。

证明：每个 $BA$ 的秩至多 $n$。若 $C$ 的秩至多 $n$，把 $C$ 先视为到其像的映射，再把像嵌入一个 $n$ 维空间。嵌入在像上有线性左逆，利用该左逆把原像空间映射到 $\mathbb C^q$，于是 $C=BA$。因此乘积映射的像恰为 $D_n$。

每个子式多项式在坐标点的取值就是相应数值子式。由子式秩判据，$D_n$ 恰是 $I_{n+1}$ 的共同零点集。复域上的多项式由取值确定，因此代入核就是 $D_n$ 的消失理想；由零点定理，这个理想是 $\sqrt{I_{n+1}}$。定理 11.3 给出到实际不变量代数的满射，第一同构定理便给出所述坐标代数同构。
