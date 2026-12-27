# #h-7c713a995eb318fd Brauer 双行谱定位

定理 #h-9da0170a19a641c8（Brauer 包含定理）：设 $n\ge 2$，$A=(a_{ij})\in\mathbb C^{n\times n}$。对每行令 $r_i=\sum_{k\ne i}|a_{ik}|$，对 $i<j$ 定义
$$
K_{ij}=\{z\in\mathbb C: |z-a_{ii}|\,|z-a_{jj}|\le r_ir_j\}.
$$

矩阵 $A$ 的每个特征值 $\lambda$ 都属于 $\bigcup_{i<j}K_{ij}$。

证明：从非零特征向量 $v$ 中选模最大的坐标 $v_i$，再选其余坐标中模最大的 $v_j$。由第 $i$、$j$ 行的特征方程分别得到
$$
|\lambda-a_{ii}|\,|v_i|\le r_i|v_j|,
\qquad
|\lambda-a_{jj}|\,|v_j|\le r_j|v_i|.
$$
若 $v_j=0$，第一式和 $v_i\ne0$ 给出 $\lambda=a_{ii}$。若 $v_j\ne0$，两式相乘并约去正数 $|v_i|\,|v_j|$。两种情形都得到所需乘积不等式，将所选指标按升序排列即可。$\square$

教材来源为 `60824fdc9169614e9c27d38686b90b4f7387a47f` 中 `books/linear-algebra/197_brauer_cassini_ovals_and_spectral_counting.md` 的第 18–31 行。第 7–16 行给出适用范围和卵形区域定义。
