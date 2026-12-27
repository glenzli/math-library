# #h-0d562ac7d08eca0e Klein 坐标轴上的度量及联络系数

习题 #h-cd7ce40f85c977a8（Klein 坐标轴上的度量及联络系数）：**2.3　离原点一点的联络系数。** 在二维 Klein 圆盘的点 $(b,0)$，其中 $0<|b|<1$，写出坐标基中的度量矩阵及所有非零 Christoffel 系数。约定 $\nabla^g_{\partial_i}\partial_j=\sum_k\Gamma^k{}_{ij}\partial_k$。

解答 #h-a0f31ca60ac7975a（对应 @h-cd7ce40f85c977a8）：**2.3　离原点一点的联络系数。** 在 $(b,0)$，$\rho=1-b^2$，且 $x\cdot\partial_1=b,\ x\cdot\partial_2=0$。度量为
$$
(g_{ij})=\begin{pmatrix}\rho^{-2}&0\\0&\rho^{-1}\end{pmatrix}.
$$
由 $\Gamma^k{}_{ij}=\beta_i\delta^k_j+\beta_j\delta^k_i$，而 $\beta_1=b/\rho$、$\beta_2=0$，只有
$\Gamma^1{}_{11}=2b/\rho$ 和 $\Gamma^2{}_{12}=\Gamma^2{}_{21}=b/\rho$ 非零。
