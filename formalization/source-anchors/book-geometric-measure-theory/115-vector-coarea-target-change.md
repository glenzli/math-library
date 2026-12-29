# #h-afccc6849cda42a3 向量余面积公式的目标坐标换元

习题 #h-ae296502ee643f71（向量余面积公式的目标坐标换元）：设 $\Phi:V\to W$ 是开集之间的 $C^1$ 微分同胚，$V,W\subset\mathbb R^k$，$f(U)\subset V$。计算 $J_k(\Phi\circ f)$，并说明把式 (12.6) 对 $\Phi\circ f$ 应用后，怎样通过目标变量换元与对 $f$ 的公式对应。

解答 #h-afdccdfca580da65（对应 @h-ae296502ee643f71）：写 $B=D\Phi(f(x))$。链式法则给 $D(\Phi\circ f)=B\,Df$，所以 Gram 矩阵变为 $B(Df\,Df^{\mathsf T})B^{\mathsf T}$，有
$$
J_k(\Phi\circ f)(x)=|\det D\Phi(f(x))|\,J_k f(x).
$$
若 $\tilde t=\Phi(t)$，由于 $\Phi$ 单射，复合映射在 $\tilde t$ 上的纤维等于 $f^{-1}(t)$，纤维里的 Hausdorff 测度没变，而 $d\mathcal L^k(\tilde t)=|\det D\Phi(t)|\,d\mathcal L^k(t)$。因此复合的余面积公式经此换元，正好成为对 $f$ 使用权函数 $x\mapsto g(x)|\det D\Phi(f(x))|$ 的公式。
