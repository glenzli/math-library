# 可数独立 Gaussian 模态的几何谱累积量和截断界

习题 #h-0b2eba0d04ef21d8（源练习 13.4）：在真实可数正则复 Gaussian 独立模态取几何正谱 $\lambda_j=L b^{j-1}$，其中 $L>0$、$0<b<1$，求任意正整数阶累积量、有效模数以及前 $J$ 项的拉普拉斯变换和全量之间的误差上界。

解答 #h-3aad7232b6f18a6e（对应 @h-0b2eba0d04ef21d8）：构造真实可数独立二维 Gaussian 产品概率空间，每个坐标具有实际率 $1/\lambda_j$ 的指数平方能量律。非负级数几乎处处有限，期望为 $\sum_j\lambda_j$；同耦合有限和 $Q_J$ 收敛至 $Q$。对 $s\ge0$，有限变换为 $\prod_{j=1}^J(1+s\lambda_j)^{-1}$，实际期望变换的差满足
$$
0\le\mathbb E e^{-sQ_J}-\mathbb E e^{-sQ}\le s\mathbb E(Q-Q_J)=\frac{sLb^J}{1-b}.
$$
由负参数的控制收敛与正参数的单调收敛，在 $|t|L<1$ 得到真实累积量生成函数的无限对数和。双重级数绝对收敛，故可交换求和：
$$
\log \mathbb E e^{tQ}=\sum_{m=1}^{\infty}\frac{t^m L^m}{m(1-b^m)}.
$$
该式是零点的真实收敛幂级数，任意正整数阶导数给 $\kappa_m=(m-1)!L^m/(1-b^m)$。幂和 $\sum_j\lambda_j^m=L^m/(1-b^m)$，故有效模数 $M_{\mathrm{eff}}=(1+b)/(1-b)$。这里只处理源规定的几何谱概率结构，不外推为一般任意相干算子 Hilbert 高斯分解或谱唯一性定理。
