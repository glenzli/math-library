# 第三十八章　比较两个 Gaussian 速度分布，最少的平均平方位移怎样从协方差读出

前面几章使用 Fourier 距离、熵或函数可积性衡量速度分布向平衡的接近程度。还有一种自然的概率距离：允许对两个分布的随机速度作任意联合安排，在保持各自边际分布不变的条件下，使平均平方位移最小。对于 Gaussian 分布，这个问题完全由均值和协方差决定，即使两协方差矩阵不能同时对角化也有闭式答案。本章从联合协方差的正性直接推出这一公式，并构造端点之间的等速最短路径。

## 38.1　二阶运输距离与交叉协方差

令 $\mathcal P_2(\mathbb R^d)$ 为具有有限二阶矩的概率测度空间。对 $\mu,\nu\in\mathcal P_2$，定义
$$
 W_2(\mu,\nu)^2=\inf_{(X,Y)}\mathbb E|X-Y|^2,\qquad
 X\sim\mu,\quad Y\sim\nu.
 \tag{38.1}
$$
下确界遍历所有联合分布（称为耦合），不要求独立。平方根定义为二阶 Wasserstein 距离。其三角不等式可用耦合的拼接证明：给两组具有共同中间边际的耦合，按中间变量的条件概率独立抽取两个端点，可得三元联合分布。对其中的两个差向量用 Minkowski 的 $L^2$ 三角不等式，再对两组代价取下确界，即得到距离的三角不等式。这个条件概率拼接在 Euclid 空间的 Borel 概率上可用通常的正则条件分布实现。

设 $X,Y$ 的均值为 $m_0,m_1$，正定协方差为 $\Sigma_0,\Sigma_1$。将中心向量分别白化为
$$
 \xi=\Sigma_0^{-1/2}(X-m_0),\qquad
 \eta=\Sigma_1^{-1/2}(Y-m_1),\qquad
 K=\mathbb E[\xi\eta^{\mathsf T}].
$$
白化后各自协方差都是单位阵，但不必是 Gaussian。对任意向量 $u,v$，Cauchy–Schwarz 给 $|u^{\mathsf T}Kv|\le|u||v|$，故 $\|K\|_{\rm op}\le1$。展开二阶代价得
$$
 \mathbb E|X-Y|^2=
 |m_0-m_1|^2+\operatorname{tr}\Sigma_0+\operatorname{tr}\Sigma_1
       -2\operatorname{tr}(\Sigma_0^{1/2}K\Sigma_1^{1/2}).
 \tag{38.2}
$$
因此任意分布的该代价都受交叉协方差大小限制；不过非 Gaussian 边际未必能实现使迹最大化的所有联合协方差，下面的精确公式针对 Gaussian。

## 38.2　不交换的协方差也有闭式距离

**定理 38.1（Gaussian 二阶运输公式）。** 设 $\mu_i=N(m_i,\Sigma_i)$，$\Sigma_i$ 为实对称半正定矩阵，则
$$
 W_2(\mu_0,\mu_1)^2=
 |m_0-m_1|^2+
 \operatorname{tr}\!\left[
    \Sigma_0+\Sigma_1-2(\Sigma_0^{1/2}\Sigma_1\Sigma_0^{1/2})^{1/2}
 \right] .
 \tag{38.3}
$$
所有矩阵平方根均取对称半正定平方根。

**证明。** 先设协方差正定。对 $M=\Sigma_1^{1/2}\Sigma_0^{1/2}$ 取奇异值分解 $M=U\operatorname{diag}(s_j)V^{\mathsf T}$，其中 $U,V$ 正交且 $s_j>0$。因为 $\|K\|_{\rm op}\le1$，
$$
 \operatorname{tr}(MK)=\sum_j s_j(V^{\mathsf T}KU)_{jj}
                         \le\sum_j s_j .
$$
对任意耦合，这是 (38.2) 交叉迹的上界。若取一个标准 Gaussian $Z$，令 $\xi=Z$、$\eta=UV^{\mathsf T}Z$，则都为标准 Gaussian，交叉矩阵 $K=VU^{\mathsf T}$ 恰达到上述上界；再反白化得到所需 Gaussian 边际。因为 $M^{\mathsf T}M=\Sigma_0^{1/2}\Sigma_1\Sigma_0^{1/2}$，$\sum_j s_j$ 就是右端平方根的迹，故 (38.3) 成立。

若协方差可能奇异，令 $\Sigma_i^\epsilon=\Sigma_i+\epsilon I$。用同一个原变量加独立的 $\sqrt\epsilon Z$ 耦合 $N(m_i,\Sigma_i)$ 和 $N(m_i,\Sigma_i^\epsilon)$，二阶距离至多 $\sqrt{d\epsilon}$。由三角不等式，正定近似的二阶距离趋于原距离；又半正定矩阵平方根连续（可用对统一有界谱上的 $\sqrt t$ 的多项式一致逼近证明），(38.3) 的右边也连续，故推广到半正定情形。证毕。

若两协方差交换，它们可同时对角化，记对应特征值为 $\lambda_j,\kappa_j$，则 (38.3) 化为
$$
 |m_0-m_1|^2+\sum_j(\sqrt{\lambda_j}-\sqrt{\kappa_j})^2.
 \tag{38.4}
$$
但若不交换，就不能简单地把两个各自排序的特征值列表相减，因为主方向之间的相对位置也是分布差异的一部分。

## 38.3　正定情形的唯一最优仿射耦合

**定理 38.2（正定 Gaussian 的最优映射）。** 若 $\Sigma_0,\Sigma_1>0$，定义
$$
 A=\Sigma_0^{-1/2}(\Sigma_0^{1/2}\Sigma_1\Sigma_0^{1/2})^{1/2}
                  \Sigma_0^{-1/2}.
 \tag{38.5}
$$
则 $A$ 对称正定，$A\Sigma_0 A=\Sigma_1$，且
$$
 Y=m_1+A(X-m_0),\qquad X\sim N(m_0,\Sigma_0)
 \tag{38.6}
$$
是最优耦合；任意最优耦合均满足该线性关系几乎必然成立。

**证明。** 正定性和协方差关系由矩阵乘法直接核对，因此 (38.6) 具有两个正确边际。其交叉迹为 $\operatorname{tr}(A\Sigma_0)=\operatorname{tr}(\Sigma_0^{1/2}\Sigma_1\Sigma_0^{1/2})^{1/2}$，达到定理38.1 的上界。

再证唯一性。上节对 $V^{\mathsf T}KU$ 的对角项估计均不超过一，而每个 $s_j>0$。若最优，所有对角项必须等于一；由于该矩阵算子范数不超过一，每列范数至多一，若其对应对角项为一，其余项必为零。因此 $V^{\mathsf T}KU=I$、$K=VU^{\mathsf T}$，为正交矩阵。对白化变量，
$$
 \mathbb E|\eta-K^{\mathsf T}\xi|^2
 =2d-2\operatorname{tr}(K^{\mathsf T}K)=0,
$$
故 $\eta=K^{\mathsf T}\xi$ 几乎必然。这唯一确定了给定 $X$ 的 $Y$；而 (38.6) 已是一最优耦合，故所有最优耦合满足该映射关系。证毕。

例如 $\Sigma_0=\operatorname{diag}(4,1)$，$\Sigma_1$ 为它旋转 $\pi/4$ 后的矩阵，即 $\begin{pmatrix}5/2&3/2\\3/2&5/2\end{pmatrix}$。虽然两者有相同特征值，但 $\operatorname{tr}(\Sigma_0^{1/2}\Sigma_1\Sigma_0^{1/2})=25/2$、行列式为 $16$，该二维正定矩阵的平方根迹为 $\sqrt{25/2+2\sqrt{16}}=\sqrt{41/2}$。同均值情况下二阶距离平方为 $10-2\sqrt{41/2}>0$。如果只比较两协方差各自的特征值，会错误地得到零。

## 38.4　比例插值产生等速 Gaussian 路径

取最优耦合 (38.6)，对 $0\le s\le1$ 定义
$$
 X_s=(1-s)X+sY,\quad \mu_s=\operatorname{Law}(X_s).
$$
于是仍是 Gaussian，
$$
 m_s=(1-s)m_0+sm_1,\qquad
 \Sigma_s=[(1-s)I+sA]\Sigma_0[(1-s)I+sA].
 \tag{38.7}
$$

**推论 38.3（等速最短路径）。** 对 $0\le r\le s\le1$，
$$
 W_2(\mu_r,\mu_s)=(s-r)W_2(\mu_0,\mu_1).
 \tag{38.8}
$$

**证明。** 由同一对 $(X,Y)$ 定义的耦合 $(X_r,X_s)$，其差是 $(s-r)(Y-X)$，故给右端作为距离上界。相同方法分别对 $(0,r),(s,1)$ 给上界 $rD,(1-s)D$，其中 $D=W_2(\mu_0,\mu_1)$。由距离三角不等式，
$$
 D\le W_2(\mu_0,\mu_r)+W_2(\mu_r,\mu_s)+W_2(\mu_s,\mu_1)
 \le rD+(s-r)D+(1-s)D=D .
$$
从而所有非负的上界差都为零，尤其 (38.8) 成立。证毕。

这一插值是速度变量本身在最优耦合中的线性变化，不是把原、末概率密度按比例作混合，也不是直接对两个协方差作算术平均。即使一维方差，沿等速运输路径线性变化的是标准差而不是方差。该度量的几何有自己的尺度；下一章将用它重新分析 Gaussian OU 通道的松弛。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 对一维 Gaussian $N(m_0,\sigma_0^2),N(m_1,\sigma_1^2)$，$\sigma_i>0$，求二阶运输距离、最优映射及路径的标准差。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 对共同均值零的 $\Sigma_0=\operatorname{diag}(1,9)$、$\Sigma_1=\operatorname{diag}(4,1)$，求距离平方和最优映射矩阵。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 对 $\mu_0=N(0,\Sigma)$ 与点质量 $\delta_m$，不使用定理38.1 直接由定义求距离平方，并核对公式的奇异情形。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 一维零均值从方差一到方差九的等速运输路径，其 $s=1/2$ 时方差是多少？比较算术平均协方差路径中点的方差。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 对任意正定 $\Sigma_0,\Sigma_1$，证明最优映射矩阵 $A$ 的逆恰是交换两端以后定理38.2 给出的矩阵。

</div>
